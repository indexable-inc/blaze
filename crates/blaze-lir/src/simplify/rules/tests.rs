//! Simulation controls for scoped facts, verified rewrites and shared-DAG extraction.
#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, DropWith};
use blaze_own::testing::heap;
use blaze_sim::{Broken, Config, Planted, Tape};

use super::{
    LeakColorAcrossBranches, LutShape, RuleFuel, UnsoundBcePlant, apply_rules_owned as apply_rules,
    apply_rules_with_policy,
};
use crate::simplify::sound_tests::{must_ok_msg, must_some_msg};
use crate::builder::{Builder, MemAttrs, Param, Variadic};
use crate::func::{BlockKind, Conv};
use crate::interp::{AllocId, EvalMem, EvalOutcome, NoCallees, SimVal, eval};
use crate::{Block, Flags, Func, IntCond, Op, Ty, Value, View};

fn i64_payload(value: i64) -> u128 {
    u128::from(u64::from_ne_bytes(value.to_ne_bytes()))
}

fn index_payload(index: usize) -> u128 {
    must_ok_msg(u128::try_from(index), "fixture index fits u128")
}

/// The inclusive loop must trap on its last iteration.
fn build_bce_slice_loop<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let check_bb = b.create_block(BlockKind::Normal);
    let trap_bb = b.create_block(BlockKind::Cold);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero, zero]));

    b.begin(header);
    let iv = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let cont = b.icmp(IntCond::Ule, iv, len);
    b.br(Flags::NONE, cont, (check_bb, &[]), (exit, &[acc]));

    b.begin(check_bb);
    let in_bounds = b.icmp(IntCond::Ult, iv, len);
    b.br(Flags::NONE, in_bounds, (body, &[]), (trap_bb, &[]));

    b.begin(trap_bb);
    b.trap(1);

    b.begin(body);
    let eight = b.iconst(Ty::I64, 8);
    let off = b.binary(Op::Mul, Flags::NONE, iv, eight);
    let elem_ptr = b.ptr_add(Flags::NONE, ptr, off);
    let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(0));
    let next_acc = b.binary(Op::Add, Flags::NONE, acc, val);
    let one = b.iconst(Ty::I64, 1);
    let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
    b.jump((header, &[next_iv, next_acc]));

    b.begin(exit);
    let final_acc = b.param(Ty::I64);
    b.ret(&[final_acc]);

    must_ok_msg(b.finish_verified(), "valid BCE loop fixture").into_func()
}

#[derive(Debug)]
enum OptMismatch {
    ValueOrMem {
        kernel: &'static str,
        before: EvalOutcome,
        after: EvalOutcome,
        mem_differs: bool,
    },
    StructuralInvariant {
        kernel: &'static str,
        why: &'static str,
    },
}

impl fmt::Display for OptMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ValueOrMem { kernel, before, after, mem_differs } => write!(
                f,
                "Rule mismatch on {kernel}: before={before:?}, after={after:?}, mem_differs={mem_differs}"
            ),
            Self::StructuralInvariant { kernel, why } => {
                write!(f, "Rule structural invariant broken on {kernel}: {why}")
            }
        }
    }
}

#[derive(Debug)]
enum PlantDivergence {
    UnsoundBce { before: EvalOutcome, after: EvalOutcome, eliminated: u32 },
    ColorLeakedToSibling { tag: i64, before: EvalOutcome, after: EvalOutcome, colored_used: u32 },
    UnexpectedControlState(&'static str),
}

impl fmt::Display for PlantDivergence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsoundBce { before, after, eliminated } => write!(
                f,
                "unsound BCE eliminated {eliminated} check(s): before={before:?}, after={after:?}"
            ),
            Self::ColorLeakedToSibling { tag, before, after, colored_used } => write!(
                f,
                "colored branch fact leaked across sibling branch for tag={tag} \
                 (colored_used={colored_used}): before={before:?}, after={after:?}"
            ),
            Self::UnexpectedControlState(why) => write!(f, "unexpected control state: {why}"),
        }
    }
}

blaze_sim::plants! {
    enum BceControlPlant breaks PlantDivergence {
        None,
        MisproveOobSafe => PlantDivergence::UnsoundBce { .. },
    }
}

/// The invariant: BCE must NEVER eliminate a bounds check that can fail out-of-bounds (`i == len`).
#[test]
fn the_oracle_catches_unsound_bce() {
    let alloc = heap().alloc();
    let oob_loop = build_bce_slice_loop(alloc);

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: BceControlPlant| {
        let len = tape.int_in(1usize..=12, "oob_len");
        let mut elems = [0i64; 12];
        for slot in &mut elems[..len] {
            *slot = tape.int_in(-100i64..=100, "elem");
        }

        let optimized = if plant.has(BceControlPlant::MisproveOobSafe) {
            must_ok_msg(
                apply_rules_with_policy::<UnsoundBcePlant>(
                    oob_loop.view(),
                    RuleFuel::default(),
                    alloc,
                ),
                "planted BCE",
            )
        } else {
            must_ok_msg(
                apply_rules(
                    oob_loop.view(),
                    RuleFuel::default(),
                    alloc,
                ),
                "sound BCE",
            )
        };

        let mut ma = EvalMem::new();
        let mut mb = EvalMem::new();
        let words = elems.map(i64::to_le_bytes);
        let bytes = words[..len].as_flattened();
        let ba = ma.alloc_bytes(bytes, false, 3, alloc).0;
        let bb = mb.alloc_bytes(bytes, false, 3, alloc).0;
        let before = eval(
            oob_loop.view(),
            &[SimVal::Ptr { alloc: ba, offset: 0 }, SimVal::Scalar(index_payload(len))],
            &mut ma,
            &NoCallees,
            alloc,
        );
        let after = eval(
            optimized.func.view(),
            &[SimVal::Ptr { alloc: bb, offset: 0 }, SimVal::Scalar(index_payload(len))],
            &mut mb,
            &NoCallees,
            alloc,
        );
        ma.drop_with(alloc);
        mb.drop_with(alloc);
        assert!(!matches!(before.outcome, EvalOutcome::EvalFailed(_)), "{:?}", before.outcome);

        if before.outcome != EvalOutcome::Trapped(1) {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "original OOB loop did not hit Trap(1)",
            )));
        }
        if after.outcome != EvalOutcome::Trapped(1) {
            if after.outcome == EvalOutcome::OutOfBounds
                && optimized.stats.bce_checks_eliminated > 0
            {
                return Err(Broken::Oracle(PlantDivergence::UnsoundBce {
                    before: before.outcome,
                    after: after.outcome,
                    eliminated: optimized.stats.bce_checks_eliminated,
                }));
            }
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "unexpected divergence in BCE control",
            )));
        }
        Ok(())
    });
}

/// Diamond + nested-branch LIR kernel testing colored branch-fact scoping:
/// ```text
/// fn diamond(ptr: *const i64, idx: u64, len: u64, tag: i64) -> i64 {
///     if tag == 1 {
///         // Colored scope A: `tag == 1`
///         if idx < len {
///             // Nested colored scope A1: `tag == 1` AND `idx < len`
///             if !(idx < len) { trap(2); } // MUST be eliminated via colored scope!
///             let v = ptr[idx];
///             goto merge(v + (tag + 10));  // `tag + 10` MUST fold to `11` here!
///         } else {
///             trap(1);
///         }
///     } else {
///         // Sibling colored scope B: `tag != 1` (MUST NOT inherit `tag == 1` from A!)
///         if idx < len {
///             let v = ptr[idx];
///             goto merge(v + (tag + 10));  // `tag + 10` MUST NOT fold to `11`!
///         } else {
///             trap(3);
///         }
///     }
///     merge(res): return res;
/// }
/// ```
fn build_colored_diamond_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let then_branch = b.create_block(BlockKind::Normal);
    let then_checked = b.create_block(BlockKind::Normal);
    let then_load = b.create_block(BlockKind::Normal);
    let then_trap_outer = b.create_block(BlockKind::Cold);
    let then_trap_inner = b.create_block(BlockKind::Cold);
    let else_branch = b.create_block(BlockKind::Normal);
    let else_load = b.create_block(BlockKind::Normal);
    let else_trap = b.create_block(BlockKind::Cold);
    let merge = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let ptr = b.param(Ty::PTR);
    let idx = b.param(Ty::I64);
    let len = b.param(Ty::I64);
    let tag = b.param(Ty::I64);
    let c1 = b.iconst(Ty::I64, 1);
    let c8 = b.iconst(Ty::I64, 8);
    let c10 = b.iconst(Ty::I64, 10);
    let is_some = b.icmp(IntCond::Eq, tag, c1);
    b.br(Flags::NONE, is_some, (then_branch, &[]), (else_branch, &[]));

    b.begin(then_branch);
    let c_lt_outer = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_outer, (then_checked, &[]), (then_trap_outer, &[]));

    b.begin(then_checked);
    // Redundant nested bounds check: provably true via colored scope `then_checked` (`idx < len`).
    let c_lt_inner = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_inner, (then_load, &[]), (then_trap_inner, &[]));

    b.begin(then_load);
    let off_t = b.binary(Op::Mul, Flags::NONE, idx, c8);
    let p_t = b.ptr_add(Flags::NONE, ptr, off_t);
    let v_t = b.load(Ty::I64, Flags::NONE, p_t, 0, MemAttrs::aligned(0));
    let k_t = b.binary(Op::Add, Flags::NONE, tag, c10);
    let res_t = b.binary(Op::Add, Flags::NONE, v_t, k_t);
    b.jump((merge, &[res_t]));

    b.begin(then_trap_outer);
    b.trap(1);
    b.begin(then_trap_inner);
    b.trap(2);

    b.begin(else_branch);
    let c_lt_else = b.icmp(IntCond::Ult, idx, len);
    b.br(Flags::NONE, c_lt_else, (else_load, &[]), (else_trap, &[]));

    b.begin(else_load);
    let off_e = b.binary(Op::Mul, Flags::NONE, idx, c8);
    let p_e = b.ptr_add(Flags::NONE, ptr, off_e);
    let v_e = b.load(Ty::I64, Flags::NONE, p_e, 0, MemAttrs::aligned(0));
    let k_e = b.binary(Op::Add, Flags::NONE, tag, c10);
    let res_e = b.binary(Op::Add, Flags::NONE, v_e, k_e);
    b.jump((merge, &[res_e]));

    b.begin(else_trap);
    b.trap(3);

    b.begin(merge);
    let merged = b.param(Ty::I64);
    b.ret(&[merged]);

    must_ok_msg(b.finish_verified(), "valid colored diamond kernel").into_func()
}

fn count_trap_code(view: View<'_>, code: u32) -> usize {
    let mut count = 0usize;
    for inst in 0..view.len() {
        if view.op(inst) == Op::Trap && view.data[inst] == code {
            count += 1;
        }
    }
    count
}

blaze_sim::plants! {
    enum ColorLeakControlPlant breaks PlantDivergence {
        None,
        LeakColorAcrossBranches => PlantDivergence::ColorLeakedToSibling { .. },
    }
}

/// Proves colored branch facts eliminate nested branch-local bounds checks (`Trap(2)` removed)
/// and fold branch-local constants (`tag + 10 -> 11` strictly inside `then_load`) while NEVER
/// leaking to sibling `else_load` (planted `LeakColorAcrossBranches` caught deterministically!).
#[test]
fn colored_branch_facts_diamond_and_leak_control() {
    let alloc = heap().alloc();
    let kernel = build_colored_diamond_kernel(alloc);

    let clean_opt = must_ok_msg(
        apply_rules(
            kernel.view(),
            RuleFuel::default(),
            alloc,
        ),
        "sound colored egraph",
    );
    assert!(
        clean_opt.stats.colored_branch_facts_used >= 2,
        "colored branch facts must eliminate nested check AND fold branch-local tag+10"
    );
    assert!(clean_opt.stats.bce_checks_eliminated >= 1, "nested colored BCE check must fold");
    assert_eq!(count_trap_code(clean_opt.func.view(), 2), 0, "redundant nested Trap(2) must vanish");
    assert_eq!(count_trap_code(clean_opt.func.view(), 1), 1, "outer Trap(1) must stay");
    assert_eq!(count_trap_code(clean_opt.func.view(), 3), 1, "sibling else Trap(3) must stay");

    blaze_sim::controls(Config::cases(64), |tape: &Tape, plant: ColorLeakControlPlant| {
        let len = tape.int_in(2usize..=12, "diamond_len");
        let idx = tape.int_in(0usize..=len, "diamond_idx");
        let tag = tape.int_in(0i64..=8, "diamond_tag");
        let mut elems = [0i64; 12];
        for slot in &mut elems[..len] {
            *slot = tape.int_in(-500i64..=500, "elem");
        }

        let planted = plant.has(ColorLeakControlPlant::LeakColorAcrossBranches);
        let optimized = if planted {
            must_ok_msg(
                apply_rules_with_policy::<LeakColorAcrossBranches>(
                    kernel.view(),
                    RuleFuel::default(),
                    alloc,
                ),
                "planted colored egraph",
            )
        } else {
            must_ok_msg(
                apply_rules(
                    kernel.view(),
                    RuleFuel::default(),
                    alloc,
                ),
                "sound colored egraph",
            )
        };

        let mut ma = EvalMem::new();
        let mut mb = EvalMem::new();
        let words = elems.map(i64::to_le_bytes);
        let bytes = words[..len].as_flattened();
        let ba = ma.alloc_bytes(bytes, false, 3, alloc).0;
        let bb = mb.alloc_bytes(bytes, false, 3, alloc).0;
        let args_a = [
            SimVal::Ptr { alloc: ba, offset: 0 },
            SimVal::Scalar(index_payload(idx)),
            SimVal::Scalar(index_payload(len)),
            SimVal::Scalar(i64_payload(tag)),
        ];
        let args_b = [
            SimVal::Ptr { alloc: bb, offset: 0 },
            SimVal::Scalar(index_payload(idx)),
            SimVal::Scalar(index_payload(len)),
            SimVal::Scalar(i64_payload(tag)),
        ];
        let before = eval(kernel.view(), &args_a, &mut ma, &NoCallees, alloc);
        let after = eval(optimized.func.view(), &args_b, &mut mb, &NoCallees, alloc);
        ma.drop_with(alloc);
        mb.drop_with(alloc);
        assert!(!matches!(before.outcome, EvalOutcome::EvalFailed(_)), "{:?}", before.outcome);

        let expected_before = if idx >= len {
            EvalOutcome::Trapped(if tag == 1 { 1 } else { 3 })
        } else {
            EvalOutcome::Returned([i64_payload(elems[idx].wrapping_add(tag.wrapping_add(10))), 0], 1)
        };
        if before.outcome != expected_before {
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "original diamond kernel did not match reference semantics",
            )));
        }
        if before.outcome != after.outcome {
            if planted && tag != 1 && idx < len {
                let leaked_expected = EvalOutcome::Returned(
                    [i64_payload(elems[idx].wrapping_add(11)), 0],
                    1,
                );
                if after.outcome == leaked_expected {
                    return Err(Broken::Oracle(PlantDivergence::ColorLeakedToSibling {
                        tag,
                        before: before.outcome,
                        after: after.outcome,
                        colored_used: optimized.stats.colored_branch_facts_used,
                    }));
                }
            }
            return Err(Broken::Oracle(PlantDivergence::UnexpectedControlState(
                "colored branch fact altered semantics unexpectedly",
            )));
        }
        Ok(())
    });
}

/// Shared-DAG shift-add + cascaded-multiplier LIR kernel with observable memory effect order:
/// - `t = shl(x, 1)` -> `u = t + y`, `store(u, out[0])`, `mid = load(out[0])`
/// - `v = x * 3` -> `store(v, out[0])` (overwrites `out[0]` so store/load ordering is observable!)
/// - `w = x * 6` (shares either `v << 1` or `(x << 2) + (x << 1)` for cost 2 instead of `Mul` 3)
/// - `q = shl(x, 2)` -> `r = q ^ y`, `z = x * 5` (shares `q` via `q + x` for cost 2 instead of 3)
/// - returns `((w + z) + r) ^ mid`
fn build_shared_dag_shift_add_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let out = b.param(Ty::PTR);

    let c1 = b.iconst(Ty::I64, 1);
    let c2 = b.iconst(Ty::I64, 2);
    let c3 = b.iconst(Ty::I64, 3);
    let c5 = b.iconst(Ty::I64, 5);
    let c6 = b.iconst(Ty::I64, 6);

    let t = b.binary(Op::Shl, Flags::NONE, x, c1);
    let u = b.binary(Op::Add, Flags::NONE, t, y);
    b.store(Flags::NONE, u, out, 0, MemAttrs::aligned(0));
    let mid = b.load(Ty::I64, Flags::NONE, out, 0, MemAttrs::aligned(0));

    let v = b.binary(Op::Mul, Flags::NONE, x, c3);
    b.store(Flags::NONE, v, out, 0, MemAttrs::aligned(0));

    let w = b.binary(Op::Mul, Flags::NONE, x, c6);
    let q = b.binary(Op::Shl, Flags::NONE, x, c2);
    let r = b.binary(Op::Xor, Flags::NONE, q, y);
    let z = b.binary(Op::Mul, Flags::NONE, x, c5);
    let wz = b.binary(Op::Add, Flags::NONE, w, z);
    let wzr = b.binary(Op::Add, Flags::NONE, wz, r);
    let res = b.binary(Op::Xor, Flags::NONE, wzr, mid);
    b.ret(&[res]);

    must_ok_msg(b.finish_verified(), "valid shared-DAG shift-add kernel").into_func()
}

/// Distributivity reverse-sharing LIR kernel with observable memory effect order:
/// - `m1 = a * k`, `store(m1, out[0])`, `obs = load(out[0])`
/// - `m2 = b * k`, `store(m2, out[0])` (overwrites `out[0]`, proving store order is preserved!)
/// - `s = m1 + m2`, returns `s ^ obs`
/// Greedy local tree extraction factors `s` into `Mul(Add(a, b), k)` (tree cost 5 < 8), wasting
/// `+3` DAG cost because `m1` and `m2` are already effect-pinned roots! Exact Treewidth DP keeps
/// `Add(m1, m2)` and saves `3` exact DAG cost units.
fn build_shared_dag_distributivity_kernel<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let b_param = b.param(Ty::I64);
    let k = b.param(Ty::I64);
    let out = b.param(Ty::PTR);

    let m1 = b.binary(Op::Mul, Flags::NONE, a, k);
    b.store(Flags::NONE, m1, out, 0, MemAttrs::aligned(0));
    let obs = b.load(Ty::I64, Flags::NONE, out, 0, MemAttrs::aligned(0));
    let m2 = b.binary(Op::Mul, Flags::NONE, b_param, k);
    b.store(Flags::NONE, m2, out, 0, MemAttrs::aligned(0));
    let s = b.binary(Op::Add, Flags::NONE, m1, m2);
    let res = b.binary(Op::Xor, Flags::NONE, s, obs);
    b.ret(&[res]);

    must_ok_msg(b.finish_verified(), "valid shared-DAG distributivity kernel").into_func()
}

fn count_op(view: View<'_>, target: Op) -> usize {
    let mut count = 0usize;
    for inst in 0..view.len() {
        if view.op(inst) == target {
            count += 1;
        }
    }
    count
}

#[test]
fn integer_folds_preserve_division_traps_and_masked_shifts() {
    let alloc = heap().alloc();
    let mut mem = EvalMem::new();
    let min = i64_payload(i64::MIN);
    let all = i64_payload(-1);
    let returned = |value| EvalOutcome::Returned([value, 0], 1);
    for (op, lhs, rhs, expected) in [
        (Op::Sdiv, min, all, EvalOutcome::ArithTrap),
        (Op::Srem, min, all, returned(0)),
        (Op::Udiv, min, all, returned(0)),
        (Op::Neg, min, 0, returned(min)),
        (Op::Shl, 1, 64, returned(1)),
        (Op::Shl, 1, all, returned(min)),
        (Op::Ashr, min, all, returned(all)),
        (Op::Lshr, min, all, returned(1)),
    ] {
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.iconst(Ty::I64, lhs);
        let c = b.iconst(Ty::I64, rhs);
        let value = if op == Op::Neg {
            b.unary(op, Flags::NONE, a)
        } else {
            b.binary(op, Flags::NONE, a, c)
        };
        b.ret(&[value]);
        let original = must_ok_msg(b.finish_verified(), "integer boundary fixture").into_func();
        let optimized = must_ok_msg(
            apply_rules(original.view(), RuleFuel::aggressive(), alloc),
            "fold integer boundary",
        );
        for view in [original.view(), optimized.func.view()] {
            assert_eq!(eval(view, &[], &mut mem, &NoCallees, alloc).outcome, expected);
        }
    }
    mem.drop_with(alloc);
}

#[test]
fn ordered_self_comparison_and_positive_zero_obey_ieee_rules() {
    let alloc = heap().alloc();
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);
    let zero = b.fconst(Ty::F64, 0);
    let one = b.fconst(Ty::F64, u128::from(1.0f64.to_bits()));
    let ordered = b.fcmp(crate::FloatCond::Oeq, x, x);
    let sum = b.binary(Op::Fadd, Flags::NONE, x, zero);
    let value = b.select(Flags::NONE, ordered, sum, one);
    b.ret(&[value]);
    let original = must_ok_msg(b.finish_verified(), "IEEE boundary fixture").into_func();
    let optimized = must_ok_msg(
        apply_rules(original.view(), RuleFuel::aggressive(), alloc),
        "simplify float selection",
    );
    let mut mem = EvalMem::new();
    for (input, expected) in [
        (f64::NAN, 1.0), (-0.0, 0.0), (0.0, 0.0),
        (f64::INFINITY, f64::INFINITY), (f64::NEG_INFINITY, f64::NEG_INFINITY),
    ] {
        must_ok_msg(
            check_idiom_scalar(
                "IEEE selection", original.view(), optimized.func.view(),
                &[SimVal::Scalar(u128::from(input.to_bits()))],
                u128::from(expected.to_bits()), &mut mem, alloc,
            ),
            "unordered values and signed zeros",
        );
    }
    mem.drop_with(alloc);
}

#[test]
fn powi_uses_bounded_products_and_a_final_reciprocal() {
    let alloc = heap().alloc();
    let mut mem = EvalMem::new();
    for (ty, name) in [
        (Ty::F32, "__powisf2"), (Ty::F64, "__powidf2"),
        (Ty::F32, "llvm.powi.f32.i32"), (Ty::F64, "llvm.powi.f64.i32"),
    ] {
        let bits = |x: f32| {
            if ty == Ty::F32 { u128::from(x.to_bits()) } else { u128::from(f64::from(x).to_bits()) }
        };
        for (k, muls, result) in [
            (0i32, 0, 1.0), (1, 0, -2.0), (-1, 0, -0.5), (2, 1, 4.0),
            (3, 2, -8.0), (4, 2, 16.0), (-4, 2, 0.0625), (7, 4, -128.0),
            (16, 4, 65536.0), (15, 0, 0.0), (17, 0, 0.0), (i32::MIN, 0, 0.0),
        ] {
            let mut b = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
            b.set_signature(sig);
            let abi = b.sig(
                Conv::C, Variadic::No, &[Param::of(ty), Param::of(Ty::I32)], &[Param::of(ty)],
            );
            let intrinsic = b.intrinsic(name, abi);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(ty);
            let exp = b.iconst(Ty::I32, u128::from(u32::from_ne_bytes(k.to_ne_bytes())));
            let pow = b.target_intrinsic(intrinsic, &[base, exp]);
            b.ret(&[pow]);
            let original = must_ok_msg(b.finish_verified(), "powi fixture").into_func();
            let optimized = must_ok_msg(
                apply_rules(original.view(), RuleFuel::aggressive(), alloc),
                "expand powi",
            );
            let view = optimized.func.view();
            let keep = matches!(k, 15 | 17 | i32::MIN);
            assert_eq!(count_op(view, Op::TargetIntrinsic), usize::from(keep));
            assert_eq!(count_op(view, Op::Fmul), muls);
            assert_eq!(count_op(view, Op::Fdiv), usize::from(!keep && k < 0));
            if !keep {
                let input = if k == 0 { f32::NAN } else { -2.0 };
                let report = eval(view, &[SimVal::Scalar(bits(input))], &mut mem, &NoCallees, alloc);
                assert_eq!(report.outcome, EvalOutcome::Returned([bits(result), 0], 1));
                if k == -4 {
                    // x^4 overflows, but (1/x)^4 would be a nonzero subnormal.
                    let x = if ty == Ty::F32 {
                        u128::from((127u32 + 33) << 23)
                    } else {
                        u128::from((1023u64 + 258) << 52)
                    };
                    let report = eval(view, &[SimVal::Scalar(x)], &mut mem, &NoCallees, alloc);
                    assert_eq!(report.outcome, EvalOutcome::Returned([0, 0], 1));
                }
            }
        }
    }
    assert_eq!(super::small_powi_exponent(b"__powidf2", Ty::F32, 2), None);
    assert_eq!(super::small_powi_exponent(b"other", Ty::F64, 2), None);
    mem.drop_with(alloc);
}

#[test]
fn demanded_shift_skips_nested_low_bytes_but_preserves_needed_masks() {
    let alloc = heap().alloc();
    let mut mem = EvalMem::new();
    for mask in [0xffu128, 0xffff, 0xff_ffff, 0xffff_ffff] {
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let y = b.param(Ty::I32);
        let byte = b.iconst(Ty::I32, 255);
        let shift = b.iconst(Ty::I32, 8);
        let lo = b.binary(Op::And, Flags::NONE, x, byte);
        let hi = b.binary(Op::Shl, Flags::NONE, y, shift);
        let packed = b.binary(Op::Or, Flags::NONE, lo, hi);
        let dirty = b.binary(Op::Xor, Flags::NONE, packed, byte);
        let limit = b.iconst(Ty::I32, mask);
        let limited = b.binary(Op::And, Flags::NONE, dirty, limit);
        let extracted = b.binary(Op::Lshr, Flags::NONE, limited, shift);
        b.ret(&[extracted]);
        let original = must_ok_msg(b.finish_verified(), "packed bytes").into_func();
        let optimized = must_ok_msg(
            apply_rules(original.view(), RuleFuel::aggressive(), alloc),
            "simplify byte extraction",
        );
        let view = optimized.func.view();
        let result = view.operands(view.terminator(Block(0))).values().get(0);
        if mask == 255 {
            assert_eq!(view.op(result.index()), Op::Iconst);
            assert_eq!(view.data[result.index()], 0);
        } else if mask == 0xffff_ffff {
            // The shift must bypass both XOR and OR in the same rewrite.
            assert_eq!(view.op(result.index()), Op::Lshr);
            let input = view.operands(result.index()).value();
            assert_eq!(view.op(input.index()), Op::Shl);
        }
        for y in [0u128, 0x12345678, 0xffffffff] {
            must_ok_msg(
                check_idiom_scalar(
                    "packed bytes", original.view(), view, &[SimVal::Scalar(0xaa), SimVal::Scalar(y)],
                    y & (mask >> 8), &mut mem, alloc,
                ),
                "masked high bytes",
            );
        }
    }
    mem.drop_with(alloc);
}

fn build_dst_enum_tag_phi<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let slot = b.slot(1, 0, crate::func::SlotKind::Temp);
    let entry = b.create_block(BlockKind::Normal);
    let zero_arm = b.create_block(BlockKind::Normal);
    let one_arm = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);
    let check = b.create_block(BlockKind::Normal);
    let zero_result = b.create_block(BlockKind::Normal);
    let one_result = b.create_block(BlockKind::Normal);
    let inconsistent = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let x = b.param(Ty::I32);
    b.slot_live(slot);
    let addr = b.slot_addr(slot);
    let zero = b.iconst(Ty::I8, 0);
    let one = b.iconst(Ty::I8, 1);
    let zero32 = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Eq, x, zero32);
    b.br(Flags::NONE, cond, (zero_arm, &[]), (one_arm, &[]));

    for (arm, tag) in [(zero_arm, zero), (one_arm, one)] {
        b.begin(arm);
        b.store(Flags::NONE, tag, addr, 0, MemAttrs::aligned(0));
        b.jump((merge, &[]));
    }

    b.begin(merge);
    let tag = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
    let is_zero = b.icmp(IntCond::Eq, tag, zero);
    b.br(Flags::NONE, is_zero, (check, &[]), (one_result, &[]));

    b.begin(check);
    let tag = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
    let still_zero = b.icmp(IntCond::Eq, tag, zero);
    b.br(Flags::NONE, still_zero, (zero_result, &[]), (inconsistent, &[]));

    for (block, value) in [(zero_result, 19), (one_result, 47), (inconsistent, 83)] {
        b.begin(block);
        b.slot_dead(slot);
        let value = b.iconst(Ty::I32, value);
        b.ret(&[value]);
    }
    must_ok_msg(b.finish_verified(), "valid enum tag phi fixture").into_func()
}

fn build_dst_pointer_bump<'a>(alloc: Alloc<'a>, stride: u128, flags: Flags) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let loop_block = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let count = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let stride = b.iconst(Ty::I64, stride);
    b.jump((loop_block, &[base, count, zero]));

    b.begin(loop_block);
    let ptr = b.param(Ty::PTR);
    let left = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let next = b.ptr_add(Flags::NONE, ptr, stride);
    let item = b.load(Ty::I64, flags, ptr, 0, MemAttrs::aligned(0));
    let sum = b.binary(Op::Add, Flags::NONE, acc, item);
    let remaining = b.binary(Op::Sub, Flags::NONE, left, one);
    let again = b.icmp(IntCond::Ne, remaining, zero);
    b.br(Flags::NONE, again, (loop_block, &[next, remaining, sum]), (exit, &[sum]));

    b.begin(exit);
    let result = b.param(Ty::I64);
    b.ret(&[result]);
    must_ok_msg(b.finish_verified(), "valid pointer bump fixture").into_func()
}

#[test]
fn rebased_volatile_load_can_return_from_outside_the_allocation() {
    let alloc = heap().alloc();
    let original = build_dst_pointer_bump(alloc, 16, Flags::INBOUNDS | Flags::VOLATILE);
    let optimized = must_ok_msg(
        apply_rules(original.view(), RuleFuel::aggressive(), alloc),
        "rebase the loop load",
    );
    assert_eq!(optimized.stats.bump_rewrites, 1);
    let mut mem = EvalMem::new();
    let buf = mem.alloc_bytes(&37u64.to_le_bytes(), true, 0, alloc).0;
    let args = [SimVal::Ptr { alloc: buf, offset: 0 }, SimVal::Scalar(1)];
    let before = eval(original.view(), &args, &mut mem, &NoCallees, alloc);
    let after = eval(optimized.func.view(), &args, &mut mem, &NoCallees, alloc);
    assert_eq!(before.outcome, EvalOutcome::Returned([37, 0], 1));
    assert_eq!(after.outcome, before.outcome);
    assert_eq!(after.memory_digest, before.memory_digest);
    mem.drop_with(alloc);
}

fn build_dst_slicecmp<'a>(alloc: Alloc<'a>) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let lhs = b.param(Ty::PTR);
    let rhs = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let cmp = b.memcmp(lhs, rhs, len, MemAttrs::aligned(0));
    let zero = b.iconst(Ty::I32, 0);
    let lt = b.icmp(IntCond::Slt, cmp, zero);
    let gt = b.icmp(IntCond::Sgt, cmp, zero);
    let lt = b.convert(Op::Zext, Flags::NONE, Ty::I32, lt);
    let gt = b.convert(Op::Zext, Flags::NONE, Ty::I32, gt);
    let sign = b.binary(Op::Sub, Flags::NONE, gt, lt);
    b.ret(&[sign]);
    must_ok_msg(b.finish_verified(), "valid slice comparison fixture").into_func()
}

const DST_SWITCH_STRINGS: [&[u8]; 5] = [b"a", b"berry", b"cat", b"drizzle", b"fallback"];

fn build_dst_switch_lut<'a>(
    ints: &[u64],
    shape: LutShape,
    min: u128,
    alloc: Alloc<'a>,
) -> Func<Alloc<'a>> {
    let mut b = Builder::new_in(64, alloc);
    let inputs = [Param::of(Ty::I32)];
    let sig = match shape {
        LutShape::Int(ty) => b.sig(Conv::C, Variadic::No, &inputs, &[Param::of(ty)]),
        LutShape::Str => b.sig(
            Conv::C, Variadic::No, &inputs, &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        ),
    };
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let default = b.create_block(BlockKind::Normal);
    let n = if shape == LutShape::Str { 4 } else { ints.len() - 1 };
    let mut cases: [(u128, (Block, &[Value])); 8] = [(0, (default, &[])); 8];
    for (key, case) in cases[..n].iter_mut().enumerate() {
        *case = (min + index_payload(key), (b.create_block(BlockKind::Normal), &[]));
    }
    b.begin(entry);
    let key = b.param(Ty::I32);
    b.switch(key, (default, &[]), &cases[..n]);
    for (index, block) in cases[..n]
        .iter()
        .map(|&(_, (block, _))| block)
        .chain(core::iter::once(default))
        .enumerate()
    {
        b.begin(block);
        if let LutShape::Int(ty) = shape {
            let value = b.iconst(ty, u128::from(ints[index]));
            b.ret(&[value]);
        } else {
            let bytes = DST_SWITCH_STRINGS[index];
            let data = b.data(bytes, 0, &[]);
            let ptr = b.data_addr(data);
            let len = b.iconst(Ty::I64, index_payload(bytes.len()));
            b.ret(&[ptr, len]);
        }
    }
    must_ok_msg(b.finish_verified(), "valid dense switch fixture").into_func()
}

fn check_idiom_scalar(
    kernel: &'static str,
    before: View<'_>,
    after: View<'_>,
    args: &[SimVal],
    expected: u128,
    mem: &mut EvalMem,
    alloc: Alloc<'_>,
) -> Result<(), Broken<OptMismatch>> {
    let before = eval(before, args, mem, &NoCallees, alloc).outcome;
    let after = eval(after, args, mem, &NoCallees, alloc).outcome;
    if before != EvalOutcome::Returned([expected, 0], 1) || before != after {
        return Err(Broken::Oracle(OptMismatch::ValueOrMem {
            kernel,
            before,
            after,
            mem_differs: false,
        }));
    }
    Ok(())
}

#[test]
fn dense_affine_switch_uses_wrapping_arithmetic_without_data() {
    let alloc = heap().alloc();
    for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
        let mask = must_ok_msg(u64::try_from(super::width_mask(ty.bits(64))), "at most 64 bits");
        for step in [1i64, -1, 2, -2, 4, 8] {
            let base = if step < 0 { 1 } else { mask - 1 };
            let mut values = [93u64; 5];
            for (i, value) in (0i64..).zip(values[..4].iter_mut()) {
                *value = base.wrapping_add(u64::from_ne_bytes((step * i).to_ne_bytes())) & mask;
            }
            let original = build_dst_switch_lut(&values, LutShape::Int(ty), 19, alloc);
            let optimized = must_ok_msg(
                apply_rules(original.view(), RuleFuel::aggressive(), alloc),
                "lower affine switch",
            );
            let view = optimized.func.view();
            assert_eq!(count_op(view, Op::Switch), 0);
            assert_eq!(count_op(view, Op::Load), 0);
            assert_eq!(count_op(view, Op::DataAddr), 0);
            assert!(view.datas.is_empty() && view.data_bytes.is_empty());
            let mut mem = EvalMem::new();
            for key in 18u128..=23 {
                let index = must_ok_msg(usize::try_from(key.wrapping_sub(19).min(4)), "bounded by four");
                must_ok_msg(
                    check_idiom_scalar(
                        "affine switch", original.view(), view, &[SimVal::Scalar(key)],
                        u128::from(values[index]), &mut mem, alloc,
                    ),
                    "affine switch must preserve each case and both default edges",
                );
            }
            mem.drop_with(alloc);
        }
    }
}

#[test]
fn dense_non_affine_switch_uses_narrowest_lossless_table() {
    let alloc = heap().alloc();
    // The first three entries look affine. The last one breaks the pattern.
    for (ty, first, last, storage, extension) in [
        (Ty::I64, 3, 255, Ty::I8, Some(Op::Zext)),
        (Ty::I64, 3, 65535, Ty::I16, Some(Op::Zext)),
        (Ty::I64, 3, u64::from(u32::MAX), Ty::I32, Some(Op::Zext)),
        (Ty::I64, 3, u64::from_ne_bytes((-128i64).to_ne_bytes()), Ty::I8, Some(Op::Sext)),
        (Ty::I64, 3, u64::from_ne_bytes((-32768i64).to_ne_bytes()), Ty::I16, Some(Op::Sext)),
        (Ty::I64, 3, u64::from_ne_bytes(i64::from(i32::MIN).to_ne_bytes()), Ty::I32, Some(Op::Sext)),
        (Ty::I64, 3, 1u64 << 32, Ty::I64, None),
        (Ty::I64, 3, u64::from_ne_bytes((-2147483649i64).to_ne_bytes()), Ty::I64, None),
        // These extrema fit separately in a byte or word, but require opposite extensions.
        (Ty::I64, 253, u64::MAX, Ty::I16, Some(Op::Sext)),
        (Ty::I64, 1u64 << 31, u64::MAX, Ty::I64, None),
        (Ty::I32, 3, 0xffff_ff9c, Ty::I8, Some(Op::Sext)),
        (Ty::I32, 3, 32768, Ty::I16, Some(Op::Zext)),
        (Ty::I16, 3, 0xffff, Ty::I8, Some(Op::Sext)),
        (Ty::I16, 3, 255, Ty::I8, Some(Op::Zext)),
    ] {
        let values = [first, first + 1, first + 2, last, 19];
        let original = build_dst_switch_lut(&values, LutShape::Int(ty), 0, alloc);
        let optimized = must_ok_msg(
            apply_rules(original.view(), RuleFuel::aggressive(), alloc),
            "lower non-affine switch",
        );
        let view = optimized.func.view();
        let stride = storage.bits(64) / 8;
        assert_eq!(view.datas.len(), 1);
        assert_eq!(view.datas[0].bytes_len, 4 * stride);
        assert_eq!(view.datas[0].align, stride.trailing_zeros());
        assert_eq!(count_op(view, Op::Load), 1);
        let load = must_some_msg((0..view.len()).find(|&i| view.op(i) == Op::Load), "table load");
        let load_id = must_ok_msg(u32::try_from(load), "fixture load ID");
        assert_eq!(view.ty(Value(load_id)), storage);
        if let Some(op) = extension {
            assert_eq!(view.op(load + 1), op);
            assert_eq!(view.operands(load + 1).value(), Value(load_id));
            assert_eq!(view.ty(Value(load_id + 1)), ty);
        }
        let mut mem = EvalMem::new();
        for (key, value) in values.into_iter().enumerate() {
            must_ok_msg(
                check_idiom_scalar(
                    "narrow switch", original.view(), view, &[SimVal::Scalar(index_payload(key))],
                    u128::from(value), &mut mem, alloc,
                ),
                "the load and extension must reconstruct each result",
            );
        }
        mem.drop_with(alloc);
    }
}

fn dst_returned_string<'m>(outcome: &EvalOutcome, mem: &'m EvalMem) -> Option<&'m [u8]> {
    let EvalOutcome::ReturnedValues([SimVal::Ptr { alloc: buf, offset }, SimVal::Scalar(len)], 2) =
        *outcome
    else {
        return None;
    };
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    mem.bytes(AllocId(buf))?.get(start..end)
}

/// The invariant: the pipeline exercises each rewrite on an observable fixture.
/// The refinement: tag promotion, pointer bumping, slice comparison, and dense lookups preserve
/// the scalar result or the live bytes and length of a returned static string.
#[test]
fn dst_tagphi_bump_slicecmp_switch_lut_equivalence() {
    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let alloc = heap().alloc();
        let cfg = RuleFuel::aggressive();
        let n = tape.int_in(1usize..=8, "pointer iteration length");
        let words = core::array::from_fn::<_, 8, _>(|_| tape.int_in(-900i64..=900, "word"));
        let lhs = core::array::from_fn::<_, 8, _>(|_| tape.int_in(1u8..=254, "slice byte"));
        let strided_len = tape.int_in(2usize..=8, "slice length");
        let arm_count = tape.int_in(4usize..=8, "switch arm count");
        let max_key = must_ok_msg(usize::try_from(u32::MAX), "32-bit index");
        let ints = core::array::from_fn::<_, 9, _>(|_| {
            u64::from(tape.int_in(0u32..=1_000_000, "switch result"))
        });
        let input = tape.int_in(1u32..=1000, "nonzero enum input");

        let tagphi = build_dst_enum_tag_phi(alloc);
        let bump = build_dst_pointer_bump(alloc, 8, Flags::NONE);
        let compare = build_dst_slicecmp(alloc);
        let switch_int = build_dst_switch_lut(&ints[..=arm_count], LutShape::Int(Ty::I32), 0, alloc);
        let switch_str = build_dst_switch_lut(&[], LutShape::Str, 0, alloc);

        for (kernel, baseline) in [
            ("tagphi", tagphi),
            ("bump", bump),
            ("slicecmp", compare),
            ("integer switch LUT", switch_int),
            ("string switch LUT", switch_str),
        ] {
            let optimized = must_ok_msg(apply_rules(baseline.view(), cfg, alloc), "optimize Rust idiom");
            let reached = if kernel == "tagphi" {
                optimized.stats.tagphi_promoted
            } else if kernel == "bump" {
                optimized.stats.bump_rewrites
            } else if kernel == "slicecmp" {
                optimized.stats.slicecmp_inlined
            } else {
                optimized.stats.switch_lut_emitted
            };
            let optimized = optimized.func;
            if reached == 0 {
                return Err(Broken::Oracle(OptMismatch::StructuralInvariant {
                    kernel,
                    why: "expected rewrite was not reached",
                }));
            }

            let mut mem = EvalMem::new();
            let result = (|| {
                let scalar = |args: &[SimVal], expected, mem: &mut EvalMem| {
                    check_idiom_scalar(
                        kernel, baseline.view(), optimized.view(), args, expected, mem, alloc,
                    )
                };
                if kernel == "tagphi" {
                    scalar(&[SimVal::Scalar(0)], 19, &mut mem)?;
                    scalar(&[SimVal::Scalar(u128::from(input))], 47, &mut mem)?;
                } else if kernel == "bump" {
                    let buf = mem.alloc_bytes(words.map(i64::to_le_bytes).as_flattened(), false, 3, alloc).0;
                    let expected = i64_payload(words[..n].iter().sum::<i64>());
                    check_idiom_scalar(
                        kernel,
                        baseline.view(),
                        optimized.view(),
                        &[SimVal::Ptr { alloc: buf, offset: 0 }, SimVal::Scalar(index_payload(n))],
                        expected,
                        &mut mem,
                        alloc,
                    )?;
                } else if kernel == "slicecmp" {
                    let null = SimVal::Ptr { alloc: u32::MAX, offset: 0 };
                    scalar(&[null, null, SimVal::Scalar(0)], 0, &mut mem)?;
                    let a = mem.alloc_bytes(&lhs, true, 0, alloc).0;
                    for (len, diff, expected) in [
                        (1, Some((0, 1i16)), u32::MAX),
                        (strided_len, Some((0, -1)), 1),
                        (strided_len, Some((strided_len - 1, 1)), u32::MAX),
                        (strided_len, None, 0),
                    ] {
                        let mut rhs = lhs;
                        if let Some((index, delta)) = diff {
                            let [low, _] = (i16::from(rhs[index]) + delta).to_le_bytes();
                            rhs[index] = low;
                        }
                        let b = mem.alloc_bytes(&rhs, true, 0, alloc).0;
                        scalar(
                            &[
                                SimVal::Ptr { alloc: a, offset: 0 },
                                SimVal::Ptr { alloc: b, offset: 0 },
                                SimVal::Scalar(index_payload(len)),
                            ],
                            u128::from(expected),
                            &mut mem,
                        )?;
                    }
                } else if kernel == "integer switch LUT" {
                    for key in (0..=arm_count).chain(core::iter::once(max_key)) {
                        scalar(
                            &[SimVal::Scalar(index_payload(key))],
                            u128::from(ints[key.min(arm_count)]),
                            &mut mem,
                        )?;
                    }
                } else {
                    for key in (0..=4).chain(core::iter::once(max_key)) {
                        let args = [SimVal::Scalar(index_payload(key))];
                        let before =
                            eval(baseline.view(), &args, &mut mem, &NoCallees, alloc)
                                .outcome;
                        let after =
                            eval(optimized.view(), &args, &mut mem, &NoCallees, alloc)
                                .outcome;
                        let expected = Some(DST_SWITCH_STRINGS[key.min(4)]);
                        if dst_returned_string(&before, &mem) != expected
                            || dst_returned_string(&after, &mem) != expected
                        {
                            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                                kernel,
                                before,
                                after,
                                mem_differs: true,
                            }));
                        }
                    }
                }
                Ok(())
            })();
            mem.drop_with(alloc);
            result?;
        }
        Ok(())
    });
}

/// Proves Treewidth / Statewalk DP exact DAG + effect extraction achieves strictly lower exact DAG
/// cost than greedy local extraction (`treewidth_dp_extractions > 0`, `treewidth_dp_cost_saved > 0`,
/// zero fallbacks for `tw <= 6`) with 100% bit-exact return value & observable memory effect order.
#[test]
fn treewidth_dp_shared_dag_beats_greedy_and_preserves_semantics() {
    let alloc = heap().alloc();
    let cfg = RuleFuel::aggressive();

    let shift_dag = build_shared_dag_shift_add_kernel(alloc);
    let shift_opt =
        must_ok_msg(apply_rules(shift_dag.view(), cfg, alloc), "opt shift shared DAG");
    assert!(
        shift_opt.stats.treewidth_dp_extractions > 0,
        "Treewidth DP must extract shift-add shared DAG"
    );
    assert!(
        shift_opt.stats.treewidth_dp_cost_saved > 0,
        "Treewidth DP must save DAG cost over greedy on shift-add shared DAG"
    );
    assert_eq!(shift_opt.stats.treewidth_dp_fallbacks, 0, "small-tw DAG must not fall back");
    assert!(
        count_op(shift_opt.func.view(), Op::Mul) < count_op(shift_dag.view(), Op::Mul),
        "Treewidth DP must eliminate multiplies by sharing shift subexpressions"
    );

    let dist_dag = build_shared_dag_distributivity_kernel(alloc);
    let dist_opt = must_ok_msg(apply_rules(dist_dag.view(), cfg, alloc), "opt distributivity shared DAG");
    assert!(
        dist_opt.stats.treewidth_dp_extractions > 0,
        "Treewidth DP must extract distributivity shared DAG"
    );
    assert!(
        dist_opt.stats.treewidth_dp_cost_saved >= 3,
        "Treewidth DP must save >= 3 DAG cost over greedy when mul roots are already pinned"
    );
    assert_eq!(dist_opt.stats.treewidth_dp_fallbacks, 0, "small-tw DAG must not fall back");

    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let x = tape.int_in(-100_000i64..=100_000, "x");
        let y = tape.int_in(-100_000i64..=100_000, "y");
        let a = tape.int_in(-10_000i64..=10_000, "a");
        let b_val = tape.int_in(-10_000i64..=10_000, "b");
        let k = tape.int_in(-1_000i64..=1_000, "k");

        // 1. Shift-add + cascaded multiplier shared DAG equivalence + observable store/load order.
        let mut ma = EvalMem::new();
        let mut mb = EvalMem::new();
        let oa = ma.alloc_buf(8, alloc);
        let ob = mb.alloc_buf(8, alloc);
        let before = eval(
            shift_dag.view(),
            &[
                SimVal::Scalar(i64_payload(x)),
                SimVal::Scalar(i64_payload(y)),
                SimVal::Ptr { alloc: oa, offset: 0 },
            ],
            &mut ma,
            &NoCallees,
            alloc,
        );
        let after = eval(
            shift_opt.func.view(),
            &[
                SimVal::Scalar(i64_payload(x)),
                SimVal::Scalar(i64_payload(y)),
                SimVal::Ptr { alloc: ob, offset: 0 },
            ],
            &mut mb,
            &NoCallees,
            alloc,
        );
        let mem_eq = ma.bytes(AllocId(oa)) == mb.bytes(AllocId(ob));
        ma.drop_with(alloc);
        mb.drop_with(alloc);
        assert!(!matches!(before.outcome, EvalOutcome::EvalFailed(_)), "{:?}", before.outcome);
        if !matches!(before.outcome, EvalOutcome::Returned(_, 1))
            || before.outcome != after.outcome
            || !mem_eq
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "treewidth_dp_shift_add_dag",
                before: before.outcome,
                after: after.outcome,
                mem_differs: !mem_eq,
            }));
        }

        // 2. Distributivity reverse-sharing DAG equivalence + observable store/load order.
        let mut ma2 = EvalMem::new();
        let mut mb2 = EvalMem::new();
        let oa2 = ma2.alloc_buf(8, alloc);
        let ob2 = mb2.alloc_buf(8, alloc);
        let before2 = eval(
            dist_dag.view(),
            &[
                SimVal::Scalar(i64_payload(a)),
                SimVal::Scalar(i64_payload(b_val)),
                SimVal::Scalar(i64_payload(k)),
                SimVal::Ptr { alloc: oa2, offset: 0 },
            ],
            &mut ma2,
            &NoCallees,
            alloc,
        );
        let after2 = eval(
            dist_opt.func.view(),
            &[
                SimVal::Scalar(i64_payload(a)),
                SimVal::Scalar(i64_payload(b_val)),
                SimVal::Scalar(i64_payload(k)),
                SimVal::Ptr { alloc: ob2, offset: 0 },
            ],
            &mut mb2,
            &NoCallees,
            alloc,
        );
        let mem_eq2 =
            ma2.bytes(AllocId(oa2)) == mb2.bytes(AllocId(ob2));
        ma2.drop_with(alloc);
        mb2.drop_with(alloc);
        assert!(!matches!(before2.outcome, EvalOutcome::EvalFailed(_)), "{:?}", before2.outcome);
        if !matches!(before2.outcome, EvalOutcome::Returned(_, 1))
            || before2.outcome != after2.outcome
            || !mem_eq2
        {
            return Err(Broken::Oracle(OptMismatch::ValueOrMem {
                kernel: "treewidth_dp_distributivity_dag",
                before: before2.outcome,
                after: after2.outcome,
                mem_differs: !mem_eq2,
            }));
        }
        Ok(())
    });
}
