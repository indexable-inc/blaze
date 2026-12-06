//! End-to-End Semantic Eval + Cost / Instruction-Count Oracle Tests for the High-Level
//! Functional -> Silicon-Floor Optimizer Pipeline:
//! 1. `#[blaze::pure]` (`FnAttrs::PURE` -> `FnSummary::is_pure` -> `Flags::PURE`) CSE, LICM
//!    across arbitrary memory stores, PRE, and DCE (plus pointer-taking soundness control).
//! 2. Whole-program `defunctionalize_auto` + ThinLTO collapsing higher-order closure combinators
//!    to 0 `CallIndirect`s (plus open-world `CallIndirect` soundness control).
//! 3. `stream_fusion::fuse_streams` simplifying `Option`-tagged iterator loops & `.filter().map().fold()`
//!    diamonds into canonical `HeaderBody` loops that immediately vectorize via 128-bit SIMD.
//! 4. `promote_heap_to_stack` -> `rewrite_local_aos_to_soa` -> `auto_vectorize_loops` splitting
//!    a non-escaping 64B AoS buffer into unit-stride hot columns and dropping cold stores.

use blaze_own::{Erased, Vec, testing::TestHeap};

use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    body::{Bodies, BodyId, Target},
    builder::{Builder, Full, MemAttrs, Param, Variadic},
    eval::{self, Outcome, Val},
    func::{Conv, FnAttrs, Inline, RefId, RefKind, SlotKind},
    inline::{InlinePolicy, NoWeights},
    lto::{ModuleBody, NoIndirectProfiles, OptLtoOpts, lto_optimize_module_opt},
    parse, persist,
    pre::eliminate_partial_redundancies,
    print,
    simplify::{
        AegraphOpts, AllocRole, aegraph_optimize, apply_semantic_proofs_auto, auto_vectorize_loops,
        dead, fuse_streams, hoist_loop_invariants, promote_heap_to_stack, rewrite_local_aos_to_soa,
    },
    summary::FnSummary,
    verify,
};

const FUEL: u64 = 200_000;

fn count_op(view: View<'_>, op: Op) -> usize {
    (0..view.len()).filter(|&i| view.op(i) == op).count()
}

fn count_op_in_block(view: View<'_>, b: u32, op: Op) -> usize {
    view.block(Block(b)).filter(|&i| view.op(i) == op).count()
}

struct PureBank<'a> {
    root_id: BodyId,
    pure_id: BodyId,
    pure_load_id: BodyId,
    impure_id: BodyId,
    pure_view: View<'a>,
    pure_load_view: View<'a>,
    impure_view: View<'a>,
}

impl Bodies for PureBank<'_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        if from != self.root_id {
            return None;
        }
        match reference.0 {
            0 => Some((self.pure_id, self.pure_view)),
            1 => Some((self.pure_load_id, self.pure_load_view)),
            2 => Some((self.impure_id, self.impure_view)),
            _ => None,
        }
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        self.callee(from, reference).map(|(id, _)| Target::Func(id))
    }
}

/// Builds a `#[blaze::pure]` (`FnAttrs::PURE`, `Inline::Never`) function: `fn(a: i64, b: i64) -> i64 { (a * 3) ^ (b + 7) }`.
fn build_pure_math_fn() -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    b.set_attrs(FnAttrs::default().with_pure().with_inline(Inline::Never));
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let k3 = b.iconst(Ty::I64, 3);
    let k7 = b.iconst(Ty::I64, 7);
    let p = b.binary(Op::Mul, Flags::NONE, a, k3);
    let q = b.binary(Op::Add, Flags::NONE, bv, k7);
    let r = b.binary(Op::Xor, Flags::NONE, p, q);
    b.ret(&[r]);
    b.finish_checked().unwrap()
}

/// Builds a pointer-taking `#[blaze::pure]` (`FnAttrs::PURE`, `Inline::Never`) function: `fn(p: ptr) -> i64 { *p }`.
fn build_pure_load_fn() -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    b.set_attrs(FnAttrs::default().with_pure().with_inline(Inline::Never));
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p = b.param(Ty::PTR);
    let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
    b.ret(&[v]);
    b.finish_checked().unwrap()
}

#[test]
fn pure_proof_to_lir_attrs_hoists_cse_pre_dce_across_stores() {
    let pure_fn = build_pure_math_fn();
    let pure_load_fn = build_pure_load_fn();

    // 1. Verify `FnAttrs::PURE` persists, round-trips through text print/parse, and surfaces in `FnSummary::is_pure`.
    assert!(FnAttrs(pure_fn.view().head.attrs).is_pure());
    let summary = FnSummary::compute(pure_fn.view(), &TestHeap);
    assert!(summary.is_pure, "FnSummary::is_pure must reflect FnAttrs::PURE");
    let bytes = persist::to_bytes_in(&pure_fn.view(), TestHeap);
    let aligned = blaze_format::AlignedIn::copy_from(&bytes, TestHeap);
    let rt_view = persist::read(&aligned).expect("persisted FnAttrs::PURE LIR reads cleanly");
    assert!(FnAttrs(rt_view.head.attrs).is_pure());
    let text = print(pure_fn.view());
    let parsed = parse(&text).expect("printed FnAttrs::PURE LIR parses cleanly");
    assert!(FnAttrs(parsed.view().head.attrs).is_pure());

    // 2. Build a loop with a memory `Op::Store` BEFORE a `Flags::PURE` call inside the loop body,
    //    plus a duplicate `Flags::PURE` call after another store, plus a dead unused `Flags::PURE` call.
    let loop_fn = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let pure_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let pure_ref = b.reference(RefKind::Func, 0);
        let scratch = b.slot(8, 3, SlotKind::Named);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let sp = b.slot_addr(scratch);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero, sp, 0, MemAttrs::aligned(3));
        // Dead unused `Flags::PURE` call (must be DCE'd by `dead()`).
        let _dead_call = b.call(Flags::PURE, pure_ref, pure_sig, &[bv, a]);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        // Arbitrary memory store BEFORE the pure call inside the loop body!
        b.store(Flags::NONE, i, sp, 0, MemAttrs::aligned(3));
        let p1 = b.call(Flags::PURE, pure_ref, pure_sig, &[a, bv]);
        // Second store + duplicate identical `Flags::PURE` call!
        b.store(Flags::NONE, p1, sp, 0, MemAttrs::aligned(3));
        let p2 = b.call(Flags::PURE, pure_ref, pure_sig, &[a, bv]);
        let pair = b.binary(Op::Add, Flags::NONE, p1, p2);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, pair);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let last_stored = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
        let out = b.binary(Op::Add, Flags::NONE, acc, last_stored);
        b.ret(&[out]);
        b.finish_checked().unwrap()
    };

    let root_id = BodyId([1u8; 32]);
    let pure_id = BodyId([2u8; 32]);
    let pure_load_id = BodyId([3u8; 32]);
    let impure_id = BodyId([4u8; 32]);
    let bank = PureBank {
        root_id,
        pure_id,
        pure_load_id,
        impure_id,
        pure_view: pure_fn.view(),
        pure_load_view: pure_load_fn.view(),
        impure_view: pure_fn.view(),
    };

    // Before: 3 total calls (1 dead in entry + 2 inside loop body).
    assert_eq!(count_op(loop_fn.view(), Op::Call), 3);
    assert_eq!(count_op_in_block(loop_fn.view(), 2, Op::Call), 2);

    // 2a. `dce::dead` eliminates the unused `Flags::PURE` call in entry (`3 -> 2`).
    let after_dce = dead(loop_fn.view(), TestHeap).unwrap();
    assert_eq!(count_op(after_dce.view(), Op::Call), 2, "dead() must DCE unused Flags::PURE call");

    // 2b. `semproof::apply_semantic_proofs_auto` deduplicates across stores AND hoists OUT of the loop body (`2 -> 0` in loop)!
    let after_sem = apply_semantic_proofs_auto(after_dce.view(), TestHeap).unwrap();
    assert_eq!(after_sem.stats.pure_calls_deduped, 1, "semproof must CSE duplicate Flags::PURE call across store");
    assert_eq!(after_sem.stats.pure_calls_hoisted, 1, "semproof must hoist Flags::PURE call out of loop body across store");
    assert_eq!(count_op(after_sem.func.view(), Op::Call), 1);
    assert_eq!(count_op_in_block(after_sem.func.view(), 0, Op::Call), 1, "hoisted call must live in entry preheader");
    assert_eq!(count_op_in_block(after_sem.func.view(), 2, Op::Call), 0, "loop body must contain 0 calls");

    // 2c. `licm::hoist_loop_invariants` and `aegraph_optimize` ALSO hoist & CSE `Flags::PURE` out of the loop across stores!
    let (after_licm, licm_hoisted) = hoist_loop_invariants(after_dce.view(), TestHeap).unwrap();
    assert!(licm_hoisted >= 1, "hoist_loop_invariants must hoist Flags::PURE call out of loop across stores");
    assert_eq!(count_op_in_block(after_licm.view(), 2, Op::Call), 0, "hoist_loop_invariants must leave 0 calls in loop body");
    let erased = Erased::new(TestHeap);
    let after_eg = aegraph_optimize(after_licm.view(), AegraphOpts::new(true), erased.handle()).unwrap();
    assert_eq!(count_op(after_eg.func.view(), Op::Call), 1, "aegraph + LICM must collapse 2 pure calls across stores to 1");
    assert_eq!(
        count_op_in_block(after_eg.func.view(), 0, Op::Call),
        1,
        "LICM + aegraph must hoist Flags::PURE call into preheader across stores"
    );

    // 2d. `pre::eliminate_partial_redundancies` ALSO eliminates redundant `Flags::PURE` calls across stores!
    let (after_pre, pre_stats) = eliminate_partial_redundancies(after_dce.view(), TestHeap).unwrap();
    assert!(
        pre_stats.redundancies_eliminated >= 1,
        "pre must eliminate duplicate Flags::PURE call across store"
    );
    assert!(count_op(after_pre.view(), Op::Call) < count_op(after_dce.view(), Op::Call));

    // Bit-exact `eval::run_calls_in` equivalence across ALL 4 transformed IRs!
    for &(n, a, bv) in &[(0u128, 10u128, 20u128), (1, 7, 13), (5, 42, 99), (12, 123, 456)] {
        let args = [Val::Int(n), Val::Int(a), Val::Int(bv)];
        let orig = eval::run_calls_in(loop_fn.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        let dce_v = eval::run_calls_in(after_dce.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        let sem_v = eval::run_calls_in(after_sem.func.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        let eg_v = eval::run_calls_in(after_eg.func.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        let pre_v = eval::run_calls_in(after_pre.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        assert_eq!(dce_v, orig, "dead mismatch at ({n},{a},{bv})");
        assert_eq!(sem_v, orig, "semproof mismatch at ({n},{a},{bv})");
        assert_eq!(eg_v, orig, "egraph mismatch at ({n},{a},{bv})");
        assert_eq!(pre_v, orig, "pre mismatch at ({n},{a},{bv})");
    }

    // 3. Negative soundness control: pointer-taking `Flags::PURE` call across a store MUST NOT be CSE'd!
    let ptr_pure_fn = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let pl_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let _r0 = b.reference(RefKind::Func, 0);
        let load_ref = b.reference(RefKind::Func, 1);
        let s = b.slot(8, 3, SlotKind::Named);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let sp = b.slot_addr(s);
        b.store(Flags::NONE, x, sp, 0, MemAttrs::aligned(3));
        let v1 = b.call(Flags::PURE, load_ref, pl_sig, &[sp]);
        let k99 = b.iconst(Ty::I64, 99);
        b.store(Flags::NONE, k99, sp, 0, MemAttrs::aligned(3));
        let v2 = b.call(Flags::PURE, load_ref, pl_sig, &[sp]);
        let sum = b.binary(Op::Add, Flags::NONE, v1, v2);
        b.ret(&[sum]);
        b.finish_checked().unwrap()
    };
    let want_ptr = eval::run_calls_in(ptr_pure_fn.view(), root_id, &[Val::Int(10)], FUEL, &bank, TestHeap).unwrap();
    let sem_ptr = apply_semantic_proofs_auto(ptr_pure_fn.view(), TestHeap).unwrap().func;
    let eg_ptr = aegraph_optimize(ptr_pure_fn.view(), AegraphOpts::new(true), erased.handle())
        .unwrap()
        .func;
    let (pre_ptr, _) = eliminate_partial_redundancies(ptr_pure_fn.view(), TestHeap).unwrap();
    assert_eq!(eval::run_calls_in(sem_ptr.view(), root_id, &[Val::Int(10)], FUEL, &bank, TestHeap).unwrap(), want_ptr);
    assert_eq!(eval::run_calls_in(eg_ptr.view(), root_id, &[Val::Int(10)], FUEL, &bank, TestHeap).unwrap(), want_ptr);
    assert_eq!(eval::run_calls_in(pre_ptr.view(), root_id, &[Val::Int(10)], FUEL, &bank, TestHeap).unwrap(), want_ptr);

    // 4. Whole-program LTO propagation: unflagged `Op::Call` to `FnAttrs::PURE` callee gets `Flags::PURE`
    //    stamped automatically by `lto_optimize_module_opt` and hoisted out of a loop with stores!
    let lto_caller = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let pure_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let pure_ref = b.reference(RefKind::Func, 0);
        let scratch = b.slot(8, 3, SlotKind::Named);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let sp = b.slot_addr(scratch);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero, sp, 0, MemAttrs::aligned(3));
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        b.store(Flags::NONE, i, sp, 0, MemAttrs::aligned(3));
        // Unflagged `Flags::NONE` call to `pure_fn` (`FnAttrs::PURE`, `Inline::Never`)!
        let p = b.call(Flags::NONE, pure_ref, pure_sig, &[a, bv]);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, p);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        b.ret(&[acc]);
        b.finish_checked().unwrap()
    };
    let mut module = Vec::with_capacity_in(2, TestHeap);
    module.push(ModuleBody { id: root_id, func: lto_caller.view().to_func_in(TestHeap) });
    module.push(ModuleBody { id: pure_id, func: pure_fn.view().to_func_in(TestHeap) });
    let lto_out = lto_optimize_module_opt(
        module,
        &bank,
        &NoWeights,
        &NoIndirectProfiles,
        InlinePolicy::default(),
        OptLtoOpts { auto_vectorize: false, scalar_unroll: false, superopt: None, ..OptLtoOpts::default() },
        TestHeap,
    )
    .unwrap();
    let opt_caller = lto_out.bodies[0].func.view();
    verify(opt_caller).unwrap();
    // The call to `pure_fn` (`Inline::Never` + `FnAttrs::PURE`) must have `Flags::PURE` stamped
    // AND be hoisted out of the loop body into block 0!
    assert_eq!(count_op(opt_caller, Op::Call), 1);
    assert_eq!(
        count_op_in_block(opt_caller, 0, Op::Call),
        1,
        "LTO must stamp Flags::PURE from FnAttrs::PURE and hoist pure call into entry block!\n{}",
        print(opt_caller)
    );
    let call_inst = (0..opt_caller.len()).find(|&i| opt_caller.op(i) == Op::Call).unwrap();
    assert!(Flags(opt_caller.flags[call_inst]).contains(Flags::PURE));
    for &(n, a, bv) in &[(0u128, 5u128, 9u128), (1, 5, 9), (8, 17, 23)] {
        let args = [Val::Int(n), Val::Int(a), Val::Int(bv)];
        let want = eval::run_calls_in(lto_caller.view(), root_id, &args, FUEL, &bank, TestHeap).unwrap();
        let got = eval::run_calls_in(opt_caller, root_id, &args, FUEL, &bank, TestHeap).unwrap();
        assert_eq!(got, want, "LTO pure hoist mismatch at ({n},{a},{bv})");
    }
}

struct HigherOrderBank<'a> {
    driver_id: BodyId,
    apply_id: BodyId,
    inc_id: BodyId,
    mul_id: BodyId,
    open_id: BodyId,
    apply_view: View<'a>,
    inc_view: View<'a>,
    mul_view: View<'a>,
}

impl Bodies for HigherOrderBank<'_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        if from == self.driver_id {
            match reference.0 {
                0 => Some((self.apply_id, self.apply_view)),
                1 => Some((self.inc_id, self.inc_view)),
                2 => Some((self.mul_id, self.mul_view)),
                _ => None,
            }
        } else if from == self.open_id {
            None
        } else {
            None
        }
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        self.callee(from, reference).map(|(id, _)| Target::Func(id))
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if id == self.apply_id {
            Some(self.apply_view)
        } else if id == self.inc_id {
            Some(self.inc_view)
        } else if id == self.mul_id {
            Some(self.mul_view)
        } else {
            None
        }
    }
}

#[test]
fn whole_program_defunc_collapses_higher_order_combinator_to_zero_indirect_calls() {
    let inc_fn = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let x = b.param(Ty::I64);
        let k3 = b.iconst(Ty::I64, 3);
        let r = b.binary(Op::Add, Flags::NONE, x, k3);
        b.ret(&[r]);
        b.finish_checked().unwrap()
    };
    let mul_fn = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let x = b.param(Ty::I64);
        let k5 = b.iconst(Ty::I64, 5);
        let r = b.binary(Op::Mul, Flags::NONE, x, k5);
        b.ret(&[r]);
        b.finish_checked().unwrap()
    };
    // Higher-order combinator: `fn apply_twice(f: fn(i64) -> i64, x: i64) -> i64 { f(f(x)) }`.
    let apply_twice = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let fn_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let fp = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let y = b.call_indirect(Flags::NONE, fp, fn_sig, &[x]);
        let z = b.call_indirect(Flags::NONE, fp, fn_sig, &[y]);
        b.ret(&[z]);
        b.finish_checked().unwrap()
    };
    // Driver passing closed closure choice `select(flag, inc_fn, mul_fn)` into `apply_twice`!
    let driver = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let apply_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let apply_ref = b.reference(RefKind::Func, 0);
        let inc_ref = b.reference(RefKind::Func, 1);
        let mul_ref = b.reference(RefKind::Func, 2);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let flag = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let f_inc = b.func_addr(inc_ref);
        let f_mul = b.func_addr(mul_ref);
        let fp = b.select(Flags::NONE, flag, f_inc, f_mul);
        let res = b.call(Flags::NONE, apply_ref, apply_sig, &[fp, x]);
        b.ret(&[res]);
        b.finish_checked().unwrap()
    };

    let driver_id = BodyId([10; 32]);
    let apply_id = BodyId([11; 32]);
    let inc_id = BodyId([12; 32]);
    let mul_id = BodyId([13; 32]);
    let open_id = BodyId([14; 32]);
    let bank = HigherOrderBank {
        driver_id,
        apply_id,
        inc_id,
        mul_id,
        open_id,
        apply_view: apply_twice.view(),
        inc_view: inc_fn.view(),
        mul_view: mul_fn.view(),
    };

    assert_eq!(count_op(apply_twice.view(), Op::CallIndirect), 2);

    let mut module = Vec::with_capacity_in(4, TestHeap);
    module.push(ModuleBody { id: driver_id, func: driver.view().to_func_in(TestHeap) });
    module.push(ModuleBody { id: apply_id, func: apply_twice.view().to_func_in(TestHeap) });
    module.push(ModuleBody { id: inc_id, func: inc_fn.view().to_func_in(TestHeap) });
    module.push(ModuleBody { id: mul_id, func: mul_fn.view().to_func_in(TestHeap) });

    let lto = lto_optimize_module_opt(
        module,
        &bank,
        &NoWeights,
        &NoIndirectProfiles,
        InlinePolicy::default(),
        OptLtoOpts { auto_vectorize: false, scalar_unroll: false, superopt: None, ..OptLtoOpts::default() },
        TestHeap,
    )
    .unwrap();

    let opt_driver = lto.bodies[0].func.view();
    let opt_open_apply = lto.bodies[1].func.view();
    verify(opt_driver).unwrap();
    verify(opt_open_apply).unwrap();

    // Cost proof: `driver` has 0 `CallIndirect`s and 0 `Call`s (fully defunctionalized & inlined!),
    // while open `apply_twice` (unknown external `fp` param) soundly preserves its 2 `CallIndirect`s!
    assert_eq!(
        count_op(opt_driver, Op::CallIndirect),
        0,
        "higher-order combinator driver must collapse to 0 CallIndirect!\n{}",
        print(opt_driver)
    );
    assert_eq!(
        count_op(opt_driver, Op::Call),
        0,
        "defunctionalized closure targets must inline completely into driver!\n{}",
        print(opt_driver)
    );
    assert_eq!(
        count_op(opt_open_apply, Op::CallIndirect),
        2,
        "open-world CallIndirect on unknown entry param must remain untouched"
    );

    // Semantic equivalence oracle via `eval::run_calls_in`!
    for flag in [0u128, 1] {
        for x in [0u128, 1, 7, 42, 100] {
            let args = [Val::Int(flag), Val::Int(x)];
            let before = eval::run_calls_in(driver.view(), driver_id, &args, FUEL, &bank, TestHeap).unwrap();
            let after = eval::run_calls_in(opt_driver, driver_id, &args, FUEL, &bank, TestHeap).unwrap();
            assert_eq!(after, before, "defunc+inline mismatch on flag={flag}, x={x}");
            let expected = if flag == 1 { x + 6 } else { x * 25 };
            assert_eq!(after, Outcome::Returned(alloc::vec![Val::Int(expected)]));
        }
    }
}

#[test]
fn stream_fusion_collapses_option_iterator_and_filter_map_fold_to_4x_simd() {
    // Models inlined + SROA'd `slice.iter().filter(|&x| x > 0).map(|x| x * 3).fold(0, |a, b| a + b)`:
    //   header(i, acc):
    //     in_bounds = icmp ult i, n
    //     opt_tag = select in_bounds, 1i8, 0i8
    //     switch opt_tag { 0 -> exit(), 1 -> body() }
    //   body():
    //     x = load i64 [ptr + (i << 3)]
    //     pos = icmp sgt x, 0
    //     i_next = add i, 1
    //     br pos, take(), skip()
    //   take():
    //     mapped = mul x, 3
    //     acc_next = add acc, mapped
    //     jump header(i_next, acc_next)
    //   skip():
    //     jump header(i_next, acc)
    //   exit():
    //     return acc
    let iter_fn = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, header, body, take, skip, exit] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero64 = b.iconst(Ty::I64, 0);
        let zero32 = b.iconst(Ty::I32, 0);
        b.jump((header, &[zero64, zero32]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I32);
        let in_bounds = b.icmp(IntCond::Ult, i, n);
        let tag_some = b.iconst(Ty::I8, 1);
        let tag_none = b.iconst(Ty::I8, 0);
        let opt_tag = b.select(Flags::NONE, in_bounds, tag_some, tag_none);
        b.switch(opt_tag, (exit, &[]), &[(0, (exit, &[])), (1, (body, &[]))]);

        b.begin(body);
        let sh2 = b.iconst(Ty::I64, 2);
        let off = b.binary(Op::Shl, Flags::NONE, i, sh2);
        let elem_ptr = b.ptr_add(Flags::NONE, ptr, off);
        let x = b.load(Ty::I32, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(2));
        let pos = b.icmp(IntCond::Sgt, x, zero32);
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.br(Flags::NONE, pos, (take, &[]), (skip, &[]));

        b.begin(take);
        let k3 = b.iconst(Ty::I32, 3);
        let mapped = b.binary(Op::Mul, Flags::NONE, x, k3);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, mapped);
        b.jump((header, &[i_next, acc_next]));

        b.begin(skip);
        b.jump((header, &[i_next, acc]));

        b.begin(exit);
        b.ret(&[acc]);
        b.finish_checked().unwrap()
    };

    // Before `fuse_streams`: 6 blocks, 1 `Op::Switch`, and `auto_vectorize_loops` cannot vectorize!
    assert_eq!(iter_fn.view().blocks(), 6);
    assert_eq!(count_op(iter_fn.view(), Op::Switch), 1);
    let before_vec = auto_vectorize_loops(iter_fn.view(), TestHeap).unwrap();
    assert_eq!(before_vec.stats.loops_vectorized, 0);

    // After `fuse_streams`: collapses Option `Switch` + filter diamond into a clean 4-block
    // (`entry -> header -> body -> header`, `exit`) branchless `HeaderBody` loop!
    let fused = fuse_streams(iter_fn.view(), TestHeap).unwrap();
    let fv = fused.func.view();
    verify(fv).unwrap();
    assert!(fused.stats.tag_checks_folded >= 1, "must fold Option-tag Switch");
    assert!(fused.stats.filter_diamonds_folded >= 1, "must fold pure filter diamond");
    assert_eq!(count_op(fv, Op::Switch), 0, "no Option Switch may remain!\n{}", print(fv));
    assert_eq!(fv.blocks(), 4, "must collapse to canonical 4-block entry/header/body/exit!\n{}", print(fv));

    // And now `auto_vectorize_loops` IMMEDIATELY vectorizes the fused `.filter().map().fold()` loop!
    let after_vec = auto_vectorize_loops(fv, TestHeap).unwrap();
    assert_eq!(
        after_vec.stats.loops_vectorized,
        1,
        "stream-fused .filter().map().fold() loop must auto-vectorize to 128-bit SIMD!\n{}",
        print(fv)
    );
    let vv = after_vec.func.view();
    assert!(
        (0..vv.len()).any(|i| vv.op(i) == Op::Load && Ty(vv.tys[i]).is_vector()),
        "vectorized stream loop must emit SIMD vector loads"
    );
    assert!(
        (0..vv.len()).any(|i| vv.op(i) == Op::ReduceAdd),
        "vectorized stream loop must emit horizontal ReduceAdd"
    );

    // Build an in-LIR harness allocating a 32-element i32 array with mixed positive/zero/negative
    // values and calling `callee(arr, n)` to prove bit-exact `eval` equivalence across all lengths!
    let harness = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let h_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
        let k_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(h_sig);
        let k_ref = b.reference(RefKind::Func, 0);
        let arr = b.slot(4 * 32, 2, SlotKind::Named);
        let [entry, hdr, body, call_b] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let base = b.slot_addr(arr);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[zero]));

        b.begin(hdr);
        let k = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, k, n);
        b.br(Flags::NONE, keep, (body, &[]), (call_b, &[]));

        b.begin(body);
        let sh2 = b.iconst(Ty::I64, 2);
        let off = b.binary(Op::Shl, Flags::NONE, k, sh2);
        let p = b.ptr_add(Flags::NONE, base, off);
        // `val = (k as i32) - 5` (mix of negative, zero, and positive values!)
        let k32 = b.convert(Op::Trunc, Flags::NONE, Ty::I32, k);
        let k5 = b.iconst(Ty::I32, 5);
        let val = b.binary(Op::Sub, Flags::NONE, k32, k5);
        b.store(Flags::NONE, val, p, 0, MemAttrs::aligned(2));
        let one = b.iconst(Ty::I64, 1);
        let k2 = b.binary(Op::Add, Flags::NONE, k, one);
        b.jump((hdr, &[k2]));

        b.begin(call_b);
        let res = b.call(Flags::NONE, k_ref, k_sig, &[base, n]);
        b.ret(&[res]);
        b.finish_checked().unwrap()
    };

    struct OneCallee<'a>(View<'a>);
    impl Bodies for OneCallee<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (from == BodyId([0x77; 32]) && reference == RefId(0))
                .then_some((BodyId([0x88; 32]), self.0))
        }
    }

    for &n in &[0u128, 1, 2, 3, 5, 7, 8, 9, 15, 16, 17, 32] {
        let orig = eval::run_calls_in(
            harness.view(),
            BodyId([0x77; 32]),
            &[Val::Int(n)],
            FUEL,
            &OneCallee(iter_fn.view()),
            TestHeap,
        )
        .unwrap();
        let after_sf = eval::run_calls_in(
            harness.view(),
            BodyId([0x77; 32]),
            &[Val::Int(n)],
            FUEL,
            &OneCallee(fv),
            TestHeap,
        )
        .unwrap();
        let expected: i32 = (0..n as i32).map(|k| k - 5).filter(|&x| x > 0).map(|x| x * 3).sum();
        assert_eq!(orig, Outcome::Returned(alloc::vec![Val::Int(u128::from(expected.cast_unsigned()))]));
        assert_eq!(after_sf, orig, "stream_fusion eval mismatch at n={n}");
    }
}

#[test]
fn local_aos_to_soa_splits_heap_promoted_buffer_and_unlocks_simd() {
    // Function allocating a non-escaping 64B-struct AoS heap buffer (`20 * 64 = 1280` bytes),
    // populating 2 hot fields (`f0`, `f4`) + 6 cold fields in Loop 1, summing `f0 + f4` in Loop 2,
    // and calling `dealloc(p)`!
    let heap_aos = {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let alloc_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::PTR)],
        );
        let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let alloc_ref = b.reference(RefKind::Func, 0);
        let dealloc_ref = b.reference(RefKind::Func, 1);
        let [entry, h1, b1, h2, b2, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let sz = b.iconst(Ty::I64, 64 * 20);
        let al = b.iconst(Ty::I64, 8);
        let base = b.call(Flags::NONE, alloc_ref, alloc_sig, &[sz, al]);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((h1, &[zero]));

        b.begin(h1);
        let k = b.param(Ty::I64);
        let c1 = b.icmp(IntCond::Ult, k, n);
        b.br(Flags::NONE, c1, (b1, &[]), (h2, &[zero, zero]));

        b.begin(b1);
        let sh6 = b.iconst(Ty::I64, 6);
        let off1 = b.binary(Op::Shl, Flags::NONE, k, sh6);
        let ep1 = b.ptr_add(Flags::NONE, base, off1);
        let c7 = b.iconst(Ty::I64, 7);
        let c3 = b.iconst(Ty::I64, 3);
        let c11 = b.iconst(Ty::I64, 11);
        let c5 = b.iconst(Ty::I64, 5);
        let cold = b.iconst(Ty::I64, 0xDEAD);
        let t0 = b.binary(Op::Mul, Flags::NONE, k, c7);
        let f0 = b.binary(Op::Add, Flags::NONE, t0, c3);
        let t4 = b.binary(Op::Mul, Flags::NONE, k, c11);
        let f4 = b.binary(Op::Add, Flags::NONE, t4, c5);
        b.store(Flags::NONE, f0, ep1, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 8, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 16, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 24, MemAttrs::aligned(3));
        b.store(Flags::NONE, f4, ep1, 32, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 40, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 48, MemAttrs::aligned(3));
        b.store(Flags::NONE, cold, ep1, 56, MemAttrs::aligned(3));
        let one = b.iconst(Ty::I64, 1);
        let k2 = b.binary(Op::Add, Flags::NONE, k, one);
        b.jump((h1, &[k2]));

        b.begin(h2);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let c2 = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, c2, (b2, &[]), (exit, &[]));

        b.begin(b2);
        let sh6_2 = b.iconst(Ty::I64, 6);
        let off2 = b.binary(Op::Shl, Flags::NONE, i, sh6_2);
        let ep2 = b.ptr_add(Flags::NONE, base, off2);
        let v0 = b.load(Ty::I64, Flags::NONE, ep2, 0, MemAttrs::aligned(3));
        let v4 = b.load(Ty::I64, Flags::NONE, ep2, 32, MemAttrs::aligned(3));
        let sum = b.binary(Op::Add, Flags::NONE, v0, v4);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, sum);
        let one2 = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one2);
        b.jump((h2, &[i2, acc2]));

        b.begin(exit);
        b.call(Flags::NONE, dealloc_ref, dealloc_sig, &[base]);
        b.ret(&[acc]);
        b.finish_checked().unwrap()
    };

    // Step 1: `promote_heap_to_stack` eliminates alloc + dealloc completely!
    let esc = promote_heap_to_stack(
        heap_aos.view(),
        |r| match r {
            0 => AllocRole::Alloc { size_arg: 0, align_arg: Some(1) },
            1 => AllocRole::Dealloc { ptr_arg: 0 },
            _ => AllocRole::EscapingCall,
        },
        TestHeap,
    )
    .unwrap();
    assert_eq!(esc.stats.promoted_to_stack, 1);
    assert_eq!(esc.stats.deallocs_elided, 1);
    assert_eq!(count_op(esc.func.view(), Op::Call), 0, "all heap alloc/dealloc calls must vanish");
    assert_eq!(count_op(esc.func.view(), Op::Store), 8, "before SoA: 8 stores (2 hot + 6 cold)");

    // Step 2: `rewrite_local_aos_to_soa` splits the promoted local AoS slot into 2 contiguous
    //         columns and ELIDES all 6 dead cold-field stores (`8 -> 2` stores)!
    let soa = rewrite_local_aos_to_soa(esc.func.view(), TestHeap).unwrap();
    assert_eq!(soa.stats.columns_created, 2);
    assert_eq!(soa.stats.bandwidth_saved_pct, 75);
    assert_eq!(count_op(soa.func.view(), Op::Store), 2, "6 cold-field stores must be eliminated!");

    // Step 3: `auto_vectorize_loops` immediately vectorizes the resulting unit-stride column loop!
    let vec_out = auto_vectorize_loops(soa.func.view(), TestHeap).unwrap();
    verify(vec_out.func.view()).unwrap();
    assert!(
        vec_out.stats.loops_vectorized >= 1,
        "local AoS->SoA must unlock 4x SIMD auto-vectorization!\n{}",
        print(soa.func.view())
    );
    let vv = vec_out.func.view();
    assert!(
        (0..vv.len()).any(|i| vv.op(i) == Op::Load && Ty(vv.tys[i]).is_vector()),
        "vectorized local SoA loop must emit SIMD vector loads"
    );

    // Step 4: Bit-exact `eval::run_in` equivalence across all lengths `0..=20`!
    for &n in &[0u128, 1, 2, 5, 8, 12, 16, 20] {
        let r_esc = eval::run_in(esc.func.view(), &[Val::Int(n)], FUEL, TestHeap).unwrap();
        let r_soa = eval::run_in(soa.func.view(), &[Val::Int(n)], FUEL, TestHeap).unwrap();
        let expected: u128 = (0..n).map(|k| (k * 7 + 3) + (k * 11 + 5)).sum();
        assert_eq!(r_esc, Outcome::Returned(alloc::vec![Val::Int(expected)]));
        assert_eq!(r_soa, r_esc, "local AoS->SoA mismatch at n={n}");
    }
}
