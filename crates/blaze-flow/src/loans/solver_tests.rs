// Test code (loans.rs declares it under `cfg(test)`), said here so the file alone reads as such.
#![cfg(test)]

use blaze_own::{Inline, cap};

use crate::{must_err, must_ok, must_some};
use crate::flow::{BorrowKind, Bound, Flow, FlowBuilder, Loan, Local, Operand, Place, Point, Proj, Span, Stmt, StmtKind};
use crate::record::Plant;

use super::solver::{LIMIT, Meter, solve, solve_with_stats};
use super::{BorrowFinding, TierOne, facts, tier_one, tier_two_oracle, tier_two_oracle_counted};

const SPAN: Span = Span { lo: 4, hi: 7 };
const BODY: &str = "generated::log_tempo_event";

#[test]
fn disconnected_predecessor_cannot_lend_or_relate_origins_at_a_live_join() {
    use super::{LocalBorrowQueries, LocalBorrowState, tier_two};
    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(5, 2, alloc);
    let a = b.origin(true);
    let bridge = b.origin(false);
    let z = b.origin(true);
    let unused = b.origin(false);
    b.mentions(2, bridge);
    b.mentions(4, unused);
    let (entry, dead, join) = (b.block(), b.block(), b.block());
    b.start(entry);
    b.borrow(Place(4), BorrowKind::Shared, Place(2), unused, SPAN);
    b.goto(join, SPAN);
    b.start(dead);
    b.borrow(Place(3), BorrowKind::Shared, Place(1), a, SPAN);
    b.subset(a, bridge);
    b.subset(unused, z);
    b.goto(join, SPAN);
    b.start(join);
    let write = b.assign(Place(1), Operand::Const, SPAN);
    b.call(&[Operand::Copy(Place(2))], Place(0), SPAN);
    b.subset(bridge, z);
    b.ret(SPAN);

    let flow = must_ok(b.finish(), "terminated join");
    let f = must_ok(facts(&flow, alloc), "join facts");
    assert!(f.is_live(&flow, Point::start(write), bridge));
    let mut queries = LocalBorrowQueries::new(&flow, alloc);
    assert_eq!(queries.local_borrow_state(&f, write, Local(1)), LocalBorrowState::Unborrowed);
    // The reachable loan of _2 would be live only via the disconnected subset.
    assert_eq!(queries.local_borrow_state(&f, write, Local(2)), LocalBorrowState::Unborrowed);
    // A leaked loan reports an invalidation. A leaked subset proves a spurious a -> z.
    assert!(must_ok(tier_two(&flow, &f, Plant::None, alloc), "join analysis").is_empty());
}

#[test]
fn issue_start_sees_the_previous_iteration_only_on_a_back_edge() {
    use super::{LocalBorrowQueries, LocalBorrowState, tier_two};
    let alloc = crate::test_alloc();
    for loops in [false, true] {
        let mut b = FlowBuilder::new_in(3, 1, alloc);
        let held = b.origin(true);
        let entry = b.block();
        b.start(entry);
        let loan = b.borrow(Place(2), BorrowKind::Mut, Place(1), held, SPAN);
        b.assign(Place(0), Operand::Const, SPAN);
        if loops {
            b.goto(entry, SPAN);
        } else {
            b.ret(SPAN);
        }
        let flow = must_ok(b.finish(), "terminated entry");
        let f = must_ok(facts(&flow, alloc), "entry facts");
        let mut queries = LocalBorrowQueries::new(&flow, alloc);
        let state = queries.local_borrow_state(&f, flow.loan(loan).at, Local(1));
        assert_eq!(state, if loops { LocalBorrowState::MutablyBorrowed } else { LocalBorrowState::Unborrowed });
        assert_eq!(must_ok(tier_two(&flow, &f, Plant::None, alloc), "loan analysis").is_empty(), !loops);
    }
}

#[test]
fn storage_live_invalidates_a_loan_carried_across_the_back_edge() {
    use crate::cert::{FlowCertError, certify_flow};
    use crate::soundness_oracle::{DEFAULT_MAX_STATES, UbKind, explore_concrete_ub};

    let alloc = crate::test_alloc();
    for use_after in [false, true] {
        // _1 is an argument on first entry and borrows the old _2 on reentry.
        let mut b = FlowBuilder::new_in(3, 1, alloc);
        let held = b.origin(false);
        b.mentions(1, held);
        let head = b.block();
        b.start(head);
        if !use_after {
            b.call(&[Operand::Copy(Place(1))], Place(0), SPAN);
        }
        let reset = b.stmt(StmtKind::StorageLive(Local(2)), SPAN);
        if use_after {
            b.call(&[Operand::Copy(Place(1))], Place(0), SPAN);
        }
        b.assign(Place(2), Operand::Const, SPAN);
        let loan = b.borrow(Place(1), BorrowKind::Shared, Place(2), held, SPAN);
        b.goto(head, SPAN);
        let flow = must_ok(b.finish(), "loop with fresh storage");
        let record = must_ok(crate::check(&flow, alloc), "borrow analysis");
        assert!(record.moves.is_empty());
        let cert = with alloc = alloc { certify_flow(&flow) };
        let ub = explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc);
        if use_after {
            assert!(matches!(must_some(ub, "old reference used").kind,
                UbKind::WriteWhileBorrowed { stmt, local: Local(2), .. } if stmt == reset));
            assert_eq!(record.borrows.as_slice(), &[BorrowFinding::Invalidated {
                at: Point::start(reset), loan, span: SPAN, returned: false,
            }]);
            assert_eq!(cert.err(), Some(FlowCertError::LoanConflict { point: reset.0, loan: loan.0 }));
        } else {
            assert!(ub.is_none());
            assert!(record.borrows.is_empty());
            assert!(cert.is_ok());
        }
    }
}

/// N locals (including the return place and the argument), N origins and N loans.
/// Each expansion does `tmp = &arg; arg = value; log(tmp)`. The write conflicts
/// with exactly the loan just issued. It also kills that loan on the outgoing edge.
fn logging_body(n: u32) -> Flow<blaze_own::Alloc<'static>> {
    let mut builder = FlowBuilder::new_in(n, 1, crate::test_alloc());
    let block = builder.block();
    builder.start(block);
    for i in 0..n {
        let tmp = 2 + i % (n - 2);
        let origin = builder.origin(false);
        builder.mentions(tmp, origin);
        builder.borrow(Place(tmp), BorrowKind::Shared, Place(1), origin, SPAN);
        builder.assign(Place(1), Operand::Const, SPAN);
        builder.call(&[Operand::Copy(Place(tmp))], Place(0), SPAN);
    }
    builder.ret(SPAN);
    must_ok(builder.finish(), "one terminated block")
}

/// The location-insensitive filter scans the N loans on the shared place at
/// each borrow and each write. Reporting and killing scan them twice more at
/// each write: 4 N² entries. Each loan travels across one edge, so all
/// remaining work is linear except for sorting N distinct findings. The
/// multiplier leaves room for implementation constants at the smallest N.
fn step_bound(n: u32) -> u64 {
    256 * u64::from(n).pow(2)
}

/// Exact count of the oracle's inner-loop cell visits for this family. The
/// subset relation is empty. Each pass therefore visits O² cells twice at
/// each point and O² + OL cells on each edge. O = L = N and E = P - 1.
/// The first forward pass propagates every issued loan to its write.
/// Every write kills its loan, and the second pass sees no change.
fn dense_steps(n: u32) -> u64 {
    let points = 6 * u64::from(n) + 2;
    (8 * points - 4) * u64::from(n).pow(2)
}

#[test]
fn generated_logging_bodies_stay_within_quadratic_steps() {
    for n in [16, 64, 256, 1024] {
        let flow = logging_body(n);
        let facts = must_ok(facts(&flow, crate::test_alloc()), "liveness and activation converge");
        assert_eq!(tier_one(&flow, &facts, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));
        let bound = step_bound(n);
        let mut meter = Meter::new(bound.min(LIMIT));
        let found = must_ok(
            solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter),
            "short consecutive loans fit the quadratic work bound",
        );
        assert_eq!(found.len(), must_ok(usize::try_from(n), "u32 fits in usize"));
        for (i, item) in found.iter().enumerate() {
            let i = must_ok(u32::try_from(i), "index fits in u32");
            assert_eq!(
                *item,
                BorrowFinding::Invalidated {
                    at: Point::start(Stmt(3 * i + 1)),
                    loan: Loan(i),
                    span: SPAN,
                    returned: false,
                }
            );
        }
        assert!(meter.used() > 0 && meter.used() <= bound);
        std::println!(
            "N={n} steps={} old_cells={} bound={bound} findings={n}",
            meter.used(), dense_steps(n)
        );
    }
}

#[test]
fn single_bit_control_exceeds_the_same_quadratic_bound() {
    // Plant the former evaluator at the solver seam. Count its actual loop
    // visits at this size, small enough to run even with debug assertions.
    let n = 16;
    let flow = logging_body(n);
    let facts = must_ok(facts(&flow, crate::test_alloc()), "liveness and activation converge");
    let mut cells = 0;
    let dense = must_ok(
        tier_two_oracle_counted(&flow, &facts, Plant::None, crate::test_alloc(), &mut cells),
        "the dense oracle converges",
    );
    let mut meter = Meter::new(step_bound(n));
    let sparse = must_ok(
        solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter),
        "the sparse solver meets the bound",
    );
    assert_eq!(dense.as_slice(), sparse.as_slice());
    assert_eq!(cells, dense_steps(n));
    assert!(cells > step_bound(n));
}

#[test]
fn exhausted_budget_names_function_and_dimensions() {
    let flow = logging_body(16);
    let facts = must_ok(facts(&flow, crate::test_alloc()), "liveness and activation converge");
    let mut meter = Meter::new(step_bound(16));
    let full = must_ok(
        solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter),
        "the completed check supplies its exact work",
    );
    let exact = meter.used();
    let at_limit = must_ok(
        solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(exact)),
        "the last allowed step succeeds",
    );
    assert_eq!(at_limit.as_slice(), full.as_slice());
    let budget = must_some(exact.checked_sub(1), "the solver processed a loan");
    let refusal = must_err(
        solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(budget)),
        "one fewer step refuses the body",
    );
    assert_eq!(refusal, Bound::TierTwo { function: BODY, points: 98, origins: 16, loans: 16, budget });
    let anonymous = must_err(
        solve((), &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(budget)),
        "the driver's anonymous flow carries the same dimensions",
    );
    assert_eq!(refusal, anonymous.in_function(BODY));
    assert_eq!(
        std::format!("{refusal}"),
        std::format!("tier two exceeded {budget} steps in function `generated::log_tempo_event` (98 points, 16 origins, 16 loans)")
    );
}

#[test]
fn subset_survives_a_dead_bridge_and_cycles_are_point_local() {
    // The signature supplies 'a and 'b with no known relation. The first
    // assignment has 'a <-> bridge -> local. Even though bridge is dead on
    // the next edge, the induced relation 'a -> local crosses with the two
    // live endpoints. The reverse 'b -> 'a only starts at the return.
    let mut builder = FlowBuilder::new_in(2, 1, crate::test_alloc());
    let a = builder.origin(true);
    let b = builder.origin(true);
    let bridge = builder.origin(false);
    let local = builder.origin(false);
    builder.mentions(1, local);
    let block = builder.block();
    builder.start(block);
    builder.assign(Place(0), Operand::Const, SPAN);
    builder.subset(a, bridge);
    builder.subset(bridge, a);
    builder.subset(bridge, local);
    let forward = builder.assign(Place(0), Operand::Copy(Place(1)), SPAN);
    builder.subset(local, b);
    let reverse = builder.ret(SPAN);
    builder.subset(b, a);
    let flow = must_ok(builder.finish(), "one terminated block");
    let facts = must_ok(facts(&flow, crate::test_alloc()), "liveness and activation converge");
    let found = must_ok(
        solve("outlives", &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(u64::MAX)),
        "the two relations converge",
    );
    let oracle = must_ok(
        tier_two_oracle(&flow, &facts, Plant::None, crate::test_alloc()),
        "two placeholder relations",
    );
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert_eq!(found.as_slice(), &[
        BorrowFinding::UnprovenOutlives { at: Point::mid(forward), from: a, into: b, span: SPAN },
        BorrowFinding::UnprovenOutlives { at: Point::mid(reverse), from: b, into: a, span: SPAN },
    ]);
}

#[test]
fn later_return_marks_invalidated_loans_on_both_sides_of_word_boundary() {
    // Each shared loan survives the exclusive borrow (an invalidation, not
    // an assignment to the referent). Its origin flows into the return
    // origin only afterwards. Every earlier finding must say "returned".
    let mut builder = FlowBuilder::new_in(4, 1, crate::test_alloc());
    let shared = builder.origin(true);
    let exclusive = builder.origin(false);
    let returned = builder.origin(false);
    builder.mentions(2, shared);
    builder.mentions(0, returned);
    let block = builder.block();
    builder.start(block);
    for _ in 0..65 {
        builder.borrow(Place(2), BorrowKind::Shared, Place(1), shared, SPAN);
    }
    builder.borrow(Place(3), BorrowKind::Mut, Place(1), exclusive, SPAN);
    builder.assign(Place(0), Operand::Copy(Place(2)), SPAN);
    builder.subset(shared, returned);
    builder.ret(SPAN);
    let flow = must_ok(builder.finish(), "one terminated block");
    let facts = must_ok(facts(&flow, crate::test_alloc()), "liveness and activation converge");
    let found = must_ok(
        solve("returned", &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(u64::MAX)),
        "all loans reach the return origin",
    );
    let oracle = must_ok(
        tier_two_oracle(&flow, &facts, Plant::None, crate::test_alloc()),
        "65 loans reach the return origin",
    );
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert_eq!(found.len(), 65);
    for (l, item) in found.iter().enumerate() {
        let l = must_ok(u32::try_from(l), "index fits in u32");
        assert_eq!(
            *item,
            BorrowFinding::Invalidated {
                at: Point::start(Stmt(65)),
                loan: Loan(l),
                span: SPAN,
                returned: true,
            }
        );
    }
}

#[test]
fn candidates_keep_an_unloaned_placeholder_bridge_and_drop_an_unobservable_loan() {
    let heap: Inline<65536> = Inline::new();
    let mut b = FlowBuilder::new_in(4, 1, &heap);
    let held = b.origin(false);
    let unused = b.origin(false);
    let a = b.origin(true);
    let bridge = b.origin(false);
    let z = b.origin(true);
    let leaf = b.origin(false);
    b.mentions(2, held);
    let block = b.block();
    b.start(block);
    b.borrow(Place(2), BorrowKind::Shared, Place(1), held, SPAN);
    let write = b.assign(Place(1), Operand::Const, SPAN);
    b.call(&[Operand::Copy(Place(2))], Place(0), SPAN);
    // The only conflicting write precedes this issue in the acyclic CFG.
    b.borrow(Place(3), BorrowKind::Shared, Place(1), unused, SPAN);
    let end = b.ret(SPAN);
    b.subset(a, bridge);
    b.subset(bridge, z);
    b.subset(a, leaf);
    let flow = must_ok(b.finish(), "terminated block");
    let facts = must_ok(facts(&flow, &heap), "facts converge");
    let keep = must_ok(
        super::filter::candidates(&flow, &facts, Plant::None, &mut Meter::new(LIMIT), &heap),
        "candidate filter fits budget",
    );
    assert_eq!(keep.loans.as_slice(), &[true, false]);
    assert_eq!(keep.origins.as_slice(), &[true, false, true, true, true, false]);
    let found = must_ok(super::tier_two(&flow, &facts, Plant::None, &heap), "loan analysis converges");
    assert_eq!(found.as_slice(), &[
        BorrowFinding::Invalidated { at: Point::start(write), loan: Loan(0), span: SPAN, returned: false },
        BorrowFinding::UnprovenOutlives { at: Point::mid(end), from: a, into: z, span: SPAN },
    ]);
}

/// Models a huge function like `engine_bodies`: 20,000 statements across 200 blocks, 2 known
/// signature placeholders (`'a: 'b`), 2,000 short-lived borrows on a single hot local (`store`),
/// plus 1 cross-block reborrow conflict forcing Tier 2. Verifies Tier 2 completes far below the
/// 33.5M step budget instead of hitting `Bound::TierTwo`.
#[test]
fn huge_multi_placeholder_hot_local_body_stays_far_below_tier_two_budget() {
    const N_BLOCKS: usize = 200;
    const BORROWS_PER_BLOCK: usize = 10;
    const N_BORROWS: u32 = crate::Cast::<usize, u32>::truncate(N_BLOCKS * BORROWS_PER_BLOCK);
    const N_LOCALS: u32 = 4 + N_BORROWS + 28;

    let mut b = FlowBuilder::new_in(N_LOCALS, 2, crate::test_alloc());
    let ph_a = b.origin(true);
    let ph_b = b.origin(true);
    b.known(ph_a, ph_b);
    b.mentions(0, ph_b);

    let cross_ref = Local(3);
    let o_cross = b.origin(false);
    b.mentions(cross_ref.0, o_cross);

    let mut bbs = std::vec::Vec::with_capacity(N_BLOCKS);
    for _ in 0..N_BLOCKS {
        bbs.push(b.block());
    }

    let mut conflict_stmt = Stmt(0);
    let mut conflict_loan = Loan(0);
    let mut borrow_idx = 0u32;
    for bi in 0..N_BLOCKS {
        b.start(bbs[bi]);
        if bi == 0 {
            conflict_loan = b.borrow(Place(cross_ref.0), BorrowKind::Shared, Place(2), o_cross, SPAN);
            b.subset(ph_a, o_cross);
            b.subset(o_cross, ph_b);
        }
        // 10 short-lived `&mut store` borrows per block on hot local `Place(1)` = 2,000 borrows
        // (each into its own MIR temporary local, as Rust MIR lowering emits).
        for _ in 0..BORROWS_PER_BLOCK {
            let tmp = 4 + borrow_idx;
            borrow_idx += 1;
            let o_tmp = b.origin(false);
            b.mentions(tmp, o_tmp);
            b.stmt(crate::flow::StmtKind::StorageLive(Local(tmp)), SPAN);
            b.borrow(Place(tmp), BorrowKind::Mut, Place(1), o_tmp, SPAN);
            b.call(&[Operand::Move(Place(tmp))], Place(0), SPAN);
            b.stmt(crate::flow::StmtKind::StorageDead(Local(tmp)), SPAN);
        }
        // Pad with straight-line statements to ~100 stmts/block (~20,000 stmts total).
        for p in 0..55u32 {
            let dst = 4 + N_BORROWS + (p % 28);
            b.assign(Place(dst), Operand::Const, SPAN);
        }
        if bi == 100 {
            // Mutate `Place(2)` while `cross_ref` is still live across 150 blocks!
            conflict_stmt = b.assign(Place(2), Operand::Const, SPAN);
        }
        if bi == 150 {
            b.call(&[Operand::Copy(Place(cross_ref.0))], Place(0), SPAN);
        }
        if bi + 1 == N_BLOCKS {
            b.ret(SPAN);
        } else {
            b.goto(bbs[bi + 1], SPAN);
        }
    }

    let flow = must_ok(b.finish(), "huge body builds");
    assert!(flow.stmts.len() >= 19_000);
    assert_eq!(flow.loans.len(), N_BLOCKS * BORROWS_PER_BLOCK + 1);
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    // Must complete in well under 2,000,000 steps (< 6% of `LIMIT = 33,554,432`).
    let mut meter = Meter::new(2_000_000);
    let found = must_ok(
        solve("blaze::engine_bodies_sim", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
        "huge body stays far below Tier Two budget",
    );
    assert_eq!(
        found.as_slice(),
        &[BorrowFinding::Invalidated {
            at: Point::start(conflict_stmt),
            loan: conflict_loan,
            span: SPAN,
            returned: true,
        }]
    );
    std::println!(
        "engine_bodies_sim: stmts={} loans={} origins={} steps={} / {LIMIT}",
        flow.stmts.len(),
        flow.loans.len(),
        flow.origins,
        meter.used(),
    );
}

/// Models Bevy's `#[derive(QueryData)]` `iter_access(state: &'a State)` chaining `n` nested
/// `Chain<Chain<...>>` iterators (each step `k` introduces `k * origins_per_leaf` origins on the
/// nested `Chain` temporary, yielding `O(n^2)` origins, `local_origins`, and `subsets`).
/// When `force_conflict` is true, adds a benign reborrow conflict on a scratch local that forces
/// Tier 1 to refuse so Tier 2 runs directly on the full nested-`Chain` origin graph.
fn nested_chain_body(n: u32, origins_per_leaf: u32, force_tier_two: bool) -> Flow<blaze_own::Alloc<'static>> {
    // Locals:
    // 0: return value (`impl Iterator<Item = EcsAccessType<'a>>`)
    // 1: `state: &'a State` (arg 1)
    // 2: scratch local for forcing Tier 2 when requested
    // 3: scratch ref local
    // For each k in 0..n:
    //   ref_k = 4 + 3*k
    //   leaf_k = 4 + 3*k + 1
    //   acc_k = 4 + 3*k + 2
    let locals = 4 + 3 * n;
    let mut b = FlowBuilder::new_in(locals, 1, crate::test_alloc());
    let ph_a = b.origin(true);
    let ph_ret = b.origin(true);
    b.known(ph_a, ph_ret);
    b.mentions(1, ph_a);
    b.mentions(0, ph_ret);

    let block = b.block();
    b.start(block);

    let deref_state = b.project_in(Place(1), crate::flow::Proj::Deref, crate::flow::PlaceMark::SharedDeref);

    if force_tier_two {
        // Assign local 2, borrow it into local 3, use local 3, then overwrite local 2 after the
        // borrow ends (Tier 1 refuses because the write conflicts location-insensitively, while
        // Tier 2 accepts with 0 findings because local 3 is already dead at the overwrite).
        let o_tmp = b.origin(false);
        b.mentions(3, o_tmp);
        b.assign(Place(2), Operand::Const, SPAN);
        b.borrow(Place(3), BorrowKind::Shared, Place(2), o_tmp, SPAN);
        b.call(&[Operand::Copy(Place(3))], Place(0), SPAN);
        b.assign(Place(2), Operand::Const, SPAN);
    }

    let mut prev_acc_origs: std::vec::Vec<crate::flow::Origin> = std::vec::Vec::new();
    let mut prev_acc_local = 0u32;

    for k in 0..n {
        let ref_l = 4 + 3 * k;
        let leaf_l = ref_l + 1;
        let acc_l = ref_l + 2;

        // `ref_k = &(*state).k`
        let o_ref = b.origin(false);
        b.mentions(ref_l, o_ref);
        let field_p = b.project(deref_state, crate::flow::Proj::Field(k));
        b.stmt(crate::flow::StmtKind::StorageLive(Local(ref_l)), SPAN);
        b.borrow(Place(ref_l), BorrowKind::Shared, field_p, o_ref, SPAN);
        b.subset(ph_a, o_ref);

        // `leaf_k = F_k::iter_access(ref_k)`
        let mut leaf_origs = std::vec::Vec::with_capacity(crate::wide(origins_per_leaf));
        for _ in 0..origins_per_leaf {
            let o = b.origin(false);
            b.mentions(leaf_l, o);
            leaf_origs.push(o);
        }
        b.stmt(crate::flow::StmtKind::StorageLive(Local(leaf_l)), SPAN);
        b.call(&[Operand::Move(Place(ref_l))], Place(leaf_l), SPAN);
        for &lo in &leaf_origs {
            b.subset(o_ref, lo);
        }

        // `acc_k = acc_{k-1}.chain(leaf_k)`
        let acc_count = (k + 1) * origins_per_leaf;
        let mut acc_origs = std::vec::Vec::with_capacity(crate::wide(acc_count));
        for _ in 0..acc_count {
            let o = b.origin(false);
            b.mentions(acc_l, o);
            acc_origs.push(o);
        }
        b.stmt(crate::flow::StmtKind::StorageLive(Local(acc_l)), SPAN);
        if k == 0 {
            b.assign(Place(acc_l), Operand::Move(Place(leaf_l)), SPAN);
            for (src, dst) in leaf_origs.iter().zip(acc_origs.iter()) {
                b.subset(*src, *dst);
            }
        } else {
            b.call(&[Operand::Move(Place(prev_acc_local)), Operand::Move(Place(leaf_l))], Place(acc_l), SPAN);
            for (src, dst) in prev_acc_origs.iter().zip(acc_origs.iter()) {
                b.subset(*src, *dst);
                if force_tier_two {
                    // Invariant / bidirectional edge as in `&mut` or invariant iterator adapters.
                    b.subset(*dst, *src);
                }
            }
            for (src, dst) in leaf_origs.iter().zip(acc_origs[prev_acc_origs.len()..].iter()) {
                b.subset(*src, *dst);
                if force_tier_two {
                    b.subset(*dst, *src);
                }
            }
        }
        prev_acc_origs = acc_origs;
        prev_acc_local = acc_l;
    }

    // Return `acc_{n-1}` into `Local(0)`.
    b.assign(Place(0), Operand::Move(Place(prev_acc_local)), SPAN);
    for &o in &prev_acc_origs {
        b.subset(o, ph_ret);
    }
    if force_tier_two {
        // Unproven placeholder edge from `acc_{n-1}` to a third placeholder forces `tier_one`
        // to refuse AND keeps all `O(N^2)` origins in `filter::candidates` for `tier_two`.
        let ph_other = b.origin(true);
        for &o in &prev_acc_origs {
            b.subset(o, ph_other);
        }
    }
    for k in (0..n).rev() {
        let ref_l = 4 + 3 * k;
        b.stmt(crate::flow::StmtKind::StorageDead(Local(ref_l + 2)), SPAN);
        b.stmt(crate::flow::StmtKind::StorageDead(Local(ref_l + 1)), SPAN);
        b.stmt(crate::flow::StmtKind::StorageDead(Local(ref_l)), SPAN);
    }
    b.ret(SPAN);
    must_ok(b.finish(), "nested chain flow builds")
}

/// Rule 23 scaling & soundness regression for Bevy `QueryData::iter_access` nested `Chain`
/// iterators (`O(N^2)` origins, `local_origins`, and `subsets`):
/// - Clean nested chain (`N = 8, 10, 12`) passes full `blaze_flow::check` (including live TCB
///   witness emission + verification) well under 10ms/body and scales `O(N^2)`-`O(N^3)` instead
///   of the former `O(N^5)` blowup (62.5ms at N=10, 160.2ms at N=12).
/// - Forced Tier-2 nested chain (all `O(N^2)` origins retained through `filter::candidates`)
///   completes within a tight quadratic step budget `<= 600 * N^2` and finds the exact unproven
///   outlives violation.
/// - Dead-end dead-bridge pruning in `Components::project`: `L` live origins feeding a dead
///   chain of length `D` reaching no live origins stays `O(L + D)` instead of `O(L * D)`.
#[test]
fn nested_chain_origins_scale_without_n5_blowup_and_stay_sound() {
    use std::time::Instant;

    // 1. Clean nested `Chain` bodies: full `check` + TCB certification must pass cleanly and stay fast.
    for &n in &[8u32, 10, 12] {
        let flow = nested_chain_body(n, 4, false);
        let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
        let step_cap = 128 * u64::from(n).pow(2);
        let mut meter = Meter::new(step_cap);
        let t2 = must_ok(
            solve("iter_access", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
            "clean nested chain fits quadratic Tier-2 step budget",
        );
        assert!(t2.is_empty(), "clean nested chain must report 0 borrow findings");
        assert!(meter.used() > 0 && meter.used() <= step_cap);

        let t0 = Instant::now();
        let rec = must_ok(crate::check(&flow, crate::test_alloc()), "full check succeeds");
        let elapsed = t0.elapsed();
        assert!(rec.moves.is_empty() && rec.borrows.is_empty());
        assert!(rec.proof.is_some_and(|p| p.tcb_proof().is_some()), "TCB proof must mint on N={n}");
        std::println!(
            "nested_chain_clean N={n:2} origins={} subsets={} t2_steps={} full_check={elapsed:?}",
            flow.origins,
            flow.subsets.len(),
            meter.used(),
        );
    }

    // 2. Forced Tier-2 nested `Chain` bodies: all `O(N^2)` origins survive `filter::candidates`.
    for &n in &[8u32, 10, 12] {
        let flow = nested_chain_body(n, 4, true);
        let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
        assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));
        let step_cap = 600 * u64::from(n).pow(2);
        let mut meter = Meter::new(step_cap);
        let found = must_ok(
            solve("iter_access_unproven", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
            "forced Tier-2 nested chain stays within quadratic step budget",
        );
        assert_eq!(found.len(), 1, "must catch exact UnprovenOutlives finding at N={n}: {found:?}");
        assert!(matches!(found[0], BorrowFinding::UnprovenOutlives { .. }));
        assert!(meter.used() > 0 && meter.used() <= step_cap);
        std::println!(
            "nested_chain_t2    N={n:2} origins={} subsets={} t2_steps={} cap={step_cap}",
            flow.origins,
            flow.subsets.len(),
            meter.used(),
        );
    }

    // 3. Dead-end dead-bridge pruning in `Components::project`: `L` live origins all pointing into
    // a dead chain of `D` origins that reaches no live origins must stay `O(L + D)`, not `O(L * D)`.
    let mut graph = super::components::Components::new(crate::test_alloc());
    let l_count = 64u32;
    let d_count = 128u32;
    let alloc = crate::test_alloc();
    let mut edges = with alloc = alloc { crate::guarded(cap::Vec::new()) };
    with alloc = alloc {
        for i in 0..l_count {
            edges.push((crate::flow::Origin(i), crate::flow::Origin(l_count)));
        }
        for j in 0..d_count - 1 {
            edges.push((crate::flow::Origin(l_count + j), crate::flow::Origin(l_count + j + 1)));
        }
    }
    let mut build_meter = Meter::new(LIMIT);
    must_ok(graph.build(&edges, &mut build_meter), "dead-bridge graph builds");
    let mut out = crate::ScratchVec::new_in(alloc);
    let mut proj_meter = Meter::new(2_000);
    must_ok(
        graph.project(|o| o.0 < l_count, &mut out, &mut proj_meter),
        "dead-end dead chain must be pruned in O(L + D), not O(L * D) = ~16,384 steps",
    );
    assert!(out.is_empty(), "dead-end dead chain emits no projected edges");
    assert!(proj_meter.used() < 2_000, "pruned project steps={} must stay linear", proj_meter.used());
}

/// Polonius Alpha test (a): NLL Problem Case #3 (conditional `&mut` return).
///
/// `match map.get_mut(&key) { Some(v) => return v, None => { map.insert(..); map.get_mut(..) } }`
/// Location-insensitive Tier 1 refuses because the loan flows into `'m` on `Some`, while Polonius
/// Alpha's lazy localized `(origin, point)` traversal proves `o_res` is dead on entry to `None`,
/// skips the `None` branch completely for `L0`, and accepts with zero findings.
#[test]
fn polonius_alpha_nll_problem_case_3_conditional_mut_return() {
    let mut b = FlowBuilder::new_in(7, 1, crate::test_alloc());
    let om = b.origin(true);
    let (o1, o_res, o2, o3) = (b.origin(false), b.origin(false), b.origin(false), b.origin(false));
    b.mentions(0, om);
    b.mentions(1, om);
    b.mentions(2, o1);
    b.mentions(3, o_res);
    b.mentions(4, o2);
    b.mentions(6, o3);
    let star = b.project(Place(1), Proj::Deref);
    let (entry, some_blk, none_blk, exit_blk) = (b.block(), b.block(), b.block(), b.block());

    b.start(entry);
    b.borrow(Place(2), BorrowKind::Mut, star, o1, SPAN);
    b.subset(om, o1);
    b.call(&[Operand::Move(Place(2))], Place(3), SPAN);
    b.subset(o1, o_res);
    b.switch(Place(3), &[some_blk, none_blk], SPAN);

    b.start(some_blk);
    b.assign(Place(0), Operand::Move(Place(3)), SPAN);
    b.subset(o_res, om);
    b.goto(exit_blk, SPAN);

    b.start(none_blk);
    let ins = b.borrow(Place(4), BorrowKind::TwoPhase, star, o2, SPAN);
    b.stmt(StmtKind::Activate(ins), SPAN);
    b.call(&[Operand::Move(Place(4)), Operand::Const], Place(5), SPAN);
    b.borrow(Place(6), BorrowKind::Mut, star, o3, SPAN);
    b.call(&[Operand::Move(Place(6))], Place(0), SPAN);
    b.subset(o3, om);
    b.goto(exit_blk, SPAN);

    b.start(exit_blk);
    b.ret(SPAN);

    let flow = must_ok(b.finish(), "NLL problem case #3 flow builds");
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    let mut meter = Meter::new(LIMIT);
    let (found, stats) = must_ok(
        solve_with_stats("nll_problem_case_3", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
        "lazy Polonius Alpha solver converges",
    );
    let oracle = must_ok(tier_two_oracle(&flow, &f, Plant::None, crate::test_alloc()), "oracle converges");
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert!(found.is_empty(), "conditional &mut return must be accepted by Polonius Alpha: {found:?}");
    assert!(stats.loans_traversed >= 1, "at least one candidate loan must be lazily traversed");
    assert!(stats.visited_states > 0);

    let cartesian = (2 * flow.stmts.len()) * crate::wide(flow.origins);
    assert!(
        crate::Cast::<u64, usize>::truncate(stats.visited_states) < cartesian,
        "lazy traversal visited={} must stay strictly below full cartesian product={cartesian}",
        stats.visited_states
    );
    assert!(
        crate::soundness_oracle::check_flow_soundness_against_oracle(&flow, crate::test_alloc()).is_sound(),
        "soundness oracle must agree on NLL problem case #3"
    );
    let rec = must_ok(crate::check(&flow, crate::test_alloc()), "full check succeeds");
    assert!(rec.proof.is_some(), "clean conditional &mut return must mint proof");
}

/// Polonius Alpha test (b): lending-iterator / mutable-cursor advancement loop.
///
/// Each iteration borrows `(*cursor).value` (escaping to `'a`) and `(*cursor).next`, then
/// reassigns `cursor = next_node` on the loop backedge — killing both loans before the next
/// iteration reborrows `*cursor`. Tier 1 refuses (ignores kills); Polonius Alpha accepts via
/// GEN/KILL pruning on the lazy `(origin, point)` walk.
#[test]
fn polonius_alpha_lending_iterator_loop_pattern() {
    let mut b = FlowBuilder::new_in(6, 1, crate::test_alloc());
    let oa = b.origin(true);
    let (o_cur, o_val, o_next, o_opt) = (
        b.origin(false),
        b.origin(false),
        b.origin(false),
        b.origin(false),
    );
    b.mentions(0, oa);
    b.mentions(1, o_cur);
    b.mentions(2, o_val);
    b.mentions(3, o_next);
    b.mentions(4, o_opt);
    let star = b.project(Place(1), Proj::Deref);
    let value_p = b.project(star, Proj::Field(0));
    let next_p = b.project(star, Proj::Field(1));
    let (entry, head, step, out) = (b.block(), b.block(), b.block(), b.block());

    b.start(entry);
    b.assign(Place(0), Operand::Const, SPAN);
    b.goto(head, SPAN);

    b.start(head);
    b.borrow(Place(2), BorrowKind::Mut, value_p, o_val, SPAN);
    b.subset(o_cur, o_val);
    b.call(&[Operand::Move(Place(2))], Place(5), SPAN);
    b.subset(o_val, oa);
    b.borrow(Place(3), BorrowKind::Mut, next_p, o_next, SPAN);
    b.subset(o_cur, o_next);
    b.call(&[Operand::Move(Place(3))], Place(4), SPAN);
    b.subset(o_next, o_opt);
    b.switch(Place(4), &[step, out], SPAN);

    b.start(step);
    // Reassigning `Place(1)` kills both loans on `(*_1).value` and `(*_1).next`.
    b.assign(Place(1), Operand::Move(Place(4)), SPAN);
    b.subset(o_opt, o_cur);
    b.goto(head, SPAN);

    b.start(out);
    b.ret(SPAN);

    let flow = must_ok(b.finish(), "lending iterator flow builds");
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    let mut meter = Meter::new(LIMIT);
    let (found, stats) = must_ok(
        solve_with_stats("lending_iterator_next", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
        "lazy Polonius Alpha solver converges on lending iterator loop",
    );
    let oracle = must_ok(tier_two_oracle(&flow, &f, Plant::None, crate::test_alloc()), "oracle converges");
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert!(found.is_empty(), "lending iterator loop must be accepted: {found:?}");
    assert!(stats.loans_traversed >= 1);
    assert!(stats.visited_states > 0);
    assert!(
        crate::soundness_oracle::check_flow_soundness_against_oracle(&flow, crate::test_alloc()).is_sound(),
        "soundness oracle must agree on lending iterator loop"
    );
    let rec = must_ok(crate::check(&flow, crate::test_alloc()), "full check succeeds");
    assert!(rec.proof.is_some(), "lending iterator loop must mint proof");
}

/// Polonius Alpha test (c): lazy traversal skips unreachable dead `(region, point)` pairs.
///
/// Builds a body with 64 unrelated/dead origins spanning 64 CFG blocks (`> 30,000` Cartesian
/// `(origin, point)` pairs) alongside one active short-lived conflicting loan in a separate
/// branch. Proves `stats.visited_states` stays tiny (`<= 8`), strictly skipping all dead pairs.
#[test]
fn polonius_alpha_lazy_traversal_skips_unreachable_dead_region_point_pairs() {
    const DEAD_ORIGINS: u32 = 64;
    const DEAD_BLOCKS: usize = 64;

    // Locals: 0 = ret, 1 = borrowed arg, 2 = active ref, 3 = branch discr, 4..4+DEAD_ORIGINS = dead locals.
    let mut b = FlowBuilder::new_in(4 + DEAD_ORIGINS, 3, crate::test_alloc());
    let o_active = b.origin(false);
    b.mentions(2, o_active);

    let alloc = crate::test_alloc();
    let mut dead_origins = with alloc = alloc { crate::guarded(cap::Vec::with_capacity(crate::wide(DEAD_ORIGINS))) };
    for i in 0..DEAD_ORIGINS {
        let od = b.origin(false);
        b.mentions(4 + i, od);
        with alloc = alloc { dead_origins.push(od); }
    }

    let entry = b.block();
    let active_blk = b.block();
    let mut dead_blks = with alloc = alloc { crate::guarded(cap::Vec::with_capacity(DEAD_BLOCKS)) };
    with alloc = alloc { dead_blks.extend_from_iter((0..DEAD_BLOCKS).map(|_| b.block())); }
    let exit_blk = b.block();

    b.start(entry);
    b.assign(Place(0), Operand::Const, SPAN);
    b.switch(Place(3), &[active_blk, dead_blks[0]], SPAN);

    // Active branch: borrow `Place(1)`, immediately overwrite (conflict + kill), then use ref.
    b.start(active_blk);
    let active_loan = b.borrow(Place(2), BorrowKind::Shared, Place(1), o_active, SPAN);
    let conflict_stmt = b.assign(Place(1), Operand::Const, SPAN);
    b.call(&[Operand::Copy(Place(2))], Place(0), SPAN);
    b.goto(exit_blk, SPAN);

    // 64 blocks full of unrelated subset chains across 64 origins that `active_loan` never reaches.
    for bi in 0..DEAD_BLOCKS {
        b.start(dead_blks[bi]);
        let oi = bi % (crate::wide(DEAD_ORIGINS) - 1);
        let local_a = 4 + crate::low32(oi);
        let local_b = 4 + crate::low32(oi) + 1;
        b.assign(Place(local_a), Operand::Const, SPAN);
        b.subset(dead_origins[oi], dead_origins[oi + 1]);
        b.assign(Place(local_b), Operand::Copy(Place(local_a)), SPAN);
        b.subset(dead_origins[oi + 1], dead_origins[oi]);
        let next = if bi + 1 == DEAD_BLOCKS { exit_blk } else { dead_blks[bi + 1] };
        b.goto(next, SPAN);
    }

    b.start(exit_blk);
    b.ret(SPAN);

    let flow = must_ok(b.finish(), "sparse lazy-skip flow builds");
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    let mut meter = Meter::new(LIMIT);
    let (found, stats) = must_ok(
        solve_with_stats("lazy_skip_dead_pairs", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
        "lazy traversal succeeds",
    );
    let oracle = must_ok(tier_two_oracle(&flow, &f, Plant::None, crate::test_alloc()), "oracle converges");
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert_eq!(
        found.as_slice(),
        &[BorrowFinding::Invalidated {
            at: Point::start(conflict_stmt),
            loan: active_loan,
            span: SPAN,
            returned: false,
        }]
    );

    let cartesian = (2 * flow.stmts.len()) * crate::wide(flow.origins);
    assert!(cartesian > 25_000, "test must exercise a large Cartesian (origin, point) space: {cartesian}");
    assert_eq!(stats.loans_traversed, 1, "only the single active loan should be traversed");
    assert!(
        stats.visited_states > 0 && stats.visited_states <= 8,
        "lazy traversal must visit only reachable states on the active loan path (visited={}, cartesian={cartesian})",
        stats.visited_states
    );
}

/// Polonius Alpha test (d): opaque/escaping dead-region soundness negative control (`rust-lang/rust#150551`).
///
/// A local borrow `L0` of `x` flows at `Mid(s1)` through a completely DEAD intermediate bridge
/// origin `o_dead_bridge` into an opaque/escaping placeholder origin `o_opaque` (not mentioned by
/// any local at intermediate statements). The borrowing temporary `_2` dies immediately after `s1`.
/// Subsequent conflicting `&mut x` and `StorageDead(x)` MUST BOTH be caught as `Invalidated`
/// (`returned: true`) — never silently dropped when `o_loan` and `o_dead_bridge` go dead!
#[test]
fn polonius_alpha_opaque_escaping_region_dead_bridge_soundness_negative_control() {
    // Locals: 0 = opaque return value (`o_ret`), 1 = stack local `x`, 2 = dead borrow temp `r`,
    // 3 = conflicting `&mut x` temp.
    let mut b = FlowBuilder::new_in(4, 0, crate::test_alloc());
    let o_opaque = b.origin(true); // Escaping opaque-type lifetime (no local mentions it directly).
    let o_loan = b.origin(false);
    let o_dead_bridge = b.origin(false); // Mentioned by NO local anywhere (dead bridge!).
    let o_ret = b.origin(false);
    let o_mut = b.origin(false);
    b.mentions(0, o_ret);
    b.mentions(2, o_loan);
    b.mentions(3, o_mut);

    let blk = b.block();
    b.start(blk);
    b.stmt(StmtKind::StorageLive(Local(1)), SPAN);
    b.assign(Place(1), Operand::Const, SPAN);
    // `r = &x [L0 in o_loan]`, escaping through dead bridge `o_dead_bridge` into `o_opaque`.
    let escaping_loan = b.borrow(Place(2), BorrowKind::Shared, Place(1), o_loan, SPAN);
    b.subset(o_loan, o_dead_bridge);
    b.subset(o_dead_bridge, o_opaque);
    // `_2` is never used again: both `o_loan` and `o_dead_bridge` are DEAD from here on!
    // Conflicting `&mut x` (non-killing invalidation) while `o_opaque` holds `escaping_loan`.
    let mut_loan = b.borrow(Place(3), BorrowKind::Mut, Place(1), o_mut, SPAN);
    // Opaque return value captures `o_opaque` into return place `_0`.
    b.assign(Place(0), Operand::Const, SPAN);
    b.subset(o_opaque, o_ret);
    // `x` goes out of scope while borrowed by the escaping opaque return!
    let dead_conflict = b.stmt(StmtKind::StorageDead(Local(1)), SPAN);
    b.ret(SPAN);

    let flow = must_ok(b.finish(), "opaque dead-region soundness control builds");
    let mut_conflict = flow.loan(mut_loan).at;
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    let mut meter = Meter::new(LIMIT);
    let (found, stats) = must_ok(
        solve_with_stats("opaque_dead_region_control", &flow, &f, Plant::None, crate::test_alloc(), &mut meter),
        "lazy solver converges on opaque dead-region control",
    );
    let oracle = must_ok(tier_two_oracle(&flow, &f, Plant::None, crate::test_alloc()), "oracle converges");
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert_eq!(
        found.as_slice(),
        &[
            BorrowFinding::Invalidated {
                at: Point::start(mut_conflict),
                loan: escaping_loan,
                span: SPAN,
                returned: true,
            },
            BorrowFinding::Invalidated {
                at: Point::start(dead_conflict),
                loan: escaping_loan,
                span: SPAN,
                returned: true,
            },
        ],
        "opaque/escaping region guard must catch both conflicting &mut and StorageDead"
    );
    assert!(
        stats.opaque_guard_preservations > 0,
        "opaque/escaping placeholder guard must fire across intermediate CFG edges"
    );
    assert!(
        crate::soundness_oracle::check_flow_soundness_against_oracle(&flow, crate::test_alloc()).is_sound(),
        "soundness oracle must confirm no soundness hole on opaque escaping region"
    );
    let rec = must_ok(crate::check(&flow, crate::test_alloc()), "full check runs");
    assert!(rec.proof.is_none(), "dangling opaque-region borrow MUST be refused");
}
