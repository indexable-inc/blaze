// Test code (loans.rs declares it under `cfg(test)`), said here so the file alone reads as such.
#![cfg(test)]

use blaze_own::Inline;

use crate::flow::{BorrowKind, Bound, Flow, FlowBuilder, Loan, Local, Operand, Place, Point, Span, Stmt};
use crate::record::Plant;

use super::solver::{LIMIT, Meter, solve};
use super::{BorrowFinding, TierOne, facts, tier_one, tier_two_oracle, tier_two_oracle_counted};

const SPAN: Span = Span { lo: 4, hi: 7 };
const BODY: &str = "generated::log_tempo_event";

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
    builder.finish().expect("one terminated block")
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
        let facts = facts(&flow, crate::test_alloc()).expect("liveness and activation converge");
        assert_eq!(tier_one(&flow, &facts, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));
        let bound = step_bound(n);
        let mut meter = Meter::new(bound.min(LIMIT));
        let found = solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter)
            .expect("short consecutive loans fit the quadratic work bound");
        assert_eq!(found.len(), usize::try_from(n).expect("u32 fits in usize"));
        for (i, item) in found.iter().enumerate() {
            let i = u32::try_from(i).expect("index fits in u32");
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
    let facts = facts(&flow, crate::test_alloc()).expect("liveness and activation converge");
    let mut cells = 0;
    let dense = tier_two_oracle_counted(&flow, &facts, Plant::None, crate::test_alloc(), &mut cells)
        .expect("the dense oracle converges");
    let mut meter = Meter::new(step_bound(n));
    let sparse = solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter)
        .expect("the sparse solver meets the bound");
    assert_eq!(dense.as_slice(), sparse.as_slice());
    assert_eq!(cells, dense_steps(n));
    assert!(cells > step_bound(n));
}

#[test]
fn exhausted_budget_names_function_and_dimensions() {
    let flow = logging_body(16);
    let facts = facts(&flow, crate::test_alloc()).expect("liveness and activation converge");
    let mut meter = Meter::new(step_bound(16));
    let full = solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut meter)
        .expect("the completed check supplies its exact work");
    let exact = meter.used();
    let at_limit = solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(exact))
        .expect("the last allowed step succeeds");
    assert_eq!(at_limit.as_slice(), full.as_slice());
    let budget = exact.checked_sub(1).expect("the solver processed a loan");
    let refusal = solve(BODY, &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(budget))
        .expect_err("one fewer step refuses the body");
    assert_eq!(refusal, Bound::TierTwo { function: BODY, points: 98, origins: 16, loans: 16, budget });
    let anonymous = solve((), &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(budget))
        .expect_err("the driver's anonymous flow carries the same dimensions");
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
    let flow = builder.finish().expect("one terminated block");
    let facts = facts(&flow, crate::test_alloc()).expect("liveness and activation converge");
    let found = solve("outlives", &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(u64::MAX))
        .expect("the two relations converge");
    let oracle = tier_two_oracle(&flow, &facts, Plant::None, crate::test_alloc()).expect("two placeholder relations");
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
    let flow = builder.finish().expect("one terminated block");
    let facts = facts(&flow, crate::test_alloc()).expect("liveness and activation converge");
    let found = solve("returned", &flow, &facts, Plant::None, crate::test_alloc(), &mut Meter::new(u64::MAX))
        .expect("all loans reach the return origin");
    let oracle = tier_two_oracle(&flow, &facts, Plant::None, crate::test_alloc()).expect("65 loans reach the return origin");
    assert_eq!(found.as_slice(), oracle.as_slice());
    assert_eq!(found.len(), 65);
    for (l, item) in found.iter().enumerate() {
        let l = u32::try_from(l).expect("index fits in u32");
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
    let flow = b.finish().expect("terminated block");
    let facts = facts(&flow, &heap).unwrap();
    let keep = super::filter::candidates(&flow, &facts, Plant::None, &mut Meter::new(LIMIT), &heap).unwrap();
    assert_eq!(keep.loans.as_slice(), &[true, false]);
    assert_eq!(keep.origins.as_slice(), &[true, false, true, true, true, false]);
    let found = super::tier_two(&flow, &facts, Plant::None, &heap).unwrap();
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
    const N_BORROWS: u32 = (N_BLOCKS * BORROWS_PER_BLOCK) as u32;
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

    let flow = b.finish().expect("huge body builds");
    assert!(flow.stmts.len() >= 19_000);
    assert_eq!(flow.loans.len(), N_BLOCKS * BORROWS_PER_BLOCK + 1);
    let f = facts(&flow, crate::test_alloc()).expect("facts converge");
    assert_eq!(tier_one(&flow, &f, Plant::None, crate::test_alloc()), Ok(TierOne::Refused));

    // Must complete in well under 2,000,000 steps (< 6% of `LIMIT = 33,554,432`).
    let mut meter = Meter::new(2_000_000);
    let found = solve("blaze::engine_bodies_sim", &flow, &f, Plant::None, crate::test_alloc(), &mut meter)
        .expect("huge body stays far below Tier Two budget");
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
