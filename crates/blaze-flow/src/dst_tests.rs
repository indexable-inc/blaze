//! Differential checks over the Stage A ownership input, before any flow analysis.

use crate::{must_ok, must_some};
use crate::flow::{
    BorrowKind, Flow, FlowBuilder, Local, Operand, Origin, Place, Point, Proj, Span,
    Stmt, StmtKind, Value,
};
use blaze_own::{Alloc, cap::Vec};
use blaze_sim::{Broke, Config, Tape, Verdict, broke, check, search};

use crate::cert::{certify_flow, try_certify_linear_flow};
use crate::loans::{TierOne, facts_with_inits, tier_one, tier_one_with_squaring_steps, tier_two};
use crate::moves::{
    DropKind, Inits, MoveFinding, MoveFindingKind, check_moves_with_inits, drop_kind, inits,
};
use crate::record::{Plant, check as check_air, check_planted};
use crate::soundness_oracle::{DEFAULT_MAX_STATES, explore_concrete_ub};

type Air = Flow<Alloc<'static>>;
type Builder = FlowBuilder<Alloc<'static>>;
type Case = Result<(), Broke>;
const S: Span = Span { lo: 0, hi: 1 };
const CASES: u32 = 2048;
const MAX_PLACES: usize = 16;

fn field_pair(b: &mut Builder, root: Place) -> [Place; 2] {
    [b.project(root, Proj::Field(0)), b.project(root, Proj::Field(1))]
}

fn straight_line(t: &Tape, reborrow: bool, use_after_move: bool) -> Air {
    let mut b = FlowBuilder::new_in(6, 2, crate::test_alloc());
    let fields = field_pair(&mut b, Place(2));
    let field = fields[t.index(fields.len(), "moved field")];
    let kind =
        [BorrowKind::Shared, BorrowKind::Mut, BorrowKind::TwoPhase][t.index(3, "borrow kind")];
    let parent = b.origin(false);
    b.mentions_no_drop(4, parent);
    let referent = b.project(Place(4), Proj::Deref);

    let entry = b.block();
    b.start(entry);
    b.stmt(StmtKind::StorageLive(Local(3)), S);
    b.assign(Place(3), Operand::Move(field), S);
    if use_after_move {
        b.assign(Place(0), Operand::Copy(field), S);
    }
    b.stmt(StmtKind::Drop(Place(3)), S);
    b.stmt(StmtKind::StorageDead(Local(3)), S);
    if t.coin("split straight line") {
        let next = b.block();
        b.goto(next, S);
        b.start(next);
    }
    let loan = b.borrow(Place(4), kind, Place(1), parent, S);
    if kind == BorrowKind::TwoPhase {
        b.assign(Place(0), Operand::Copy(Place(1)), S);
        b.stmt(StmtKind::Activate(loan), S);
    }
    let read = if reborrow {
        let child = b.origin(false);
        b.mentions_no_drop(5, child);
        b.borrow(Place(5), BorrowKind::Shared, referent, child, S);
        b.subset(parent, child);
        // Both addresses are valid even with the field moved and the loan live.
        b.raw_address(Place(0), field, t.coin("mutable field address"), S);
        b.raw_address(Place(0), referent, t.coin("mutable referent address"), S);
        b.project(Place(5), Proj::Deref)
    } else {
        referent
    };
    b.assign(Place(0), Operand::Copy(read), S);
    b.stmt(StmtKind::Drop(Place(2)), S);
    b.ret(S);
    must_ok(b.finish(), "terminated straight-line AIR")
}

fn cyclic(t: &Tape, conflict: bool) -> Air {
    let mut b = FlowBuilder::new_in(8, 4, crate::test_alloc());
    let fields = field_pair(&mut b, Place(2));
    let field = fields[t.index(fields.len(), "moved field")];
    let parent = b.origin(false);
    let bridge = b.origin(false);
    let child = b.origin(false);
    b.mentions_no_drop(5, parent);
    b.mentions_no_drop(7, child);
    let referent = b.project(Place(5), Proj::Deref);
    let reborrowed = b.project(Place(7), Proj::Deref);
    let [entry, head, left, right, inner, join, exit, detached] =
        core::array::from_fn(|_| b.block());

    b.start(entry);
    b.goto(head, S);
    b.start(head);
    b.assign(Place(2), Operand::Const, S);
    b.assign(Place(3), Operand::Const, S);
    let loan = b.borrow(Place(5), BorrowKind::TwoPhase, Place(4), parent, S);
    b.subset(parent, bridge);
    b.subset(bridge, parent);
    let mut arms = [left, right];
    if t.coin("reverse outer arms") {
        arms.swap(0, 1);
    }
    b.switch(Place(1), &arms, S);
    b.start(left);
    b.assign(Place(6), Operand::Move(field), S);
    b.assign(Place(6), Operand::Move(Place(3)), S);
    b.goto(join, S);
    b.start(right);
    let mut arms = [inner, join];
    if t.coin("reverse inner arms") {
        arms.swap(0, 1);
    }
    b.switch(Place(1), &arms, S);
    b.start(inner);
    b.borrow(Place(7), BorrowKind::Shared, referent, child, S);
    b.subset(bridge, child);
    b.assign(Place(0), Operand::Copy(reborrowed), S);
    b.stmt(StmtKind::StorageDead(Local(7)), S);
    b.goto(join, S);
    b.start(join);
    b.stmt(StmtKind::Activate(loan), S);
    if conflict {
        b.assign(Place(4), Operand::Const, S);
    }
    b.assign(Place(0), Operand::Copy(referent), S);
    b.stmt(StmtKind::Drop(Place(2)), S);
    b.stmt(StmtKind::Drop(Place(3)), S);
    if t.coin("repeat flagged drop") {
        b.stmt(StmtKind::Drop(Place(3)), S);
    }
    b.assign(Place(6), Operand::Const, S);
    b.stmt(StmtKind::Drop(Place(6)), S);
    // The test returns a constant. Clear the scratch read before revisiting the loan's issue.
    b.assign(Place(0), Operand::Const, S);
    let mut edges = [head, exit];
    if t.coin("exit before back edge") {
        edges.swap(0, 1);
    }
    b.switch(Place(1), &edges, S);
    b.start(exit);
    b.ret(S);
    b.start(detached);
    b.stmt(StmtKind::Drop(Place(4)), S);
    b.stmt(StmtKind::Unreachable, S);
    must_ok(b.finish(), "terminated cyclic AIR")
}

fn bit(p: Place) -> u16 {
    1 << p.index()
}

/// Enumerate exact path states and merge only equal (statement, initialized places) pairs.
/// The generated subset has whole-local assignments, individual moves, fields, and derefs.
fn path_verdicts(flow: &Air, st: &Inits<Alloc<'static>>, found: &[MoveFinding]) -> Case {
    let alloc = crate::test_alloc();
    let mut initial = 0;
    let mut descendants = [0; MAX_PLACES];
    let mut overlaps = [0; MAX_PLACES];
    for (index, row) in flow.places.iter().enumerate() {
        let p = Place(must_ok(u32::try_from(index), "tiny place table"));
        if (1..=flow.args).contains(&row.local.0) {
            initial |= bit(p);
        }
        let mut ancestor = Some(p);
        while let Some(q) = ancestor {
            descendants[q.index()] |= bit(p);
            overlaps[p.index()] |= bit(q);
            ancestor = flow.place(q).parent;
        }
    }

    let mut states = with alloc = alloc { crate::guarded(Vec::from_slice(&[(flow.entry(), initial)])) };
    let mut cursor = 0;
    while let Some(&(s, mask)) = states.get(cursor) {
        cursor += 1;
        let next = match flow.stmt(s).kind {
            StmtKind::Assign { dest, value } => {
                let killed = match value {
                    Value::Use(Operand::Move(p)) => descendants[p.index()],
                    Value::Use(Operand::Copy(_) | Operand::Const) | Value::Borrow { .. } => 0,
                    Value::Aggregate(_) if flow.raw_address(s).is_some() => 0,
                    Value::Aggregate(_) => return Err(broke!(harness: "unexpected aggregate")),
                };
                (mask & !killed) | descendants[dest.index()]
            }
            StmtKind::Drop(p) => mask & !descendants[p.index()],
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                mask & !descendants[flow.local_place(l).index()]
            }
            StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
            | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
            | StmtKind::Suspend { .. } => mask,
            StmtKind::Call { .. } => return Err(broke!(harness: "unexpected call")),
        };
        flow.for_each_succ(s, |succ| {
            if !states.contains(&(succ, next)) {
                with alloc = alloc { states.push((succ, next)); }
            }
        });
    }

    let mut expected = with alloc = alloc { crate::guarded(Vec::new()) };
    for (index, row) in flow.stmts.iter().enumerate() {
        let s = Stmt(must_ok(u32::try_from(index), "tiny statement table"));
        let masks = states.iter().filter_map(|&(at, mask)| (at == s).then_some(mask));
        if let StmtKind::Drop(p) = row.kind {
            let (mut initialized, mut uninitialized) = (0, 0);
            for mask in masks {
                initialized |= mask;
                uninitialized |= !mask;
            }
            let kind = if initialized & bit(p) == 0 {
                DropKind::Nothing
            } else if uninitialized & bit(p) != 0 {
                DropKind::Flag
            } else if uninitialized & descendants[p.index()] != 0 {
                DropKind::Open
            } else {
                DropKind::Static
            };
            if drop_kind(flow, st, s, p) != kind {
                return Err(
                    broke!(oracle: "drop kind at statement ", s.0, " disagrees with path states"),
                );
            }
            continue;
        }
        let mut check_read = |place: Place, required: u16| {
            if masks.clone().any(|mask| mask & required != required) {
                let finding = MoveFinding {
                    at: Point::start(s),
                    place,
                    kind: MoveFindingKind::UseOfMoved,
                    span: row.span,
                };
                with alloc = alloc { expected.push(finding); }
            }
        };
        if let Some((mut place, _)) = flow.raw_address(s) {
            while let Some(prefix) = flow.next_deref_pointer(&mut place) {
                // Only the pointer and its ancestors need initialization.
                check_read(prefix, overlaps[prefix.index()]);
            }
            continue;
        }
        let read = match row.kind {
            StmtKind::Assign { value: Value::Use(Operand::Copy(p) | Operand::Move(p)), .. }
            | StmtKind::Assign { value: Value::Borrow { place: p, .. }, .. }
            | StmtKind::Switch { on: p, .. } => Some(p),
            StmtKind::Return => Some(Place(0)),
            StmtKind::Assign { value: Value::Use(Operand::Const), .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Drop(_)
            | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
            | StmtKind::Unreachable | StmtKind::Suspend { .. } => None,
            StmtKind::Assign { value: Value::Aggregate(_), .. } | StmtKind::Call { .. } => {
                return Err(broke!(harness: "unexpected multi-operand statement in path oracle"));
            }
        };
        if let Some(p) = read {
            check_read(p, descendants[p.index()] | overlaps[p.index()]);
        }
    }
    if expected.as_slice() != found {
        return Err(broke!(oracle: "move findings disagree with path states"));
    }
    Ok(())
}

fn differential(flow: &Air, linear: bool, has_cycle: bool, clean: bool) -> Case {
    let alloc = crate::test_alloc();
    let fast = try_certify_linear_flow(flow);
    let actual = must_ok(check_air(flow, alloc), "tiny AIR fits checker bounds");
    if fast.is_some() != linear || (linear && actual.proof.and_then(|p| p.tcb_proof()) != fast) {
        return Err(broke!(oracle: "unexpected linear certificate dispatch"));
    }

    let init = must_ok(inits(flow, Plant::None, alloc), "tiny move lattice converges");
    let moves = check_moves_with_inits(flow, &init, Plant::None, alloc);
    path_verdicts(flow, &init, &moves)?;
    let facts = must_ok(facts_with_inits(flow, init, Plant::None, alloc), "tiny facts converge");
    let mut subset_steps = 0;
    let tier = must_ok(
        tier_one_with_squaring_steps(flow, &facts, Plant::None, alloc, &mut subset_steps),
        "tiny location-insensitive closure converges",
    );
    // In this test build, tier_two cross-checks its complete findings with the dense
    // statement-point Polonius oracle. Run it even when Tier 1 accepts.
    let borrows =
        must_ok(tier_two(flow, &facts, Plant::None, alloc), "tiny Polonius graph converges");
    if has_cycle {
        // The only effect of KnownIgnored here (there are no signature placeholders)
        // is selecting the reference worklists in place of repeated squaring.
        let init = must_ok(inits(flow, Plant::None, alloc), "unplanted initialization");
        let reference = must_ok(facts_with_inits(flow, init, Plant::KnownIgnored, alloc), "reference facts converge");
        let (live_steps, active_steps) = facts.squaring_steps();
        if live_steps == 0
            || active_steps == 0
            || subset_steps == 0
            || reference.squaring_steps() != (0, 0)
        {
            return Err(broke!(oracle: "cyclic case missed a squaring path"));
        }
        for i in 0..flow.stmts.len() {
            let s = Stmt(must_ok(u32::try_from(i), "tiny statement table"));
            for loan in 0..flow.loans.len() {
                let loan = crate::Loan(must_ok(u32::try_from(loan), "tiny loan table"));
                if facts.is_active(flow, s, loan) != reference.is_active(flow, s, loan) {
                    return Err(
                        broke!(oracle: "activation disagrees with worklist at statement ", s.0),
                    );
                }
            }
            for p in [Point::start(s), Point::mid(s)] {
                for o in (0..flow.origins).map(Origin) {
                    if facts.is_live(flow, p, o) != reference.is_live(flow, p, o) {
                        return Err(
                            broke!(oracle: "liveness disagrees with worklist at point ", p.0),
                        );
                    }
                }
            }
        }
        let reference_tier = must_ok(
            tier_one(flow, &reference, Plant::KnownIgnored, alloc),
            "reference subsets converge",
        );
        if tier != reference_tier || tier == TierOne::Accepted && !borrows.is_empty() {
            return Err(broke!(oracle: "location-insensitive verdict disagrees with reference"));
        }
    }
    if actual.moves.as_slice() != moves.as_slice()
        || actual.borrows.as_slice() != borrows.as_slice()
    {
        return Err(broke!(oracle: "record findings disagree with full move and Polonius check"));
    }
    let accepted = moves.is_empty() && borrows.is_empty();
    if accepted != clean || actual.proof.is_some() != accepted || actual.cert_error.is_some() {
        return Err(broke!(oracle: "unexpected acceptance or certificate refusal"));
    }
    if accepted
        && (with alloc = alloc { certify_flow(flow).is_err() }
            || actual.proof.and_then(|p| p.tcb_proof()).is_none()
            || explore_concrete_ub(flow, DEFAULT_MAX_STATES, alloc).is_some())
    {
        return Err(broke!(oracle: "accepted AIR failed certificate or concrete execution"));
    }
    Ok(())
}

#[test]
fn straight_line_air_matches_general_checker() {
    check(Config::cases(CASES), |t| {
        let reborrow = t.coin("subset-bearing reborrow");
        let use_after_move = t.one_in(8, "read moved field");
        let flow = straight_line(t, reborrow, use_after_move);
        differential(&flow, !reborrow && !use_after_move, false, !use_after_move)
    });
}

#[test]
fn cyclic_air_matches_worklists_polonius_and_paths() {
    check(Config::cases(CASES), |t| {
        let conflict = t.one_in(8, "write before last use");
        differential(&cyclic(t, conflict), false, true, !conflict)
    });
}

#[derive(Clone, Copy)]
enum Omit {
    Subset,
    MoveKill,
}

fn control_case(t: &Tape, omit: Omit, planted: bool) -> Case {
    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(3, 1, alloc);
    let entry = b.block();
    b.start(entry);
    t.span("irrelevant statements", |t| {
        for _ in 0..t.index(4, "padding count") {
            b.mention(Place(1), S);
        }
    });
    let edge_or_move = match omit {
        Omit::Subset => {
            let issued = b.origin(false);
            let held = b.origin(false);
            b.mentions_no_drop(2, held);
            b.borrow(Place(2), BorrowKind::Shared, Place(1), issued, S);
            b.subset(issued, held);
            b.assign(Place(1), Operand::Const, S);
            b.assign(Place(0), Operand::Copy(Place(2)), S)
        }
        Omit::MoveKill => {
            let at = b.assign(Place(2), Operand::Move(Place(1)), S);
            b.assign(Place(0), Operand::Copy(Place(1)), S);
            at
        }
    };
    b.ret(S);
    let mut flow = must_ok(b.finish(), "terminated control AIR");
    if explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc).is_none() {
        return Err(broke!(harness: "control has no concrete counterexample"));
    }
    if planted {
        match omit {
            Omit::Subset => {
                must_some(flow.subsets.pop(), "single subset edge");
            }
            Omit::MoveKill => {
                // Preserve the operand read and destination gen. Delete just the move kill.
                flow.stmts[edge_or_move.index()].kind =
                    StmtKind::Assign { dest: Place(2), value: Value::Use(Operand::Copy(Place(1))) };
            }
        }
    }
    // Disable the linear shortcut so both controls exercise the shipped general analysis.
    let checked = must_ok(check_planted(&flow, Plant::KnownIgnored, alloc), "tiny control converges");
    let lost = match omit {
        Omit::Subset => checked.borrows.is_empty(),
        Omit::MoveKill => checked.moves.is_empty(),
    };
    if lost {
        return Err(match omit {
            Omit::Subset => broke!(oracle: "lost loan after deleting one subset edge"),
            Omit::MoveKill => broke!(oracle: "lost move after deleting one move kill"),
        });
    }
    Ok(())
}

fn check_control(omit: Omit, message: &str) {
    let config = Config::cases(16);
    assert!(matches!(search(config.clone(), |t| control_case(t, omit, false)), Verdict::Passed(_)));
    let Verdict::Failed(failure) = search(config, |t| control_case(t, omit, true)) else {
        panic!("planted AIR mutation survived");
    };
    assert_eq!(failure.case, 1);
    assert_eq!(failure.failure.origin, blaze_sim::Origin::Oracle);
    assert!(failure.failure.text.contains(message), "{failure:?}");
    assert!(failure.least.choices.iter().all(|c| c.value == 0), "the least tape should omit all padding");
    assert!(failure.shrink_runs > 0);
}

#[test]
fn omitted_air_subset_edge_shrinks() {
    check_control(Omit::Subset, "lost loan");
}

#[test]
fn omitted_air_move_kill_shrinks() {
    check_control(Omit::MoveKill, "lost move");
}
