//! The simulations (an oracle and a planted bug each) and the fixtures from the written sources
//! (flow.md: the Reference, RFC 2094, RFC 2025, the Polonius book).

use std::collections::BTreeSet;
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_own::{Alloc, cap};
use blaze_sim::{Broke, Config, Tape, check, control};

use crate::{must_ok, must_some};
use crate::flow::{BorrowKind, Flow, FlowBuilder, Local, Operand, Origin, Place, Point, Proj, Span, Stmt, StmtKind};
use crate::loans::{BorrowFinding, Kept, LoanParts, TierOne, facts, tier_one, tier_two};
use crate::moves::{DropKind, MoveFindingKind, MoveOut, check_moves, check_moves_planted, drop_kind, inits, move_out};
use crate::record::{Plant, check as check_body};
use crate::soundness_oracle::{DEFAULT_MAX_STATES, UbKind, explore_concrete_ub};

const S: Span = Span { lo: 0, hi: 0 };

#[test]
fn raw_address_saves_the_base_only_for_its_current_storage_lifetime() {
    let a = crate::test_alloc();
    for mutable in [false, true] {
        for (ended, projected) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut b = FlowBuilder::new_in(3, 0, a);
            let (entry, park, resume, cancel) = (b.block(), b.block(), b.block(), b.block());
            b.start(entry);
            b.stmt(StmtKind::StorageLive(Local(1)), S);
            b.assign(Place(1), Operand::Const, S);
            let source = if projected { b.project(Place(1), Proj::Field(0)) } else { Place(1) };
            let addr = b.raw_address(Place(2), source, mutable, S);
            if ended {
                b.stmt(StmtKind::StorageDead(Local(1)), S);
                // Reuse the slot so the storage-live intersection alone cannot pass this test.
                b.stmt(StmtKind::StorageLive(Local(1)), S);
            }
            b.goto(park, S);
            b.start(park);
            b.suspend(resume, cancel);
            b.start(resume);
            b.assign(Place(0), Operand::Copy(Place(2)), S);
            b.ret(S);
            b.start(cancel);
            b.stmt(StmtKind::Unreachable, S);
            let flow = must_ok(b.finish(), "raw pointer flow");
            assert_eq!(flow.raw_address(addr), Some((source, mutable)));
            let StmtKind::Assign { dest: Place(2), value: crate::Value::Aggregate(ops) } = flow.stmt(addr).kind else {
                panic!("linear reachability requires an aggregate");
            };
            assert_eq!(flow.ops(ops), &[Operand::Copy(source)]);
            assert!(flow.loans.is_empty());
            let saved = must_ok(crate::saved(&flow, a), "saved locals");
            let plan = must_ok(crate::saved_plan(&flow, a), "storage conflicts");
            assert_eq!(saved.is_saved(Local(1)), !ended);
            assert!(saved.is_saved(Local(2)));
            assert_eq!(plan.locals.contains(&Local(1)), !ended);
            if !ended {
                assert_eq!(&plan.locals[..], &[Local(1), Local(2)]);
                assert_ne!(plan.conflicts[0] & 2, 0, "pointer and target must not overlap");
            }
        }
    }
}

#[test]
fn raw_address_preserves_the_linear_obligation_until_a_move() {
    use crate::cert::{FlowCertError, certify_flow_with_linear};

    let alloc = crate::test_alloc();
    for consume in [false, true] {
        let mut b = FlowBuilder::new_in(3, 1, alloc);
        let entry = b.block();
        b.start(entry);
        b.raw_address(Place(2), Place(1), false, S);
        b.assign(Place(0), if consume { Operand::Move(Place(1)) } else { Operand::Const }, S);
        let exit = b.ret(S);
        let flow = finish(b);
        let mut text = String::new();
        must_ok(flow.print(&mut text), "print raw address");
        assert!(text.contains("_2 = &raw const _1\n"));
        let cert = with alloc = alloc { certify_flow_with_linear(&flow, &[Local(1)]) };
        if consume {
            assert!(cert.is_ok());
        } else {
            assert_eq!(cert.err(), Some(FlowCertError::LinearLeakAtExit { point: exit.0, local: 1 }));
        }
    }
}

#[test]
fn raw_address_requires_initialized_pointer_prefixes_only() {
    let a = crate::test_alloc();
    for mutable in [false, true] {
        for indirect in [false, true] {
            let mut b = FlowBuilder::new_in(2, 0, a);
            let entry = b.block();
            b.start(entry);
            b.stmt(StmtKind::StorageLive(Local(1)), S);
            let source = if indirect { b.project(Place(1), Proj::Deref) } else { Place(1) };
            b.raw_address(Place(0), source, mutable, S);
            b.ret(S);
            let flow = must_ok(b.finish(), "address of uninitialized storage");
            let findings = must_ok(check_moves(&flow, a), "move check");
            assert_eq!(findings.is_empty(), !indirect);
            let cert = with alloc = a { crate::cert::certify_flow(&flow) };
            assert_eq!(cert.is_ok(), !indirect);
            assert_eq!(explore_concrete_ub(&flow, DEFAULT_MAX_STATES, a).is_some(), indirect);
            if indirect {
                assert!(findings.iter().any(|f| f.place == Place(1) && f.kind == MoveFindingKind::UseOfMoved));
            }
        }
    }
}

#[test]
fn raw_address_only_shallow_reads_dereferenced_pointers() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for mutable in [false, true] {
        for kind in [BorrowKind::Shared, BorrowKind::Mut] {
            for (indirect, borrow_pointee, projection) in [
                (false, false, Proj::Deref),
                (true, false, Proj::Deref),
                (true, true, Proj::Deref),
                (true, true, Proj::DerefBox),
            ] {
                let mut b = FlowBuilder::new_in(4, 1, alloc);
                let r = Place(1);
                let pointee = b.project(r, projection);
                let origin = b.origin(false);
                b.mentions(2, origin);
                let entry = b.block();
                b.start(entry);
                let loan = b.borrow(Place(2), kind, if borrow_pointee { pointee } else { r }, origin, S);
                let addr = b.raw_address(Place(3), if indirect { pointee } else { r }, mutable, S);
                b.assign(Place(3), Operand::Move(Place(2)), S);
                b.assign(Place(0), Operand::Const, S);
                b.ret(S);
                let flow = finish(b);
                let mut accesses = Vec::new();
                crate::loans::for_each_access(&flow, addr, |a| accesses.push((a.place, a.write, a.deep)));
                if indirect {
                    assert_eq!(accesses, [(r, false, false), (Place(3), true, false)]);
                } else {
                    assert_eq!(accesses, [(Place(3), true, false)]);
                }
                let rec = must_ok(check_body(&flow, alloc), "borrow check");
                assert!(rec.moves.is_empty());
                let cert = with alloc = alloc { certify_flow(&flow) };
                let ub = explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc);
                if indirect && !borrow_pointee && kind == BorrowKind::Mut {
                    assert_eq!(&rec.borrows[..], &[BorrowFinding::Invalidated {
                        at: Point::start(addr), loan, span: S, returned: false,
                    }]);
                    assert_eq!(cert.err(), Some(FlowCertError::LoanConflict { point: addr.0, loan: loan.0 }));
                    assert!(matches!(must_some(ub, "pointer read").kind, UbKind::MutAliasing { stmt, .. } if stmt == addr));
                } else {
                    assert!(rec.borrows.is_empty());
                    assert!(cert.is_ok());
                    assert!(ub.is_none());
                }
            }
        }
    }
}

#[test]
fn raw_address_of_moved_box_contents_still_has_a_live_pointer() {
    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(3, 1, alloc);
    let pointee = b.project(Place(1), Proj::DerefBox);
    let entry = b.block();
    b.start(entry);
    b.assign(Place(2), Operand::Move(pointee), S);
    b.raw_address(Place(0), pointee, false, S);
    b.ret(S);
    let flow = finish(b);
    assert!(kinds(&flow).is_empty());
    let cert = with alloc = alloc { crate::cert::certify_flow(&flow) };
    assert!(cert.is_ok());
    assert!(explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc).is_none());
}

#[test]
fn raw_address_at_an_overlapping_index_requires_the_box_but_not_its_contents() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for in_pair in [false, true] {
        for move_contents in [false, true] {
            let mut b = FlowBuilder::new_in(3, 1, alloc);
            let first = b.project(Place(1), Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let indexed = b.project(Place(1), Proj::Index);
            let first_box = if in_pair { b.project(first, Proj::Field(0)) } else { first };
            let pointer = if in_pair { b.project(indexed, Proj::Field(0)) } else { indexed };
            let moved = if move_contents { b.project(first_box, Proj::DerefBox) } else { first_box };
            let pointee = b.project(pointer, Proj::DerefBox);
            let entry = b.block();
            b.start(entry);
            b.assign(Place(2), Operand::Move(moved), S);
            let addr = b.raw_address(Place(0), pointee, false, S);
            b.ret(S);
            let flow = finish(b);
            let cert = with alloc = alloc { certify_flow(&flow) };
            let ub = explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc);
            if move_contents {
                assert!(kinds(&flow).is_empty());
                assert!(cert.is_ok());
                assert!(ub.is_none());
            } else {
                assert_eq!(kinds(&flow), [(addr, pointer, MoveFindingKind::UseOfMoved)]);
                assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: addr.0, local: 1 }));
                assert_eq!(must_some(ub, "index may be zero").kind,
                    UbKind::UseAfterMoveOrUninit { stmt: addr, local: Local(1), cell: 0 });
            }
        }
    }
}

#[test]
fn indexed_pointer_loads_observe_moves_before_and_within_the_statement() {
    use crate::cert::{FlowCertError, certify_flow};

    #[derive(Clone, Copy)]
    enum Access { Drop, Out, Call(u32) }
    let alloc = crate::test_alloc();
    for dynamic in [false, true] {
        // The wide call also exercises the epoch-based intra-statement move set.
        for access in [Access::Drop, Access::Out, Access::Call(1), Access::Call(18)] {
            let mut b = FlowBuilder::new_in(21, 19, alloc);
            let first = b.project(Place(1), Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let pointer = b.project(Place(1), if dynamic {
                Proj::Index
            } else {
                Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false }
            });
            let dest = b.project(pointer, Proj::DerefBox);
            let entry = b.block();
            b.start(entry);
            b.assign(Place(0), Operand::Const, S);
            let at = match access {
                Access::Drop => {
                    b.assign(Place(20), Operand::Move(first), S);
                    b.stmt(StmtKind::Drop(dest), S)
                }
                Access::Out => {
                    let moved = b.assign(Place(20), Operand::Move(first), S);
                    let origin = b.origin(false);
                    b.borrow(Place(20), BorrowKind::Out, dest, origin, S);
                    Stmt(moved.0 + 1)
                }
                Access::Call(width) => {
                    let mut args = std::vec![Operand::Move(first)];
                    args.extend((2..=width).map(|i| Operand::Move(Place(i))));
                    b.call(&args, dest, S)
                }
            };
            b.ret(S);
            let flow = finish(b);
            let cert = with alloc = alloc { certify_flow(&flow) };
            if dynamic {
                assert_eq!(kinds(&flow), [(at, pointer, MoveFindingKind::UseOfMoved)]);
                assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: at.0, local: 1 }));
            } else {
                assert!(kinds(&flow).is_empty());
                assert!(cert.is_ok());
            }
        }
    }
}

#[test]
fn raw_address_at_an_overlapping_index_conflicts_only_with_a_mutable_loan_of_the_box() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for borrow_contents in [false, true] {
        let mut b = FlowBuilder::new_in(4, 1, alloc);
        let first = b.project(Place(1), Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
        let borrowed = if borrow_contents { b.project(first, Proj::DerefBox) } else { first };
        let pointer = b.project(Place(1), Proj::Index);
        let pointee = b.project(pointer, Proj::DerefBox);
        let origin = b.origin(false);
        b.mentions(2, origin);
        let entry = b.block();
        b.start(entry);
        let loan = b.borrow(Place(2), BorrowKind::Mut, borrowed, origin, S);
        let addr = b.raw_address(Place(3), pointee, false, S);
        b.assign(Place(3), Operand::Move(Place(2)), S);
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);
        let flow = finish(b);
        let rec = must_ok(check_body(&flow, alloc), "borrow check");
        assert!(rec.moves.is_empty());
        let cert = with alloc = alloc { certify_flow(&flow) };
        let ub = explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc);
        if borrow_contents {
            assert!(rec.borrows.is_empty());
            assert!(cert.is_ok());
            assert!(ub.is_none());
        } else {
            assert_eq!(&rec.borrows[..], &[BorrowFinding::Invalidated {
                at: Point::start(addr), loan, span: S, returned: false,
            }]);
            assert_eq!(cert.err(), Some(FlowCertError::LoanConflict { point: addr.0, loan: loan.0 }));
            assert!(matches!(must_some(ub, "index may be zero").kind, UbKind::MutAliasing { stmt, .. } if stmt == addr));
        }
    }
}

// ---------------------------------------------------------------- random flows from a tape

/// A random small flow: up to 5 locals, 4 projections, 4 origins, 5 blocks of up to 4 rows.
fn random_flow(t: &Tape) -> Flow<blaze_own::Alloc<'static>> {
    let locals = 2 + must_ok(u32::try_from(t.below(4, "locals")), "bounded draw fits u32");
    let args = must_ok(u32::try_from(t.below(u64::from(locals), "args")), "bounded draw fits u32");
    let mut b = FlowBuilder::new_in(locals, args, crate::test_alloc());
    let mut places: Vec<Place> = (0..locals).map(Place).collect();
    for _ in 0..t.below(5, "projections") {
        let parent = places[t.index(places.len(), "parent")];
        let proj = match t.below(6, "proj") {
            0 => Proj::Field(0),
            1 => Proj::Field(1),
            2 => Proj::Deref,
            3 => Proj::DerefBox,
            4 => Proj::Index,
            _ => Proj::Downcast(0),
        };
        let marked = matches!(proj, Proj::Field(_)) && t.one_in(4, "drop type");
        let p = b.project_marked(parent, proj, marked);
        if !places.contains(&p) {
            places.push(p);
        }
    }
    let origins: Vec<_> =
        (0..1 + t.below(4, "origins")).map(|_| b.origin(t.one_in(3, "placeholder"))).collect();
    for l in 0..locals {
        for &o in &origins {
            if t.coin("mentions") {
                b.mentions(l, o);
            }
        }
    }
    if t.one_in(3, "known") {
        let (x, y) = (origins[t.index(origins.len(), "kf")], origins[t.index(origins.len(), "ki")]);
        b.known(x, y);
    }
    let blocks: Vec<_> = (0..1 + t.below(5, "blocks")).map(|_| b.block()).collect();
    let mut loans = Vec::new();
    let place = |t: &Tape, what| places[t.index(places.len(), what)];
    let operand = |t: &Tape| match t.below(3, "operand") {
        0 => Operand::Copy(place(t, "copy")),
        1 => Operand::Move(place(t, "move")),
        _ => Operand::Const,
    };
    for &bb in &blocks {
        b.start(bb);
        for _ in 0..t.below(5, "rows") {
            match t.below(8, "stmt") {
                0 | 1 => {
                    let (dest, op) = (place(t, "dest"), operand(t));
                    b.assign(dest, op, S);
                }
                2 | 3 => {
                    let kind = *t
                        .pick(
                            &[BorrowKind::Shared, BorrowKind::Mut, BorrowKind::TwoPhase, BorrowKind::Shallow],
                            "kind",
                        )
                        .unwrap_or(&BorrowKind::Shared);
                    let (dest, of) = (place(t, "bdest"), place(t, "borrowed"));
                    let o = origins[t.index(origins.len(), "origin")];
                    loans.push(b.borrow(dest, kind, of, o, S));
                }
                4 => {
                    // A call relating an argument's origin to its destination's.
                    let (x, y) = (origins[t.index(origins.len(), "from")], origins[t.index(origins.len(), "into")]);
                    let (arg, dest) = (operand(t), place(t, "rdest"));
                    b.call(&[arg], dest, S);
                    b.subset(x, y);
                }
                5 => {
                    let l = crate::flow::Local(must_ok(
                        u32::try_from(t.below(u64::from(locals), "storage")),
                        "bounded draw fits u32",
                    ));
                    let kind = if t.coin("dead") { StmtKind::StorageDead(l) } else { StmtKind::StorageLive(l) };
                    b.stmt(kind, S);
                }
                6 => {
                    let p = place(t, "drop");
                    b.stmt(StmtKind::Drop(p), S);
                }
                _ => {
                    if let Some(&l) = t.pick(&loans, "activate") {
                        b.stmt(StmtKind::Activate(l), S);
                    } else {
                        let (x, y, dest) = (operand(t), operand(t), place(t, "cdest"));
                        b.call(&[x, y], dest, S);
                    }
                }
            }
            // An assignment's or reborrow's own constraint, on any row.
            if t.coin("own subset") {
                let (x, y) = (origins[t.index(origins.len(), "sf")], origins[t.index(origins.len(), "si")]);
                b.subset(x, y);
            }
        }
        match t.below(3, "terminator") {
            0 => {
                let to = blocks[t.index(blocks.len(), "goto")];
                b.goto(to, S);
            }
            1 => {
                let (x, y) = (blocks[t.index(blocks.len(), "t0")], blocks[t.index(blocks.len(), "t1")]);
                let on = place(t, "on");
                b.switch(on, &[x, y], S);
            }
            _ => {
                b.ret(S);
            }
        }
    }
    match b.finish() {
        Ok(f) => f,
        Err(e) => panic!("the generator made a malformed flow: {e:?}"),
    }
}

// ---------------------------------------------------------------- the move oracle

type Found = BTreeSet<(Point, Place, MoveFindingKind)>;

/// The plainest move check: walk every path from the entry with each block entered at most three
/// times (enough for a gen/kill fact: a path to the last move, then a cycle-free path on to the
/// use, may share each block twice and the use's block once more), keep one concrete
/// uninitialized flag per place, and record a finding wherever the rule holds on that path.
fn oracle_moves(flow: &Flow<blaze_own::Alloc<'static>>) -> Result<Found, Broke> {
    let m = flow.places.len();
    let mut found = Found::new();
    let entry: Vec<bool> = (0..m)
        .map(|q| {
            let l = flow.places[q].local.0;
            !(l >= 1 && l <= flow.args)
        })
        .collect();
    let mut visits = std::vec![0u8; flow.blocks.len()];
    visits[0] = 1;
    let mut stack = std::vec![(flow.entry(), entry, visits)];
    let mut steps = 0u32;
    while let Some((s, mut un, visits)) = stack.pop() {
        steps += 1;
        if steps > 3_000_000 {
            return Err(Broke::Harness(String::from("the path oracle passed 3e6 steps")));
        }
        let at = Point::start(s);
        let maybe = |un: &[bool], q: Place| {
            (0..m).any(|r| {
                let place = Place(crate::low32(r));
                un[r] && (flow.is_prefix(place, q) || flow.is_prefix(q, place))
            })
        };
        let mut operand = |un: &[bool], o: Operand| {
            if let Operand::Copy(p) | Operand::Move(p) = o {
                if maybe(un, p) {
                    found.insert((at, p, MoveFindingKind::UseOfMoved));
                }
                if let (Operand::Move(_), Some(why)) = (o, move_out(flow, p)) {
                    found.insert((at, p, MoveFindingKind::MoveOut(why)));
                }
            }
        };
        let set = |un: &mut Vec<bool>, p: Place, to: bool| {
            for q in 0..m {
                if flow.is_prefix(p, Place(crate::low32(q))) {
                    un[q] = to;
                }
            }
        };
        let mut dest = None;
        let mut moved = Vec::new();
        // Operands are read left to right, each after the moves of those before it.
        let mut seen = un.clone();
        match flow.stmt(s).kind {
            StmtKind::Assign { dest: d, value } => {
                if let Some((source, _)) = flow.raw_address(s) {
                    crate::moves::for_each_pointer_prefix(flow, source, |pointer| {
                        if un[pointer.index()] {
                            found.insert((at, pointer, MoveFindingKind::UseOfMoved));
                        }
                    });
                } else {
                    crate::moves::for_each_operand(flow, value, |o| {
                        operand(&seen, o);
                        if let Operand::Move(p) = o {
                            set(&mut seen, p, true);
                        }
                        moved.push(o);
                    });
                }
                if let crate::flow::Value::Borrow { place, .. } = value {
                    if maybe(&un, place) {
                        found.insert((at, place, MoveFindingKind::UseOfMoved));
                    }
                }
                dest = Some(d);
            }
            StmtKind::Call { args, dest: d } => {
                for o in flow.ops(args) {
                    operand(&seen, *o);
                    if let Operand::Move(p) = *o {
                        set(&mut seen, p, true);
                    }
                    moved.push(*o);
                }
                dest = Some(d);
            }
            StmtKind::Switch { on, .. } if maybe(&un, on) => {
                found.insert((at, on, MoveFindingKind::UseOfMoved));
            }
            StmtKind::Return if maybe(&un, Place(0)) => {
                found.insert((at, Place(0), MoveFindingKind::UseOfMoved));
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => set(&mut un, Place(l.0), true),
            StmtKind::Drop(p) => {
                let (mut cur, mut through) = (p, false);
                while let Some(parent) = flow.place(cur).parent {
                    through |= matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
                    if through && un[parent.index()] {
                        found.insert((at, parent, MoveFindingKind::UseOfMoved));
                    }
                    cur = parent;
                }
                set(&mut un, p, true);
            }
            StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Activate(_) | StmtKind::Mention(_)
            | StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
        }
        if let Some(d) = dest {
            let (mut cur, mut through) = (d, false);
            while let Some(parent) = flow.place(cur).parent {
                through |= matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
                cur = parent;
                if seen[cur.index()] {
                    let kind = if through { MoveFindingKind::UseOfMoved } else { MoveFindingKind::AssignToMovedPart };
                    found.insert((at, if through { cur } else { d }, kind));
                }
            }
            for o in moved {
                if let Operand::Move(p) = o {
                    set(&mut un, p, true);
                }
            }
            set(&mut un, d, false);
        }
        let terminator = flow.stmt(s).kind.is_terminator();
        flow.for_each_succ(s, |t| {
            let mut v = visits.clone();
            if terminator {
                let b = flow.stmt_block[t.index()].index();
                if v[b] >= 3 {
                    return;
                }
                v[b] += 1;
            }
            stack.push((t, un.clone(), v));
        });
    }
    Ok(found)
}

fn moves_case(t: &Tape, plant: Plant) -> Result<(), Broke> {
    let flow = random_flow(t);
    crate::loans::assert_tiers_equal_for_fixture(&flow);
    let got: Found = match check_moves_planted(&flow, plant, crate::test_alloc()) {
        Ok(v) => v.iter().map(|f| (f.at, f.place, f.kind)).collect(),
        Err(b) => return Err(Broke::Harness(format!("{b:?}"))),
    };
    let want = oracle_moves(&flow)?;
    if got != want {
        let missed: Vec<_> = want.difference(&got).collect();
        let extra: Vec<_> = got.difference(&want).collect();
        let mut text = String::new();
        let _ = flow.print(&mut text);
        return Err(Broke::Oracle(format!("move check missed {missed:?}, extra {extra:?} in\n{text}")));
    }
    Ok(())
}

/// The move check equals the path oracle on random flows, loops included (the Reference: "After
/// moving out of a place expression that evaluates to a local variable, the location is
/// deinitialized and cannot be read from again until it is reinitialized").
#[test]
fn move_check_equals_path_oracle() {
    check(Config::cases(400), |t| moves_case(t, Plant::None));
}

/// Planted: the join intersects where it must unite; the oracle sees findings missed.
#[test]
fn move_check_control_intersecting_join() {
    control(Config::cases(400), Plant::None, Plant::MovesIntersect, "move check missed [(", moves_case);
}

// ---------------------------------------------------------------- the tiers' obligation

fn tiers_case(t: &Tape, plant: Plant) -> Result<(), Broke> {
    let flow = random_flow(t);
    let harness = |b| Broke::Harness(format!("{b:?}"));
    let facts = facts(&flow, crate::test_alloc()).map_err(harness)?;
    let one = tier_one(&flow, &facts, plant, crate::test_alloc()).map_err(harness)?;
    let two = tier_two(&flow, &facts, plant, crate::test_alloc()).map_err(harness)?;
    if one == TierOne::Accepted && !two.is_empty() {
        let mut text = String::new();
        let _ = flow.print(&mut text);
        return Err(Broke::Oracle(format!("tier one accepted what tier two refuses: {two:?} in\n{text}")));
    }
    Ok(())
}

/// flow.md 5: every fact tier two derives is one tier one derives (the Polonius rules without
/// the point and `loan_killed_at`), so tier one accepting a body means tier two accepts it.
#[test]
fn tier_one_accepts_only_what_tier_two_accepts() {
    check(Config::cases(400), |t| tiers_case(t, Plant::None));
}

/// Planted in tier two: the second contains rule run backwards (loans flow against a subset).
#[test]
fn tiers_control_tier_two_reversed() {
    control(Config::cases(5000), Plant::None, Plant::TierTwoReversed, "tier one accepted", tiers_case);
}

/// Planted in tier one: contained loans not closed over the subset graph.
#[test]
fn tiers_control_tier_one_unclosed() {
    control(Config::cases(5000), Plant::None, Plant::TierOneUnclosed, "tier one accepted", tiers_case);
}

// ---------------------------------------------------------------- fixtures: the Reference's moves

fn finish(b: FlowBuilder<blaze_own::Alloc<'static>>) -> Flow<blaze_own::Alloc<'static>> {
    match b.finish() {
        Ok(f) => f,
        Err(e) => panic!("{e:?}"),
    }
}

fn kinds(flow: &Flow<blaze_own::Alloc<'static>>) -> Vec<(Stmt, Place, MoveFindingKind)> {
    crate::loans::assert_tiers_equal_for_fixture(flow);
    match check_moves(flow, crate::test_alloc()) {
        Ok(v) => v.iter().map(|f| (f.at.stmt(), f.place, f.kind)).collect(),
        Err(b) => panic!("{b:?}"),
    }
}

/// "After moving out of a place expression that evaluates to a local variable, the location is
/// deinitialized and cannot be read from again until it is reinitialized." `let a = s; let b = s;`
/// is refused at the second move; with `s = new` between, accepted.
#[test]
fn reference_moved_local_until_reinitialized() {
    let mut b = FlowBuilder::new_in(4, 1, crate::test_alloc());
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.assign(Place(2), Operand::Move(Place(1)), S);
    b.assign(Place(3), Operand::Move(Place(1)), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(Stmt(2), Place(1), MoveFindingKind::UseOfMoved)]);
    let mut text = String::new();
    let _ = flow.print(&mut text);
    assert_eq!(text, "bb0:\n  s0 _0 = const\n  s1 _2 = move _1\n  s2 _3 = move _1\n  s3 return\n");

    let mut b = FlowBuilder::new_in(4, 1, crate::test_alloc());
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.assign(Place(2), Operand::Move(Place(1)), S);
    b.assign(Place(1), Operand::Const, S);
    b.assign(Place(3), Operand::Move(Place(1)), S);
    b.ret(S);
    assert_eq!(kinds(&finish(b)), []);
}

/// "Fields of a place expression which can be moved out of and don't implement `Drop`": moving
/// `x.0` leaves `x.1` usable and `x` partly moved; a field of a `Drop` type is refused; "The result
/// of dereferencing an expression with type `Box<T>`" may be moved out of, a reference's may not;
/// assigning into a moved-from local's field is refused.
#[test]
fn reference_fields_boxes_and_borrows() {
    let mut b = FlowBuilder::new_in(6, 3, crate::test_alloc());
    let (x0, x1) = (b.project(Place(1), Proj::Field(0)), b.project(Place(1), Proj::Field(1)));
    let r = b.project(Place(2), Proj::Deref);
    let boxed = b.project(Place(3), Proj::DerefBox);
    let df = b.project_marked(Place(3), Proj::Field(0), true);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.assign(Place(4), Operand::Move(x0), S); // s1: fine
    b.assign(Place(5), Operand::Copy(x1), S); // s2: fine
    b.assign(Place(5), Operand::Move(Place(1)), S); // s3: x partly moved
    b.assign(Place(5), Operand::Move(r), S); // s4: out of a borrow
    b.assign(Place(5), Operand::Move(boxed), S); // s5: out of a box: fine
    b.assign(Place(5), Operand::Move(df), S); // s6: a Drop type's field (disjoint from the box)
    b.assign(x0, Operand::Const, S); // s7: x is moved: assign to a moved part
    b.ret(S);
    let flow = finish(b);
    assert_eq!(
        kinds(&flow),
        [
            (Stmt(3), Place(1), MoveFindingKind::UseOfMoved),
            (Stmt(4), r, MoveFindingKind::MoveOut(MoveOut::Deref)),
            (Stmt(6), df, MoveFindingKind::MoveOut(MoveOut::DropField)),
            (Stmt(7), x0, MoveFindingKind::AssignToMovedPart),
        ]
    );
}

/// Destructors: "If a variable has been partially initialized, only its initialized fields are
/// dropped." Drop elaboration reads the same dataflows: moved on one arm is a flag, a part moved
/// is an open drop.
#[test]
fn drop_kinds_from_the_same_result() {
    let mut b = FlowBuilder::new_in(4, 3, crate::test_alloc());
    let x0 = b.project(Place(2), Proj::Field(0));
    let (b0, b1, b2) = (b.block(), b.block(), b.block());
    b.start(b0);
    b.assign(Place(0), Operand::Const, S);
    b.assign(Place(3), Operand::Move(x0), S);
    b.switch(Place(3), &[b1, b2], S);
    b.start(b1);
    b.assign(Place(3), Operand::Move(Place(1)), S);
    b.goto(b2, S);
    b.start(b2);
    let d = b.stmt(StmtKind::Drop(Place(1)), S);
    let e = b.stmt(StmtKind::Drop(Place(2)), S);
    b.ret(S);
    let flow = finish(b);
    crate::loans::assert_tiers_equal_for_fixture(&flow);
    let st = match inits(&flow, Plant::None, crate::test_alloc()) {
        Ok(st) => st,
        Err(e) => panic!("{e:?}"),
    };
    assert_eq!(drop_kind(&flow, &st, d, Place(1)), DropKind::Flag);
    assert_eq!(drop_kind(&flow, &st, e, Place(2)), DropKind::Open);
}

// ---------------------------------------------------------------- fixtures: RFC 2094's problem cases

fn tiers(flow: &Flow<blaze_own::Alloc<'static>>) -> (TierOne, Vec<BorrowFinding>) {
    let f = match facts(flow, crate::test_alloc()) {
        Ok(f) => f,
        Err(e) => panic!("{e:?}"),
    };
    let one = tier_one(flow, &f, Plant::None, crate::test_alloc());
    let two = tier_two(flow, &f, Plant::None, crate::test_alloc());
    match (one, two) {
        (Ok(one), Ok(two)) => (one, two.iter().copied().collect()),
        (a, b) => panic!("{a:?} {b:?}"),
    }
}

/// RFC 2094, "Problem case #1: references assigned into a variable": `let slice = &mut
/// data[..]; capitalize(slice); data.push('d');`. The slice is dead after `capitalize`, so the
/// two-phase borrow for `push` (RFC 2025) conflicts with no live loan: tier one accepts.
#[test]
fn rfc2094_problem_case_1() {
    // _1 data (arg), _2 slice, _3 the receiver temporary, _4 unit.
    let mut b = FlowBuilder::new_in(5, 1, crate::test_alloc());
    let (os, o2) = (b.origin(false), b.origin(false));
    b.mentions(2, os);
    b.mentions(3, o2);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.borrow(Place(2), BorrowKind::Mut, Place(1), os, S);
    b.call(&[Operand::Move(Place(2))], Place(4), S);
    let push = b.borrow(Place(3), BorrowKind::TwoPhase, Place(1), o2, S);
    b.stmt(StmtKind::Activate(push), S);
    b.call(&[Operand::Move(Place(3)), Operand::Const], Place(4), S);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Accepted, Vec::new()));
}

/// RFC 2094, "Problem case #2: conditional control flow": `match map.get_mut(&key) { Some(v) =>
/// process(v), None => { map.insert(key, v); } }`. The result is dead on the `None` arm: tier one
/// accepts.
#[test]
fn rfc2094_problem_case_2() {
    // _1 map (arg), _2 receiver temp, _3 result, _4 insert's receiver, _5 unit.
    let mut b = FlowBuilder::new_in(6, 1, crate::test_alloc());
    let (o1, or, o2) = (b.origin(false), b.origin(false), b.origin(false));
    b.mentions(2, o1);
    b.mentions(3, or);
    b.mentions(4, o2);
    let (b0, some, none, end) = (b.block(), b.block(), b.block(), b.block());
    b.start(b0);
    b.assign(Place(0), Operand::Const, S);
    b.borrow(Place(2), BorrowKind::Mut, Place(1), o1, S);
    b.call(&[Operand::Move(Place(2))], Place(3), S);
    b.subset(o1, or);
    b.switch(Place(3), &[some, none], S);
    b.start(some);
    b.call(&[Operand::Move(Place(3))], Place(5), S);
    b.goto(end, S);
    b.start(none);
    let ins = b.borrow(Place(4), BorrowKind::TwoPhase, Place(1), o2, S);
    b.stmt(StmtKind::Activate(ins), S);
    b.call(&[Operand::Move(Place(4)), Operand::Const], Place(5), S);
    b.goto(end, S);
    b.start(end);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Accepted, Vec::new()));
}

/// RFC 2094, "Problem case #3: conditional control flow across functions": `get_default` returns
/// `map.get_mut(&key)`'s result on the `Some` arm and inserts on the `None` arm. The loan flows
/// into the placeholder `'m` only on the `Some` arm: tier one (no points) cannot accept; tier two
/// (Polonius, location-sensitive) accepts.
#[test]
fn rfc2094_problem_case_3() {
    // _0 the returned &'m mut V, _1 map: &'m mut HashMap (arg), _2 temp, _3 result,
    // _4 insert's receiver, _5 unit, _6 the second lookup's receiver.
    let mut b = FlowBuilder::new_in(7, 1, crate::test_alloc());
    let om = b.origin(true);
    let (o1, or, o2, o3) = (b.origin(false), b.origin(false), b.origin(false), b.origin(false));
    b.mentions(0, om);
    b.mentions(1, om);
    b.mentions(2, o1);
    b.mentions(3, or);
    b.mentions(4, o2);
    b.mentions(6, o3);
    let star = b.project(Place(1), Proj::Deref);
    let (b0, some, none, end) = (b.block(), b.block(), b.block(), b.block());
    b.start(b0);
    b.borrow(Place(2), BorrowKind::Mut, star, o1, S);
    b.subset(om, o1);
    b.call(&[Operand::Move(Place(2))], Place(3), S);
    b.subset(o1, or);
    b.switch(Place(3), &[some, none], S);
    b.start(some);
    b.assign(Place(0), Operand::Move(Place(3)), S);
    b.subset(or, om);
    b.goto(end, S);
    b.start(none);
    let ins = b.borrow(Place(4), BorrowKind::TwoPhase, star, o2, S);
    b.stmt(StmtKind::Activate(ins), S);
    b.call(&[Operand::Move(Place(4)), Operand::Const], Place(5), S);
    b.borrow(Place(6), BorrowKind::Mut, star, o3, S);
    b.call(&[Operand::Move(Place(6))], Place(0), S);
    b.subset(o3, om);
    b.goto(end, S);
    b.start(end);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Refused, Vec::new()));
}

/// RFC 2094, "Problem case #4: mutating &mut references": "The current borrow checker forbids
/// reassigning an `&mut` variable `x` when the referent (`*x`) has been borrowed." In `to_refs`,
/// `list = n` kills the loans of `(*list).value` and `(*list).next` (Polonius `loan_killed_at`:
/// "a prefix of the path borrowed in loan is assigned"). Tier one ignores kills and cannot
/// accept; tier two accepts.
#[test]
fn rfc2094_problem_case_4() {
    // _0 result: Vec<&'a mut T>, _1 list (arg), _2 &mut value temp, _3 &mut next temp,
    // _4 n: Option<&mut List>, _5 unit.
    let mut b = FlowBuilder::new_in(6, 1, crate::test_alloc());
    let oa = b.origin(true);
    let (ol, o1, o2, on) = (b.origin(false), b.origin(false), b.origin(false), b.origin(false));
    b.mentions(0, oa);
    b.mentions(1, ol);
    b.mentions(2, o1);
    b.mentions(3, o2);
    b.mentions(4, on);
    let star = b.project(Place(1), Proj::Deref);
    let (value, next) = (b.project(star, Proj::Field(0)), b.project(star, Proj::Field(1)));
    let (b0, head, step, out) = (b.block(), b.block(), b.block(), b.block());
    b.start(b0);
    b.assign(Place(0), Operand::Const, S);
    b.goto(head, S);
    b.start(head);
    b.borrow(Place(2), BorrowKind::Mut, value, o1, S);
    b.subset(ol, o1);
    b.call(&[Operand::Move(Place(2))], Place(5), S);
    b.subset(o1, oa);
    b.borrow(Place(3), BorrowKind::Mut, next, o2, S);
    b.subset(ol, o2);
    b.call(&[Operand::Move(Place(3))], Place(4), S);
    b.subset(o2, on);
    b.switch(Place(4), &[step, out], S);
    b.start(step);
    b.assign(Place(1), Operand::Move(Place(4)), S);
    b.subset(on, ol);
    b.goto(head, S);
    b.start(out);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Refused, Vec::new()));
}

/// RFC 2094's error condition (Polonius: "It is an error to invalidate a loan that is live at a
/// given point"): `let r = &mut x; let s = &x; use(r);` is refused by both tiers, the finding
/// naming the mutable loan at the shared borrow.
#[test]
fn live_mutable_loan_then_shared_borrow_is_refused() {
    let mut b = FlowBuilder::new_in(5, 1, crate::test_alloc());
    let (or, os) = (b.origin(false), b.origin(false));
    b.mentions(2, or);
    b.mentions(3, os);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    let l = b.borrow(Place(2), BorrowKind::Mut, Place(1), or, S);
    b.borrow(Place(3), BorrowKind::Shared, Place(1), os, S);
    b.call(&[Operand::Move(Place(2))], Place(4), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(
        tiers(&flow),
        (TierOne::Refused, std::vec![BorrowFinding::Invalidated { at: Point::start(Stmt(2)), loan: l, span: S, returned: false }])
    );
    match check_body(&flow, crate::test_alloc()) {
        Ok(r) => {
            assert!(r.proof.is_none() && r.borrows.len() == 1);
            // The finding's three parts: the mutable borrow of `_1` at s1, the conflict at s2,
            // and the call at s3 reading `_2` (the reference holding the loan) that keeps it live.
            assert_eq!(
                r.loan_parts.as_slice(),
                &[LoanParts {
                    at: Point::start(Stmt(2)),
                    loan: l,
                    place: Place(1),
                    issued: S,
                    kept: Kept::Use { stmt: Stmt(3), local: Local(2), span: S },
                }]
            );
        }
        Err(e) => panic!("{e:?}"),
    }
}

/// The later use is the nearest along the flow, not the first in the statement array, and a
/// redefinition of the holding local ends the search along its path: `r = &mut x` (s1),
/// `s = &x` (s2, the conflict), then `switch` to bb1 (`r = const; ret`, the redefinition
/// first) or bb2 (`use(r); ret`). Only bb2's call keeps the loan live: the part names it,
/// though bb1's statements come first in the array. CONTROL (rule 23): with bb2's call reading
/// a local the loan never reaches, no finding is made and no part is filed.
#[test]
fn the_later_use_is_the_one_that_keeps_the_loan_live() {
    for control in [false, true] {
        // _0 return, _1 x, _2 r, _3 s, _4 a call's result, _5 an unrelated reference.
        let mut b = FlowBuilder::new_in(6, 1, crate::test_alloc());
        let (or, os, ou) = (b.origin(false), b.origin(false), b.origin(false));
        b.mentions(2, or);
        b.mentions(3, os);
        b.mentions(5, ou);
        let (bb0, bb1, bb2) = (b.block(), b.block(), b.block());
        b.start(bb0);
        b.assign(Place(0), Operand::Const, S);
        let l = b.borrow(Place(2), BorrowKind::Mut, Place(1), or, S);
        b.borrow(Place(3), BorrowKind::Shared, Place(1), os, S);
        b.switch(Place(0), &[bb1, bb2], S);
        b.start(bb1);
        b.assign(Place(2), Operand::Const, S);
        b.ret(S);
        b.start(bb2);
        let read = if control { Place(5) } else { Place(2) };
        let used = b.call(&[Operand::Copy(read)], Place(4), S);
        b.ret(S);
        let flow = finish(b);
        let r = match check_body(&flow, crate::test_alloc()) {
            Ok(r) => r,
            Err(e) => panic!("{e:?}"),
        };
        if control {
            assert!(r.borrows.is_empty() && r.loan_parts.is_empty(), "control: {:?} {:?}", r.borrows, r.loan_parts);
            continue;
        }
        assert_eq!(
            r.loan_parts.as_slice(),
            &[LoanParts {
                at: Point::start(Stmt(2)),
                loan: l,
                place: Place(1),
                issued: S,
                kept: Kept::Use { stmt: used, local: Local(2), span: S },
            }]
        );
    }
}

/// The loans invalidated in `flow`, both tiers checked equal first.
fn invalidated(flow: &Flow<blaze_own::Alloc<'static>>) -> Vec<(Stmt, crate::flow::Loan)> {
    let (_, two) = tiers(flow);
    two.iter()
        .filter_map(|f| match *f {
            BorrowFinding::Invalidated { at, loan, .. } => Some((at.stmt(), loan)),
            BorrowFinding::UnprovenOutlives { .. } => None,
        })
        .collect()
}

/// `a = const; r = &a; dead a; mention *r` (`deref`) or `mention r`: the Reference, "Wildcard
/// pattern" (`let _ = *r;`, `let _ = r;`) with `r` dangling. _1 a, _2 r.
fn mention_flow(deref: bool) -> (Flow<blaze_own::Alloc<'static>>, crate::flow::Loan) {
    let mut b = FlowBuilder::new_in(3, 0, crate::test_alloc());
    let o = b.origin(false);
    b.mentions(2, o);
    let star = b.project(Place(2), Proj::Deref);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.stmt(StmtKind::StorageLive(Local(1)), S);
    b.assign(Place(1), Operand::Const, S);
    let l = b.borrow(Place(2), BorrowKind::Shared, Place(1), o, S);
    b.stmt(StmtKind::StorageDead(Local(1)), S);
    b.mention(if deref { star } else { Place(2) }, S);
    b.ret(S);
    (finish(b), l)
}

/// A mention through a `Deref` is a use of its local (`StmtKind::Mention`): `let _ = *r;` keeps
/// `r`, so `a`'s loan, live at `dead a`: the loan is invalidated there (E0597). Naming `r` reads
/// nothing through it: `let _ = r;` keeps nothing live, no finding. The pair is the control:
/// the same flow, the `Deref` removed, and the finding goes (rule 23).
#[test]
fn a_mention_through_a_deref_keeps_the_reference_live() {
    let (flow, l) = mention_flow(true);
    let mut text = String::new();
    let _ = flow.print(&mut text);
    assert!(text.contains("mention "), "printed: {text}");
    assert_eq!(invalidated(&flow), [(Stmt(4), l)], "{text}");
    let (flow, _) = mention_flow(false);
    assert_eq!(invalidated(&flow), [], "a mention of the reference itself");
}

/// `x = const; m = &mut x; (mention x | _0 = copy x); *m = const`. _1 x, _2 m.
fn mention_under_mut_flow(read: bool) -> (Flow<blaze_own::Alloc<'static>>, crate::flow::Loan) {
    let mut b = FlowBuilder::new_in(3, 0, crate::test_alloc());
    let o = b.origin(false);
    b.mentions(2, o);
    let star = b.project(Place(2), Proj::Deref);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(1), Operand::Const, S);
    let l = b.borrow(Place(2), BorrowKind::Mut, Place(1), o, S);
    if read {
        b.assign(Place(0), Operand::Copy(Place(1)), S);
    } else {
        b.mention(Place(1), S);
        b.assign(Place(0), Operand::Const, S);
    }
    b.assign(star, Operand::Const, S);
    b.ret(S);
    (finish(b), l)
}

/// A mention is no access: `let m = &mut x; let _ = x; *m = 1;` invalidates nothing (the
/// Reference, "Wildcard pattern": it "does not copy, move or borrow the value it matches").
/// Control: the same flow with the mention a read (`_0 = copy x`) is the conflict (E0503).
#[test]
fn a_mention_conflicts_with_no_loan() {
    let (flow, _) = mention_under_mut_flow(false);
    assert_eq!(invalidated(&flow), [], "a mention under a live `&mut`");
    match check_moves(&flow, crate::test_alloc()) {
        Ok(v) => assert!(v.is_empty(), "a mention moves nothing: {v:?}"),
        Err(b) => panic!("{b:?}"),
    }
    let (flow, l) = mention_under_mut_flow(true);
    assert_eq!(invalidated(&flow), [(Stmt(2), l)], "CONTROL: a read under a live `&mut`");
}

// ---------------------------------------------------------------- fixtures: the signature's origins
//
// A signature's lifetimes are placeholders (flow.md section 3), live at every point, and the
// relations the signature states among them (`'b: 'a` written, or implied by a well-formed
// argument type) are the `known` table. The body is right when every `subset` it derives between
// two placeholders is in that table's closure (Polonius `subset_errors`), and when no loan of a
// local reaches a placeholder (the loan is live at the local's `StorageDead`). The source of the
// rule is the design (RFC 2094, "Named lifetimes" and Polonius' `known_placeholder_subset`): the
// Reference's "Lifetime elision" and "Lifetime bounds" say only what the signature means.

fn tiers_with(flow: &Flow<blaze_own::Alloc<'static>>, plant: Plant) -> (TierOne, Vec<BorrowFinding>) {
    let f = match facts(flow, crate::test_alloc()) {
        Ok(f) => f,
        Err(e) => panic!("{e:?}"),
    };
    let one = tier_one(flow, &f, plant, crate::test_alloc());
    let two = tier_two(flow, &f, plant, crate::test_alloc());
    match (one, two) {
        (Ok(one), Ok(two)) => (one, two.iter().copied().collect()),
        (a, b) => panic!("{a:?} {b:?}"),
    }
}

/// The one finding is `from` flowing into `into` without the signature saying `from: into`.
fn unproven(found: &(TierOne, Vec<BorrowFinding>), from: Origin, into: Origin) -> bool {
    found.0 == TierOne::Refused
        && matches!(found.1[..], [BorrowFinding::UnprovenOutlives { from: f, into: i, .. }] if f == from && i == into)
}

/// `fn first<'a>(x: &'a (u8, u8)) -> &'a u8 { &x.0 }`. Right: the reborrow `&(*x).0` lives no
/// longer than `'a` (RFC 2094, "Reborrow constraints": `'a: 'r`), and the result goes back into
/// `'a` itself, so no two distinct placeholders are related. Accepted by tier one.
#[test]
fn signature_returns_a_field_of_its_argument() {
    // _0 the returned &'a u8, _1 x: &'a (u8, u8), _2 the reborrow.
    let mut b = FlowBuilder::new_in(3, 1, crate::test_alloc());
    let oa = b.origin(true);
    let or = b.origin(false);
    b.mentions(0, oa);
    b.mentions(1, oa);
    b.mentions(2, or);
    let star = b.project(Place(1), Proj::Deref);
    let field = b.project(star, Proj::Field(0));
    let bb = b.block();
    b.start(bb);
    b.borrow(Place(2), BorrowKind::Shared, field, or, S);
    b.subset(oa, or);
    b.assign(Place(0), Operand::Move(Place(2)), S);
    b.subset(or, oa);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Accepted, Vec::new()));
}

/// `fn pick<'a, 'b>(x: &'a u8, y: &'b u8) -> &'a u8 { y }`: the flow, with `'a` and `'b`.
fn pick_flow() -> (Flow<blaze_own::Alloc<'static>>, Origin, Origin) {
    // _0 the returned &'a u8, _1 x: &'a u8, _2 y: &'b u8.
    let mut b = FlowBuilder::new_in(3, 2, crate::test_alloc());
    let (oa, ob) = (b.origin(true), b.origin(true));
    b.mentions(0, oa);
    b.mentions(1, oa);
    b.mentions(2, ob);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Copy(Place(2)), S);
    b.subset(ob, oa);
    b.ret(S);
    (finish(b), oa, ob)
}

/// `pick` is wrong: the signature states no relation between `'a` and `'b`, and the body needs
/// `'b: 'a` (rustc's E0621 family: "lifetime may not live long enough"). Both tiers refuse, and
/// the finding names the two lifetimes: from `'b` into `'a`.
#[test]
fn signature_refuses_the_other_arguments_lifetime() {
    let (flow, oa, ob) = pick_flow();
    let found = tiers(&flow);
    assert!(unproven(&found, ob, oa), "{found:?}");
    match check_body(&flow, crate::test_alloc()) {
        Ok(r) => assert!(r.proof.is_none()),
        Err(e) => panic!("{e:?}"),
    }
}

/// `fn f(x: &u8) -> &u8 { x }`. The Reference, "Lifetime elision": "If there is exactly one
/// lifetime used in the parameters (elided or not), that lifetime is assigned to all elided
/// output lifetimes." So the output's origin is the input's: one placeholder. Accepted.
#[test]
fn signature_elided_output_takes_the_one_input() {
    let mut b = FlowBuilder::new_in(2, 1, crate::test_alloc());
    let o = b.origin(true);
    b.mentions(0, o);
    b.mentions(1, o);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Copy(Place(1)), S);
    b.subset(o, o);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Accepted, Vec::new()));
}

/// `fn g<'a, 'b: 'a>(x: &'b u8) -> &'a u8 { x }`: the flow, with `'a` and `'b`.
fn declared_bound_flow() -> (Flow<blaze_own::Alloc<'static>>, Origin, Origin) {
    let mut b = FlowBuilder::new_in(2, 1, crate::test_alloc());
    let (oa, ob) = (b.origin(true), b.origin(true));
    b.mentions(0, oa);
    b.mentions(1, ob);
    // The Reference, "Lifetime bounds": "`'a: 'b` is usually read as 'a outlives 'b".
    b.known(ob, oa);
    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Copy(Place(1)), S);
    b.subset(ob, oa);
    b.ret(S);
    (finish(b), oa, ob)
}

/// `g` is right by the bound it declares. Accepted by tier one.
#[test]
fn signature_declared_bound_is_known() {
    assert_eq!(tiers(&declared_bound_flow().0), (TierOne::Accepted, Vec::new()));
}

/// `fn name(&self) -> &Name { &self.name }`. The Reference, "Lifetime elision": "If the receiver
/// has type `&Self` or `&mut Self`, then the lifetime of that reference to `Self` is assigned to
/// all elided output lifetime parameters." One placeholder; the reborrow of the field goes back
/// into it. Accepted.
#[test]
fn signature_method_returns_a_borrow_of_self() {
    // _0 the returned &'s Name, _1 self: &'s Self, _2 other: &'o u8 (unused), _3 the reborrow.
    let mut b = FlowBuilder::new_in(4, 2, crate::test_alloc());
    let (os, oo) = (b.origin(true), b.origin(true));
    let or = b.origin(false);
    b.mentions(0, os);
    b.mentions(1, os);
    b.mentions(2, oo);
    b.mentions(3, or);
    let star = b.project(Place(1), Proj::Deref);
    let name = b.project(star, Proj::Field(1));
    let bb = b.block();
    b.start(bb);
    b.borrow(Place(3), BorrowKind::Shared, name, or, S);
    b.subset(os, or);
    b.assign(Place(0), Operand::Move(Place(3)), S);
    b.subset(or, os);
    b.ret(S);
    assert_eq!(tiers(&finish(b)), (TierOne::Accepted, Vec::new()));
}

/// `fn f<'a>() -> &'a u8 { let v = 0; &v }` is wrong, the classic (rustc's E0515, "cannot return
/// reference to local variable"): the loan of `v` is in `'a`, a placeholder, live at every point,
/// when `v`'s storage dies. Both tiers refuse; the finding names the loan at the `StorageDead`,
/// held by the return place's origin (`returned`: E0515's case, not E0597's).
#[test]
fn signature_refuses_a_reference_to_a_local() {
    // _0 the returned &'a u8, _1 v, _2 the borrow.
    let mut b = FlowBuilder::new_in(3, 0, crate::test_alloc());
    let oa = b.origin(true);
    let or = b.origin(false);
    b.mentions(0, oa);
    b.mentions(2, or);
    let bb = b.block();
    b.start(bb);
    b.stmt(StmtKind::StorageLive(Local(1)), S);
    b.assign(Place(1), Operand::Const, S);
    let l = b.borrow(Place(2), BorrowKind::Shared, Place(1), or, S);
    b.assign(Place(0), Operand::Move(Place(2)), S);
    b.subset(or, oa);
    b.stmt(StmtKind::StorageDead(Local(1)), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(
        tiers(&flow),
        (TierOne::Refused, std::vec![BorrowFinding::Invalidated { at: Point::start(Stmt(4)), loan: l, span: S, returned: true }])
    );
}

/// `fn h<'a>(x: &'a mut (u8, u8)) -> &'a mut u8 { &mut x.0 }`. Right: a mutable reborrow through
/// a `&'a mut` may live as long as `'a` (RFC 2094, "Reborrow constraints": the supporting prefix
/// `*x` adds `'a: 'r`), and nothing uses `x` again. Accepted, by tier two: tier one has no
/// points, so the loan, in `'a` and so live everywhere, looks live at the very borrow that
/// issues it, a deep write of its own place. Tier one may not excuse a loan's own statement (in
/// a loop the earlier iteration's loan is really live there), so this is tier two's to accept.
#[test]
fn signature_returns_a_reborrow_through_a_mutable_reference() {
    let mut b = FlowBuilder::new_in(3, 1, crate::test_alloc());
    let oa = b.origin(true);
    let or = b.origin(false);
    b.mentions(0, oa);
    b.mentions(1, oa);
    b.mentions(2, or);
    let star = b.project(Place(1), Proj::Deref);
    let field = b.project(star, Proj::Field(0));
    let bb = b.block();
    b.start(bb);
    b.borrow(Place(2), BorrowKind::Mut, field, or, S);
    b.subset(oa, or);
    b.assign(Place(0), Operand::Move(Place(2)), S);
    b.subset(or, oa);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(tiers(&flow), (TierOne::Refused, Vec::new()));
    match check_body(&flow, crate::test_alloc()) {
        Ok(r) => assert_eq!(r.proof.map(|p| p.tier()), Some(2)),
        Err(e) => panic!("{e:?}"),
    }
}

/// `fn inner<'a, 'b>(x: &'a &'b u8) -> &'a u8 { *x }` (`wrong` false) and its nearest wrong
/// program `fn bad<'a, 'b>(x: &'a &'b u8, y: &'a u8) -> &'b u8 { y }` (`wrong` true). The type
/// `&'a &'b u8` is well formed only when `'b: 'a` (the Reference, "Lifetime bounds": "`&'a T`
/// requires `T: 'a`", an implied bound of the signature), so `'b: 'a` is known and `'a: 'b` is not.
fn implied_bound_flow(wrong: bool) -> (Flow<blaze_own::Alloc<'static>>, Origin, Origin) {
    // _0 the result, _1 x: &'a &'b u8, _2 y: &'a u8.
    let mut b = FlowBuilder::new_in(3, 2, crate::test_alloc());
    let (oa, ob) = (b.origin(true), b.origin(true));
    b.mentions(0, if wrong { ob } else { oa });
    b.mentions(1, oa);
    b.mentions(1, ob);
    b.mentions(2, oa);
    b.known(ob, oa);
    let star = b.project(Place(1), Proj::Deref);
    let bb = b.block();
    b.start(bb);
    if wrong {
        b.assign(Place(0), Operand::Copy(Place(2)), S);
        b.subset(oa, ob);
    } else {
        b.assign(Place(0), Operand::Copy(star), S);
        b.subset(ob, oa);
    }
    b.ret(S);
    (finish(b), oa, ob)
}

/// `inner` is right by the implied bound; `bad` needs the bound's reverse and is refused, the
/// finding naming `'a` flowing into `'b`.
#[test]
fn signature_implied_bound_of_a_nested_reference() {
    assert_eq!(tiers(&implied_bound_flow(false).0), (TierOne::Accepted, Vec::new()));
    let (flow, oa, ob) = implied_bound_flow(true);
    let found = tiers(&flow);
    assert!(unproven(&found, oa, ob), "{found:?}");
}

/// Control: with the signature's relations ignored (`Plant::KnownIgnored`) the two programs that
/// are right only by a known relation (the declared bound, the implied bound) are refused: the
/// accept fixtures above rest on the `known` table and nothing else.
#[test]
fn signature_control_relations_ignored() {
    let (flow, oa, ob) = declared_bound_flow();
    let found = tiers_with(&flow, Plant::KnownIgnored);
    assert!(unproven(&found, ob, oa), "{found:?}");
    let (flow, oa, ob) = implied_bound_flow(false);
    let found = tiers_with(&flow, Plant::KnownIgnored);
    assert!(unproven(&found, ob, oa), "{found:?}");
}

/// Control: with a relation the signature does not state taken as known (`Plant::AllKnown`),
/// `pick` and `bad` wrongly pass both tiers: the refuse fixtures above rest on the table being
/// exactly the signature's.
#[test]
fn signature_control_missing_relation_taken_as_known() {
    assert_eq!(tiers_with(&pick_flow().0, Plant::AllKnown), (TierOne::Accepted, Vec::new()));
    assert_eq!(tiers_with(&implied_bound_flow(true).0, Plant::AllKnown), (TierOne::Accepted, Vec::new()));
}

// ---------------------------------------------------------------- builder, equivalence & stress

#[test]
fn flow_builder_interning_and_mentions_sorting() {
    use crate::flow::PlaceMark;

    let mut b = FlowBuilder::new_in(4, 2, crate::test_alloc());
    let extra = b.add_local();
    assert_eq!(extra, Local(4));
    let p_extra = b.local(4);

    // Wide children + deep nesting + repeated lookups keep first id and mark.
    let f0 = b.project_in(Place(1), Proj::Field(0), PlaceMark::DropField);
    let f1 = b.project_in(Place(1), Proj::Field(1), PlaceMark::SliceElement);
    let f2 = b.project_in(Place(1), Proj::Field(2), PlaceMark::None);
    let f0_sub = b.project_in(f0, Proj::Field(0), PlaceMark::None);
    let e0 = b.project_in(p_extra, Proj::Index, PlaceMark::SliceElement);

    assert_eq!(b.project_in(Place(1), Proj::Field(0), PlaceMark::None), f0);
    assert_eq!(b.project_in(Place(1), Proj::Field(1), PlaceMark::DropField), f1);
    assert_eq!(b.project_in(Place(1), Proj::Field(2), PlaceMark::None), f2);
    assert_eq!(b.project_in(f0, Proj::Field(0), PlaceMark::DropField), f0_sub);
    assert_eq!(b.project_in(p_extra, Proj::Index, PlaceMark::None), e0);

    let o0 = b.origin(false);
    let o1 = b.origin(false);
    let o2 = b.origin(true);
    // Out-of-order + consecutive and non-consecutive duplicates.
    b.mentions(3, o2);
    b.mentions(3, o2);
    b.mentions(1, o1);
    b.mentions(1, o0);
    b.mentions(3, o0);
    b.mentions(1, o1);
    b.mentions(4, o2);

    let bb = b.block();
    b.start(bb);
    b.assign(Place(0), Operand::Const, S);
    b.ret(S);
    let flow = finish(b);

    assert!(flow.place(f0).of_drop_type && !flow.place(f0).of_slice);
    assert!(flow.place(f1).of_slice && !flow.place(f1).of_drop_type);
    assert!(flow.place(e0).of_slice && !flow.place(e0).of_drop_type);
    assert_eq!(
        flow.local_origins.as_slice(),
        &[(Local(1), o0), (Local(1), o1), (Local(3), o0), (Local(3), o2), (Local(4), o2)]
    );
}

#[test]
fn placeholder_transitive_known_and_unproven_tier_one() {
    // Three placeholders 'a, 'b, 'c with transitive known 'a: 'b and 'b: 'c (through a chain).
    let build = |add_unproven: bool| -> (Flow<blaze_own::Alloc<'static>>, Origin, Origin) {
        let mut b = FlowBuilder::new_in(4, 3, crate::test_alloc());
        let oa = b.origin(true);
        let ob = b.origin(true);
        let oc = b.origin(true);
        let mid1 = b.origin(false);
        let mid2 = b.origin(false);
        b.known(oa, ob);
        b.known(ob, oc);
        b.mentions(0, oc);
        b.mentions(1, oa);
        b.mentions(2, ob);
        b.mentions(3, oc);
        let bb = b.block();
        b.start(bb);
        b.assign(Place(0), Operand::Copy(Place(1)), S);
        // Transitive subset path oa -> mid1 -> mid2 -> oc is proven by oa: ob: oc.
        b.subset(oa, mid1);
        b.subset(mid1, mid2);
        b.subset(mid2, oc);
        if add_unproven {
            // Unproven reverse path oc -> mid1 -> oa.
            b.subset(oc, mid1);
            b.subset(mid1, oa);
        }
        b.ret(S);
        (finish(b), oc, oa)
    };

    let (ok_flow, _, _) = build(false);
    assert_eq!(tiers(&ok_flow), (TierOne::Accepted, Vec::new()));
    let (ignored_one, ignored_two) = tiers_with(&ok_flow, Plant::KnownIgnored);
    assert_eq!(ignored_one, TierOne::Refused);
    assert!(!ignored_two.is_empty());

    let (bad_flow, oc, oa) = build(true);
    let (bad_one, bad_two) = tiers(&bad_flow);
    assert_eq!(bad_one, TierOne::Refused);
    assert!(
        bad_two.iter().any(|f| matches!(*f, BorrowFinding::UnprovenOutlives { from, into, .. } if from == oc && into == oa)),
        "expected UnprovenOutlives({oc} -> {oa}), got {bad_two:?}"
    );
    assert_eq!(tiers_with(&bad_flow, Plant::AllKnown), (TierOne::Accepted, Vec::new()));
}

/// Stress & equivalence test: exercises large place trees (`FlowBuilder::project_in`,
/// `PlaceSubtrees`), out-of-order `mentions`, multi-block diamonds + loops (`moves::inits`,
/// `loans::facts` liveness & activation), and `loans::tier_one` (CSR `close`, `loans_by_local`,
/// transposed `contains_t`, and guarded placeholder DFS).
#[test]
fn large_flow_stress_and_equivalence() {
    use std::time::Instant;

    let t0 = Instant::now();
    // Build a flow with 600 locals, ~2400 places, 600 origins, 400 loans, ~2500 statements across
    // 200 blocks (diamonds + a loop back-edge + drops + two-phase borrows).
    let n_groups: u32 = 200;
    let locals: u32 = 1 + n_groups * 3; // _0 return, plus (val, ref_tmp, scratch) per group
    let args: u32 = n_groups; // _1..=n_groups are args
    let mut b = FlowBuilder::new_in(locals, args, crate::test_alloc());

    // Project 3 nested levels on every group's value local (200 * 9 = 1800 extra places),
    // and re-project every field once to exercise interning hits.
    let mut f0 = Vec::with_capacity(crate::wide(n_groups));
    let mut f1 = Vec::with_capacity(crate::wide(n_groups));
    let mut f0_0 = Vec::with_capacity(crate::wide(n_groups));
    for g in 0..n_groups {
        let base = Place(1 + g);
        let p0 = b.project(base, Proj::Field(0));
        let p1 = b.project(base, Proj::Field(1));
        let p2 = b.project(base, Proj::Field(2));
        let p00 = b.project(p0, Proj::Field(0));
        let p01 = b.project(p0, Proj::Field(1));
        let _p10 = b.project(p1, Proj::Field(0));
        let _p11 = b.project(p1, Proj::Field(1));
        let _p20 = b.project(p2, Proj::Field(0));
        let _p000 = b.project(p00, Proj::Field(0));
        // Re-lookup existing children: must return exact same ids.
        assert_eq!(b.project(base, Proj::Field(0)), p0);
        assert_eq!(b.project(base, Proj::Field(1)), p1);
        assert_eq!(b.project(p0, Proj::Field(0)), p00);
        assert_eq!(b.project(p0, Proj::Field(1)), p01);
        f0.push(p0);
        f1.push(p1);
        f0_0.push(p00);
    }

    // Create 600 origins (including 2 placeholders with a known bound and a bridge) and out-of-order mentions.
    let ph_a = b.origin(true);
    let ph_b = b.origin(true);
    let ph_bridge = b.origin(false);
    b.known(ph_a, ph_b);
    let mut origins = Vec::with_capacity(crate::wide(n_groups * 3));
    for _ in 0..(n_groups * 3) {
        origins.push(b.origin(false));
    }
    for g in (0..n_groups).rev() {
        let ref_local = 1 + n_groups + g;
        let scratch_local = 1 + 2 * n_groups + g;
        b.mentions(ref_local, origins[crate::wide(g * 3)]);
        b.mentions(scratch_local, origins[crate::wide(g * 3 + 1)]);
        b.mentions(ref_local, origins[crate::wide(g * 3)]); // duplicate
    }
    b.mentions(0, ph_b);

    // Reserve blocks: entry + 200 diamond/chain groups (2 blocks each) + exit.
    let entry = b.block();
    let mut left_bbs = Vec::with_capacity(crate::wide(n_groups));
    let mut join_bbs = Vec::with_capacity(crate::wide(n_groups));
    for _ in 0..n_groups {
        left_bbs.push(b.block());
        join_bbs.push(b.block());
    }
    let exit_bb = b.block();

    b.start(entry);
    b.assign(Place(0), Operand::Const, S);
    b.subset(ph_a, ph_bridge);
    b.subset(ph_bridge, ph_b);
    b.goto(join_bbs[0], S);

    let mut drop_stmts = Vec::with_capacity(crate::wide(n_groups));
    for g in 0..crate::wide(n_groups) {
        let val = Place(1 + crate::low32(g));
        let ref_p = Place(1 + n_groups + crate::low32(g));
        let scr_p = Place(1 + 2 * n_groups + crate::low32(g));
        let o0 = origins[g * 3];
        let o1 = origins[g * 3 + 1];
        let o2 = origins[g * 3 + 2];

        b.start(join_bbs[g]);
        // Shared borrow -> subset -> call into scr_p -> call consumes scr_p (both dead afterwards).
        b.borrow(ref_p, BorrowKind::Shared, f0[g], o0, S);
        b.subset(o0, o1);
        b.call(&[Operand::Move(ref_p)], scr_p, S);
        b.call(&[Operand::Move(scr_p)], Place(0), S);
        // Two-phase borrow -> activate -> call consumes ref_p (dead afterwards).
        let tp = b.borrow(ref_p, BorrowKind::TwoPhase, f1[g], o2, S);
        b.stmt(StmtKind::Activate(tp), S);
        b.call(&[Operand::Move(ref_p)], Place(0), S);
        // Move f0_0 on all paths, then drop val (DropKind::Open) and branch to left_bbs[g] or next.
        b.assign(Place(0), Operand::Move(f0_0[g]), S);
        let drop_s = b.stmt(StmtKind::Drop(val), S);
        drop_stmts.push((drop_s, val));
        let next = if g + 1 < crate::wide(n_groups) { join_bbs[g + 1] } else { exit_bb };
        b.switch(Place(0), &[left_bbs[g], next], S);

        b.start(left_bbs[g]);
        // Re-init val and jump to next (or back-edge on g == 10 to exercise loop convergence).
        b.assign(val, Operand::Const, S);
        let target = if g == 10 { join_bbs[10] } else { next };
        b.goto(target, S);
    }

    b.start(exit_bb);
    b.ret(S);

    let flow = finish(b);
    assert!(flow.places.len() >= 2400);
    assert!(flow.stmts.len() >= 2000);
    assert_eq!(flow.loans.len(), crate::wide(n_groups * 2));

    let rec = must_ok(check_body(&flow, crate::test_alloc()), "large stress flow converges");
    assert!(rec.moves.is_empty(), "expected no move findings, got {:?}", &rec.moves[..rec.moves.len().min(5)]);
    assert!(rec.borrows.is_empty(), "expected no borrow findings, got {:?}", &rec.borrows[..rec.borrows.len().min(5)]);
    assert_eq!(rec.proof.map(|p| p.tier()), Some(1), "clean large flow should be accepted by tier one");

    // Verify drop_kind & drop_may_run match brute-force `is_prefix` check stepped from block entry on all 200 drops.
    let st = must_ok(inits(&flow, Plant::None, crate::test_alloc()), "inits converges");
    assert_eq!(st.reached.len(), flow.blocks.len());
    let w = crate::bits::words_for(flow.places.len());
    let mut cur_init = std::vec![0u64; w];
    let mut cur_uninit = std::vec![0u64; w];
    for &(s, p) in &drop_stmts {
        let blk = flow.stmt_block[s.index()];
        let b = blk.index();
        let range = flow.blocks[b];
        st.copy_block_entry(&flow, blk, &mut cur_init, &mut cur_uninit);
        if st.reached[b] {
            for t in range.start..s.0 {
                crate::moves::transfer(&flow, Stmt(t), &mut cur_init, &mut cur_uninit);
            }
        }
        let got_kind = drop_kind(&flow, &st, s, p);
        let got_may_run = st.drop_may_run(&flow, s, p);
        let brute_may_run = st.reached[b]
            && (0..flow.places.len()).any(|q| flow.is_prefix(p, Place(crate::low32(q))) && crate::bits::test(&cur_init, q));
        let brute_part_moved = (0..flow.places.len()).any(|q| {
            let q = Place(crate::low32(q));
            q != p && flow.is_prefix(p, q) && crate::bits::test(&cur_uninit, q.index())
        });
        let brute_kind = if !st.reached[b] {
            DropKind::Nothing
        } else {
            match (crate::bits::test(&cur_init, p.index()), crate::bits::test(&cur_uninit, p.index())) {
                (false, _) => DropKind::Nothing,
                (true, true) => DropKind::Flag,
                (true, false) if brute_part_moved => DropKind::Open,
                (true, false) => DropKind::Static,
            }
        };
        assert_eq!(got_may_run, brute_may_run);
        assert_eq!(got_kind, brute_kind);
    }
    let elapsed = t0.elapsed();
    std::println!(
        "large_flow_stress: places={} stmts={} loans={} origins={} elapsed={elapsed:?}",
        flow.places.len(),
        flow.stmts.len(),
        flow.loans.len(),
        flow.origins,
    );
}

/// Dropping a non-`Drop` wrapper (`Slot<&'a T>`) does NOT conflict with a live borrow behind
/// `Proj::Deref` (`&*slot.0`) when no intervening ancestor implements `Drop`.
/// NEGATIVE CONTROL (rule 23): when the wrapper implements `Drop` (`of_drop_type = true` on
/// `slot.0`), dropping `slot` DOES conflict with the live borrow behind `Deref` (`Invalidated`).
#[test]
fn a_drop_of_a_non_drop_wrapper_does_not_conflict_behind_deref() {
    let build = |of_drop_type: bool| {
        // _0 return, _1 wrapper `slot`, _2 borrowed ref `r`
        let mut b = FlowBuilder::new_in(3, 1, crate::test_alloc());
        let bb0 = b.block();
        b.start(bb0);
        let slot = Place(1);
        let r = Place(2);
        let o_ref = b.origin(false);
        b.mentions(2, o_ref);
        let field0 = b.project_marked(slot, Proj::Field(0), of_drop_type);
        let deref0 = b.project(field0, Proj::Deref);
        // r = &(*slot.0)
        let _loan = b.borrow(r, BorrowKind::Shared, deref0, o_ref, S);
        // Drop(slot) while `r` is still live (used below)
        b.stmt(StmtKind::Drop(slot), S);
        // Use `r` so `o_ref` is live across `Drop(slot)`
        b.assign(Place(0), Operand::Copy(r), S);
        b.ret(S);
        finish(b)
    };

    let ok_flow = build(false);
    assert_eq!(tiers(&ok_flow), (TierOne::Accepted, Vec::new()), "non-Drop wrapper drop behind Deref must not conflict");

    let bad_flow = build(true);
    let (tier1, findings) = tiers(&bad_flow);
    assert_eq!(tier1, TierOne::Refused, "CONTROL: Drop wrapper must conflict with live borrow behind Deref");
    assert!(
        findings.iter().any(|f| matches!(*f, BorrowFinding::Invalidated { .. })),
        "CONTROL: expected Invalidated when wrapper implements Drop, got {findings:?}"
    );
}

/// Borrowing behind `Proj::Deref` of a shared reference (`&T`, `PlaceMark::SharedDeref`, e.g.
/// `let rest = &*(*self).src;` where `self.src: &'a str`) does NOT lock `*self`, so activating
/// `&mut *self` while `rest` is live is accepted.
/// NEGATIVE CONTROL (rule 23): when `self.src` is `&mut T` (`PlaceMark::None`), activating
/// `&mut *self` while `rest` is live STILL conflicts (`Invalidated`).
#[test]
fn a_borrow_behind_shared_ref_deref_does_not_conflict_with_prefix_mut_borrow() {
    let build = |shared_ref: bool| {
        // _0 return, _1 self: &mut S, _2 rest: &str, _3 m: &mut S
        let mut b = FlowBuilder::new_in(4, 1, crate::test_alloc());
        let bb0 = b.block();
        b.start(bb0);
        let me = Place(1);
        let rest = Place(2);
        let m = Place(3);
        let o_rest = b.origin(false);
        let o_mut = b.origin(false);
        b.mentions(2, o_rest);
        b.mentions(3, o_mut);
        let star_self = b.project(me, Proj::Deref);
        let src = b.project(star_self, Proj::Field(0));
        let mark = if shared_ref { crate::PlaceMark::SharedDeref } else { crate::PlaceMark::None };
        let deref_src = b.project_in(src, Proj::Deref, mark);
        // rest = &*(*self).src
        let _l_rest = b.borrow(rest, BorrowKind::Shared, deref_src, o_rest, S);
        // m = &two_phase mut *self; Activate(m)
        let l_mut = b.borrow(m, BorrowKind::TwoPhase, star_self, o_mut, S);
        b.stmt(StmtKind::Activate(l_mut), S);
        // Use both `m` and `rest` after activation
        b.assign(Place(0), Operand::Copy(rest), S);
        b.ret(S);
        finish(b)
    };

    let ok_flow = build(true);
    assert_eq!(tiers(&ok_flow), (TierOne::Accepted, Vec::new()), "shared-ref deref borrow must not lock prefix");

    let bad_flow = build(false);
    let (tier1, findings) = tiers(&bad_flow);
    assert_eq!(tier1, TierOne::Refused, "CONTROL: &mut-ref deref borrow MUST lock prefix");
    assert!(
        findings.iter().any(|f| matches!(*f, BorrowFinding::Invalidated { .. })),
        "CONTROL: expected Invalidated for &mut-ref deref, got {findings:?}"
    );
}

/// A local holding a drop-live borrow (`let guard = &mut x`) moved on one branch of an `if`/`else`
/// and left alive on the other has a conditional `Drop(guard)` at the join block. Drop-liveness
/// from that join `Drop(guard)` must NOT leak backward into the branch where `guard` was already
/// moved, so re-borrowing `&mut x` after moving `guard` in that branch is accepted (RFC 2094).
/// NEGATIVE CONTROL (rule 23): when `guard` is NOT moved in the `else` branch, `Drop(guard)` runs
/// on that branch too and re-borrowing `&mut x` MUST be rejected (`Invalidated`).
#[test]
fn conditional_move_does_not_leak_drop_liveness_across_join() {
    let run = |move_in_else: bool| {
        // _0 return, _1 cond, _2 x, _3 guard (holds drop-live borrow of x), _4 moved_out, _5 x2
        let mut b = FlowBuilder::new_in(6, 2, crate::test_alloc());
        let bb_entry = b.block();
        let bb_then = b.block();
        let bb_else = b.block();
        let bb_join = b.block();

        let cond = Place(1);
        let x = Place(2);
        let guard = Place(3);
        let moved_out = Place(4);
        let x2 = Place(5);
        let o_guard = b.origin(false);
        let o_x2 = b.origin(false);
        b.mentions(3, o_guard);
        b.mentions(5, o_x2);

        b.start(bb_entry);
        let _l1 = b.borrow(guard, BorrowKind::Mut, x, o_guard, S);
        b.switch(cond, &[bb_then, bb_else], S);

        b.start(bb_then);
        b.goto(bb_join, S);

        b.start(bb_else);
        if move_in_else {
            b.assign(moved_out, Operand::Move(guard), S);
        }
        let _l2 = b.borrow(x2, BorrowKind::Mut, x, o_x2, S);
        b.goto(bb_join, S);

        b.start(bb_join);
        b.stmt(StmtKind::Drop(guard), S);
        b.ret(S);

        let flow = finish(b);
        tiers(&flow)
    };

    let (_t1, ok_findings) = run(true);
    assert!(
        ok_findings.is_empty(),
        "moving guard in else branch must not leak drop-liveness from join Drop(guard); got {ok_findings:?}"
    );

    let (t1, bad_findings) = run(false);
    assert_eq!(t1, TierOne::Refused, "CONTROL: unmoved guard in else branch must refuse tier one");
    assert!(
        bad_findings.iter().any(|f| matches!(*f, BorrowFinding::Invalidated { .. })),
        "CONTROL: without moving guard in else branch, join Drop(guard) must conflict with &mut x; got {bad_findings:?}"
    );
}

/// Statement-level reference solver for move dataflows (`stmts × places`), used as an oracle to
/// prove exact equivalence of the basic-block-grain implementation.
fn stmt_level_inits_oracle(
    flow: &Flow<blaze_own::Alloc<'static>>,
    plant: Plant,
) -> (crate::bits::Bits<blaze_own::Alloc<'static>>, crate::bits::Bits<blaze_own::Alloc<'static>>, Vec<bool>) {
    let (n, m) = (flow.stmts.len(), flow.places.len());
    let mut init = crate::bits::Bits::new_in(n, m, crate::test_alloc());
    let mut uninit = crate::bits::Bits::new_in(n, m, crate::test_alloc());
    let mut reached = std::vec![false; n];
    if n == 0 {
        return (init, uninit, reached);
    }
    let e = flow.entry().index();
    reached[e] = true;
    for q in 0..m {
        let l = flow.places[q].local.0;
        if l >= 1 && l <= flow.args {
            init.set(e, q);
        } else {
            uninit.set(e, q);
        }
    }
    let w = init.words();
    let mut si = std::vec![0u64; w];
    let mut su = std::vec![0u64; w];
    loop {
        let mut changed = false;
        for s in 0..n {
            if !reached[s] {
                continue;
            }
            si.copy_from_slice(init.row(s));
            su.copy_from_slice(uninit.row(s));
            crate::moves::transfer(flow, Stmt(crate::low32(s)), &mut si, &mut su);
            flow.for_each_succ(Stmt(crate::low32(s)), |t| {
                let ti = t.index();
                if !reached[ti] {
                    reached[ti] = true;
                    init.row_mut(ti).copy_from_slice(&si);
                    uninit.row_mut(ti).copy_from_slice(&su);
                    changed = true;
                } else if plant == Plant::MovesIntersect {
                    changed |= crate::bits::intersect_into(init.row_mut(ti), &si)
                        | crate::bits::intersect_into(uninit.row_mut(ti), &su);
                } else {
                    changed |= crate::bits::union_into(init.row_mut(ti), &si)
                        | crate::bits::union_into(uninit.row_mut(ti), &su);
                }
            });
        }
        if !changed {
            break;
        }
    }
    (init, uninit, reached)
}

/// Statement-level reference move checker over `stmt_level_inits_oracle`.
fn stmt_level_check_moves_oracle(
    flow: &Flow<blaze_own::Alloc<'static>>,
    plant: Plant,
) -> Vec<crate::MoveFinding> {
    let (init, uninit, reached) = stmt_level_inits_oracle(flow, plant);
    let _ = init;
    let w = uninit.words();
    let mut seen = std::vec![0u64; w];
    let mut out = Vec::new();
    for s in 0..flow.stmts.len() {
        if !reached[s] {
            continue;
        }
        let stmt = Stmt(crate::low32(s));
        let (at, span) = (Point::start(stmt), flow.stmt(stmt).span);
        let urow = uninit.row(s);
        if plant == Plant::OperandsAtEntry {
            seen.fill(0);
        } else {
            seen.copy_from_slice(urow);
        }
        let mut found = |place: Place, kind: MoveFindingKind| {
            out.push(crate::MoveFinding { at, place, kind, span });
        };
        let mut operand = |o: Operand, found: &mut dyn FnMut(Place, MoveFindingKind)| match o {
            Operand::Copy(p) | Operand::Move(p) => {
                if crate::moves::maybe_uninit(flow, urow, p)
                    || crate::moves::maybe_uninit(flow, &seen, p)
                {
                    found(p, MoveFindingKind::UseOfMoved);
                }
                if let (Operand::Move(_), Some(why)) = (o, move_out(flow, p)) {
                    found(p, MoveFindingKind::MoveOut(why));
                }
                if matches!(o, Operand::Move(_)) && plant != Plant::OperandsAtEntry {
                    for q in 0..flow.places.len() {
                        if flow.is_prefix(p, Place(crate::low32(q))) {
                            crate::bits::put(&mut seen, q, true);
                        }
                    }
                }
            }
            Operand::Const => {}
        };
        let dest = match flow.stmt(stmt).kind {
            StmtKind::Assign { dest, value } => {
                if let Some((source, _)) = flow.raw_address(stmt) {
                    crate::moves::for_each_pointer_prefix(flow, source, |pointer| {
                        if crate::bits::test(urow, pointer.index()) {
                            found(pointer, MoveFindingKind::UseOfMoved);
                        }
                    });
                } else {
                    crate::moves::for_each_operand(flow, value, |o| operand(o, &mut found));
                }
                if let crate::Value::Borrow { place, .. } = value {
                    if crate::moves::maybe_uninit(flow, urow, place) {
                        found(place, MoveFindingKind::UseOfMoved);
                    }
                }
                Some(dest)
            }
            StmtKind::Call { args, dest } => {
                for o in flow.ops(args) {
                    operand(*o, &mut found);
                }
                Some(dest)
            }
            StmtKind::Switch { on, .. } => {
                if crate::moves::maybe_uninit(flow, urow, on) {
                    found(on, MoveFindingKind::UseOfMoved);
                }
                None
            }
            StmtKind::Return => {
                if crate::moves::maybe_uninit(flow, urow, Place(0)) {
                    found(Place(0), MoveFindingKind::UseOfMoved);
                }
                None
            }
            StmtKind::Drop(p) => {
                crate::moves::for_each_pointer_prefix(flow, p, |parent| {
                    if crate::bits::test(urow, parent.index()) {
                        found(parent, MoveFindingKind::UseOfMoved);
                    }
                });
                None
            }
            StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Activate(_)
            | StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Suspend { .. } => None,
        };
        if let Some(dest) = dest {
            let (mut cur, mut through, mut part) = (dest, false, false);
            while let Some(parent) = flow.place(cur).parent {
                through |= matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
                cur = parent;
                if crate::bits::test(urow, cur.index()) || crate::bits::test(&seen, cur.index()) {
                    if through {
                        found(cur, MoveFindingKind::UseOfMoved);
                    } else {
                        part = true;
                    }
                }
            }
            if part {
                found(dest, MoveFindingKind::AssignToMovedPart);
            }
        }
    }
    out
}

#[test]
fn destination_prefix_must_survive_operand_moves() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for through_pointer in [false, true] {
        let mut b = FlowBuilder::new_in(2, 1, alloc);
        let root = Place(1);
        let entry = b.block();
        let dest = b.project(root, if through_pointer { Proj::Deref } else { Proj::Field(0) });
        b.start(entry);
        let at = if through_pointer {
            b.call(&[Operand::Move(root)], dest, S)
        } else {
            b.assign(dest, Operand::Move(root), S)
        };
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);
        let flow = must_ok(b.finish(), "destination with a moved prefix");
        let findings = must_ok(check_moves(&flow, alloc), "move check");
        let (place, kind) = if through_pointer {
            (root, MoveFindingKind::UseOfMoved)
        } else {
            (dest, MoveFindingKind::AssignToMovedPart)
        };
        assert!(findings.iter().any(|f| f.at == Point::start(at) && f.place == place && f.kind == kind));
        assert_eq!(
            with alloc = alloc { certify_flow(&flow) }.err(),
            Some(FlowCertError::UseAfterMoveOrUninit { point: at.0, local: 1 })
        );
    }
}

/// Basic-block-grain `inits`, `check_moves_planted`, `drop_kind`, and `drop_may_run` must match
/// the statement-level reference oracle identically across loops, branches, partial moves,
/// re-initialization, `StorageLive`/`StorageDead`, unreachable blocks, out-of-order blocks, and
/// planted controls (`Plant::MovesIntersect`, `Plant::OperandsAtEntry`).
#[test]
fn block_grain_moves_equals_statement_level_oracle() {
    // Locals: _0 ret, _1 arg a (pair), _2 arg b (struct with nested fields), _3 tmp, _4 cond, _5 box_p
    let mut b = FlowBuilder::new_in(6, 2, crate::test_alloc());
    let a = Place(1);
    let a0 = b.project(a, Proj::Field(0));
    let a1 = b.project(a, Proj::Field(1));
    let p_b = Place(2);
    let b0 = b.project(p_b, Proj::Field(0));
    let b0_0 = b.project(b0, Proj::Field(0));
    let b1 = b.project(p_b, Proj::Field(1));
    let tmp = Place(3);
    let cond = Place(4);
    let box_p = Place(5);
    let box_d = b.project(box_p, Proj::DerefBox);

    let bb_entry = b.block();
    let bb_loop_hdr = b.block();
    let bb_then = b.block();
    let bb_else = b.block();
    let bb_join = b.block();
    let bb_dead = b.block(); // unreachable block
    let bb_exit = b.block();

    b.start(bb_entry);
    b.stmt(StmtKind::StorageLive(Local(3)), S);
    b.stmt(StmtKind::StorageLive(Local(4)), S);
    b.assign(cond, Operand::Const, S);
    b.assign(box_p, Operand::Const, S);
    // Partial move out of `a.0`, then self-reinit of `b0_0` via `b0_0 = move b0_0`.
    b.assign(tmp, Operand::Move(a0), S);
    b.assign(b0_0, Operand::Move(b0_0), S);
    b.goto(bb_loop_hdr, S);

    // Intentionally start `bb_else` BEFORE `bb_then` to exercise out-of-order block ids vs stmt order.
    b.start(bb_else);
    b.assign(tmp, Operand::Move(b1), S);
    // Double-move in one aggregate (exercises `Plant::OperandsAtEntry` difference!).
    b.aggregate(tmp, &[Operand::Move(a1), Operand::Move(a1)], S);
    // Move through box, then write through moved box (UseOfMoved).
    b.assign(tmp, Operand::Move(box_p), S);
    b.assign(box_d, Operand::Const, S);
    b.goto(bb_join, S);

    b.start(bb_loop_hdr);
    b.switch(cond, &[bb_then, bb_else], S);

    b.start(bb_then);
    // Re-initialize `a.0` and drop `b0`, then StorageDead/StorageLive on `_3`.
    b.assign(a0, Operand::Const, S);
    b.stmt(StmtKind::Drop(b0), S);
    b.stmt(StmtKind::StorageDead(Local(3)), S);
    b.stmt(StmtKind::StorageLive(Local(3)), S);
    // Use of uninitialized `_3` after StorageLive.
    b.assign(Place(0), Operand::Copy(tmp), S);
    b.goto(bb_join, S);

    b.start(bb_join);
    // `a` is Static on `then` and Open/moved on `else` -> Flag/Open checks + back-edge to loop header!
    b.stmt(StmtKind::Drop(a), S);
    b.stmt(StmtKind::Drop(p_b), S);
    // Re-init `a` on all paths before possible loop back-edge or exit.
    b.assign(a, Operand::Const, S);
    b.switch(cond, &[bb_loop_hdr, bb_exit], S);

    // Unreachable block with writes & drops: must stay unreached / DropKind::Nothing / no findings.
    b.start(bb_dead);
    b.assign(a, Operand::Const, S);
    b.assign(tmp, Operand::Move(a), S);
    b.assign(Place(0), Operand::Copy(a), S);
    b.stmt(StmtKind::Drop(a), S);
    b.ret(S);

    b.start(bb_exit);
    b.assign(Place(0), Operand::Move(p_b), S);
    b.ret(S);

    let flow = finish(b);

    for plant in [Plant::None, Plant::MovesIntersect, Plant::OperandsAtEntry] {
        let got_moves = must_ok(check_moves_planted(&flow, plant, crate::test_alloc()), "block-grain moves converges");
        let exp_moves = stmt_level_check_moves_oracle(&flow, plant);
        assert_eq!(
            got_moves.as_slice(),
            exp_moves.as_slice(),
            "check_moves_planted mismatch under {plant:?}"
        );

        let st = must_ok(inits(&flow, plant, crate::test_alloc()), "block-grain inits converges");
        let (o_init, o_uninit, o_reached) = stmt_level_inits_oracle(&flow, plant);
        assert_eq!(st.reached.len(), flow.blocks.len());

        // Verify `drop_kind` and `drop_may_run` match the statement-level oracle at EVERY statement × place!
        for s_idx in 0..flow.stmts.len() {
            let s = Stmt(crate::low32(s_idx));
            let b_idx = flow.stmt_block[s_idx].index();
            assert_eq!(st.reached[b_idx], o_reached[s_idx], "reached mismatch at s{s_idx} under {plant:?}");
            for p_idx in 0..flow.places.len() {
                let p = Place(crate::low32(p_idx));
                let exp_may_run = o_reached[s_idx]
                    && (0..flow.places.len()).any(|q| flow.is_prefix(p, Place(crate::low32(q))) && o_init.get(s_idx, q));
                let exp_part_moved = (0..flow.places.len()).any(|q| {
                    let qp = Place(crate::low32(q));
                    qp != p && flow.is_prefix(p, qp) && o_uninit.get(s_idx, q)
                });
                let exp_kind = match (o_init.get(s_idx, p_idx), o_uninit.get(s_idx, p_idx)) {
                    (false, _) => DropKind::Nothing,
                    (true, true) => DropKind::Flag,
                    (true, false) if exp_part_moved => DropKind::Open,
                    (true, false) => DropKind::Static,
                };
                assert_eq!(
                    st.drop_may_run(&flow, s, p),
                    exp_may_run,
                    "drop_may_run mismatch at s{s_idx} p{p_idx} under {plant:?}"
                );
                assert_eq!(
                    drop_kind(&flow, &st, s, p),
                    exp_kind,
                    "drop_kind mismatch at s{s_idx} p{p_idx} under {plant:?}"
                );
            }
        }
    }

    // Sanity-check that the planted controls actually differ from `Plant::None` on this fixture.
    let clean = must_ok(check_moves_planted(&flow, Plant::None, crate::test_alloc()), "clean");
    let intersect = must_ok(check_moves_planted(&flow, Plant::MovesIntersect, crate::test_alloc()), "intersect");
    let at_entry = must_ok(check_moves_planted(&flow, Plant::OperandsAtEntry, crate::test_alloc()), "at_entry");
    assert_ne!(clean.as_slice(), intersect.as_slice(), "fixture must distinguish MovesIntersect");
    assert_ne!(clean.as_slice(), at_entry.as_slice(), "fixture must distinguish OperandsAtEntry");
}

/// Large synthetic flow (20,000 statements in 200 blocks with 1,000 places) must complete cleanly
/// inside a small bounded bump frame (`< 16 MiB` total — and `< 2 MiB` for the analysis itself!)
/// without OOM.
#[test]
fn large_synthetic_flow_fits_in_small_bounded_bump_frame() {
    const BUDGET: usize = 8 * 1024 * 1024; // 8 MiB (< 16 MiB)
    let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
    let alloc = &arena;

    // 500 locals + 500 field projections = 1,000 places; 200 blocks × 100 stmts = 20,000 stmts.
    const N_LOCALS: u32 = 500;
    const N_BLOCKS: usize = 200;
    const STMTS_PER_BLOCK: usize = 100;

    let mut b = FlowBuilder::new_in(N_LOCALS, 1, alloc);
    let scratch = Alloc::of(&arena);
    let mut fields = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(crate::wide(N_LOCALS))) };
    let mut bbs = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BLOCKS)) };
    with alloc = scratch {
        fields.extend_from_iter((0..N_LOCALS).map(|l| b.project(Place(l), Proj::Field(0))));
        bbs.extend_from_iter((0..N_BLOCKS).map(|_| b.block()));
    }

    let mut check_drops = with alloc = scratch { crate::guarded(cap::Vec::new()) };
    for bi in 0..N_BLOCKS {
        b.start(bbs[bi]);
        // 99 body statements + 1 terminator = 100 statements per block.
        let slot = 2 + (crate::low32(bi) % (N_LOCALS - 2));
        let p = Place(slot);
        let pf = fields[crate::wide(slot)];
        b.stmt(StmtKind::StorageLive(Local(slot)), S);
        b.assign(p, Operand::Const, S);
        for k in 0..95usize {
            let t_local = 2 + crate::low32(bi * 7 + k) % (N_LOCALS - 2);
            let tp = Place(t_local);
            b.assign(tp, Operand::Const, S);
        }
        // Partial move of `pf`, then drop `p` (should be `DropKind::Open`), then StorageDead.
        b.assign(Place(0), Operand::Move(pf), S);
        let d = b.stmt(StmtKind::Drop(p), S);
        if bi % 20 == 0 {
            with alloc = scratch { check_drops.push((d, p)); }
        }
        // Terminator: last block returns; block 50 adds a loop back-edge to block 45.
        if bi + 1 == N_BLOCKS {
            b.ret(S);
        } else if bi == 50 {
            b.switch(Place(1), &[bbs[45], bbs[51]], S);
        } else {
            b.goto(bbs[bi + 1], S);
        }
    }

    let flow = must_ok(b.finish(), "synthetic flow builds");
    assert_eq!(flow.places.len(), 1_000);
    assert_eq!(flow.blocks.len(), 200);
    assert_eq!(flow.stmts.len(), N_BLOCKS * STMTS_PER_BLOCK);

    let after_build = arena.used();
    let st = must_ok(inits(&flow, Plant::None, alloc), "inits converges within bounded bump");
    let after_inits = arena.used();
    let inits_bytes = after_inits - after_build;

    assert_eq!(st.reached.len(), flow.blocks.len());
    for &(d, p) in check_drops.iter() {
        assert_eq!(drop_kind(&flow, &st, d, p), DropKind::Open);
        assert!(st.drop_may_run(&flow, d, p));
    }

    let moves = must_ok(check_moves(&flow, alloc), "check_moves converges within bounded bump");
    assert!(moves.is_empty(), "expected clean synthetic flow, got {} findings", moves.len());
    let after_moves = arena.used();

    let rec = must_ok(check_body(&flow, alloc), "full check converges within bounded bump");
    assert!(rec.moves.is_empty());
    assert!(rec.borrows.is_empty());
    assert_eq!(rec.proof.map(|p| p.tier()), Some(1));
    let total_used = arena.used();

    std::println!(
        "bounded_bump: stmts={} blocks={} places={} inits_bytes={} moves_delta={} total_used={} / {}",
        flow.stmts.len(),
        flow.blocks.len(),
        flow.places.len(),
        inits_bytes,
        after_moves - after_inits,
        total_used,
        BUDGET,
    );
    // Statement-level `inits` alone would have needed 2 * 20_000 * 128 B = 5.12 MiB just for the two bitsets;
    // basic-block grain needs ~2 * 200 * 128 B = 51.2 KiB + compact CSR (~160 KiB total).
    assert!(
        inits_bytes < 512 * 1024,
        "expected block-grain inits to use < 512 KiB, used {inits_bytes} bytes"
    );
    assert!(
        total_used < BUDGET,
        "total bump usage {total_used} exceeded budget {BUDGET}"
    );
}

/// Bit-for-bit equivalence of block-grain `Facts::is_live` and `Facts::is_active` against a
/// dense statement-level reference oracle, plus full `check_planted` / `loan_parts` / `tier_one` /
/// `tier_two` (with `tier_two_oracle`) across tricky intra-block liveness, two-phase activation +
/// re-borrow, conditional drop-liveness + `local_no_drop_origins`, unreachable blocks, loops, and
/// every `Plant` control.
#[test]
fn block_grain_facts_equals_statement_level_oracle() {
    use crate::flow::{Loan, Value};
    use crate::loans::{facts, invalidated, loan_parts};
    use crate::moves::for_each_operand;
    use crate::record::check_planted;

    // Locals:
    // _0: return place (mentions ph_b)
    // _1: arg (value owned by caller, borrowed/mutated)
    // _2: arg (second value for two-phase borrow)
    // _3: intra-block ref temp (Def -> Use -> Def in same block, never upward-exposed)
    // _4: cross-block ref (flows across diamond & loop)
    // _5: drop-live local with both a drop-live origin (`o_drop`) and a no-drop origin (`o_nodrop`)
    // _6: two-phase borrow holder
    // _7: drop-live local constant-true across a middle block (`block_d_const`)
    let mut b = FlowBuilder::new_in(8, 2, crate::test_alloc());
    let ph_a = b.origin(true);
    let ph_b = b.origin(true);
    let o_intra = b.origin(false);
    let o_cross = b.origin(false);
    let o_drop = b.origin(false);
    let o_nodrop = b.origin(false);
    let o_tp = b.origin(false);
    let o_dconst = b.origin(false);
    b.known(ph_a, ph_b);
    b.mentions(0, ph_b);
    b.mentions(3, o_intra);
    b.mentions(4, o_cross);
    b.mentions(5, o_drop);
    b.mentions_no_drop(5, o_nodrop);
    b.mentions(6, o_tp);
    b.mentions(7, o_dconst);

    let bb_entry = b.block();
    let bb_left = b.block();
    let bb_right = b.block();
    let bb_mid = b.block();
    let bb_join = b.block();
    let bb_dead = b.block();

    // Entry: intra-block Def -> Use -> UseAndDef -> StorageDead; initialize _5 and _7;
    // take cross-block borrow into _4; take two-phase borrow into _6 (reserved, not yet active).
    b.start(bb_entry);
    b.stmt(StmtKind::StorageLive(Local(3)), S);
    let _l_intra = b.borrow(Place(3), BorrowKind::Shared, Place(1), o_intra, S);
    b.assign(Place(0), Operand::Copy(Place(3)), S);
    // UseAndDef on _3 in one statement (`Call { args: [Copy(_3)], dest: _3 }`)
    b.call(&[Operand::Copy(Place(3))], Place(3), S);
    b.stmt(StmtKind::StorageDead(Local(3)), S);
    // Cross-block borrow & drop-live locals.
    b.assign(Place(5), Operand::Const, S);
    b.assign(Place(7), Operand::Const, S);
    let _l_cross = b.borrow(Place(4), BorrowKind::Shared, Place(1), o_cross, S);
    b.subset(o_cross, o_drop);
    b.subset(ph_a, o_cross);
    b.subset(o_cross, ph_b);
    let l_tp = b.borrow(Place(6), BorrowKind::TwoPhase, Place(2), o_tp, S);
    // Read of _2 while two-phase loan is still reserved (allowed!).
    b.assign(Place(0), Operand::Copy(Place(2)), S);
    b.switch(Place(1), &[bb_left, bb_right], S);

    // Left branch: moves _5 (so _5 is NOT drop-live along left after the move!), activates `l_tp`,
    // and reads _2 (conflicts because active!).
    b.start(bb_left);
    b.assign(Place(0), Operand::Move(Place(5)), S);
    b.stmt(StmtKind::Activate(l_tp), S);
    b.assign(Place(0), Operand::Copy(Place(2)), S);
    b.goto(bb_mid, S);

    // Right branch: leaves _5 initialized, activates `l_tp`, loops back to entry once or goes to mid.
    b.start(bb_right);
    b.stmt(StmtKind::Activate(l_tp), S);
    b.call(&[Operand::Copy(Place(4))], Place(0), S);
    // Revisit the unique issue site so its reservation resets activation before the read.
    b.switch(Place(1), &[bb_mid, bb_entry], S);

    // Middle block: never touches _7 (so _7 is constant drop-live across `bb_mid`!),
    // re-inits _5 on one statement after reading, exercises `block_d_const` and Case-3 transitions.
    b.start(bb_mid);
    b.assign(Place(0), Operand::Copy(Place(6)), S);
    b.goto(bb_join, S);

    // Join block: drops _5 (flag drop, conditionally initialized) and _7 (static drop), returns.
    b.start(bb_join);
    b.stmt(StmtKind::Drop(Place(5)), S);
    b.stmt(StmtKind::Drop(Place(7)), S);
    b.assign(Place(0), Operand::Const, S);
    b.ret(S);

    // Unreachable block: must stay dead for both activation and drop-liveness.
    b.start(bb_dead);
    b.stmt(StmtKind::Activate(l_tp), S);
    b.stmt(StmtKind::Drop(Place(5)), S);
    b.stmt(StmtKind::Unreachable, S);

    let flow = finish(b);
    let f = must_ok(facts(&flow, crate::test_alloc()), "facts converge");

    // --- Statement-level brute-force oracle for `live` and `active` ---
    let n = flow.stmts.len();
    let nl = flow.loans.len();
    let o = crate::wide(flow.origins);
    let locals = crate::wide(flow.locals);

    let stmt_def = |s: Stmt| -> Option<Local> {
        match flow.stmt(s).kind {
            StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } => {
                (flow.place(dest).depth == 0).then(|| flow.place(dest).local)
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => Some(l),
            StmtKind::Drop(_) | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
            | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable | StmtKind::Suspend { .. } => None,
        }
    };
    let for_each_use = |s: Stmt, used: &mut dyn FnMut(Local)| {
        let local = |p: Place| flow.place(p).local;
        match flow.stmt(s).kind {
            StmtKind::Assign { dest, value } => {
                if let Some(place) = flow.addressed_place(s) {
                    used(local(place));
                } else {
                    for_each_operand(&flow, value, |op| {
                        if let Operand::Copy(p) | Operand::Move(p) = op {
                            used(local(p));
                        }
                    });
                }
                if flow.place(dest).depth > 0 {
                    used(local(dest));
                }
            }
            StmtKind::Call { args, dest } => {
                for op in flow.ops(args) {
                    if let Operand::Copy(p) | Operand::Move(p) = *op {
                        used(local(p));
                    }
                }
                if flow.place(dest).depth > 0 {
                    used(local(dest));
                }
            }
            StmtKind::Activate(l) => {
                let loan = flow.loan(l);
                used(local(loan.place));
                if let StmtKind::Assign { dest, .. } = flow.stmt(loan.at).kind {
                    used(local(dest));
                }
            }
            StmtKind::Switch { on, .. } => used(local(on)),
            StmtKind::Mention(p) => {
                if let Some(l) = flow.mention_use(p) {
                    used(l);
                }
            }
            StmtKind::Return => used(Local(0)),
            StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Drop(_)
            | StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
        }
    };

    // 1) Dense statement-level regular liveness fixpoint.
    let mut reg_in = std::vec![std::vec![false; locals]; n];
    let mut reg_out = std::vec![std::vec![false; locals]; n];
    loop {
        let mut changed = false;
        for s in (0..n).rev() {
            let stmt = Stmt(crate::low32(s));
            let mut out_s = std::vec![false; locals];
            flow.for_each_succ(stmt, |t| {
                for l in 0..locals {
                    out_s[l] |= reg_in[t.index()][l];
                }
            });
            let mut in_s = out_s.clone();
            if let Some(d) = stmt_def(stmt) {
                in_s[d.index()] = false;
            }
            for_each_use(stmt, &mut |l| in_s[l.index()] = true);
            if out_s != reg_out[s] || in_s != reg_in[s] {
                reg_out[s] = out_s;
                reg_in[s] = in_s;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2) Dense statement-level drop liveness fixpoint (masked by `init.drop_may_run` per local).
    let mut drop_in = std::vec![std::vec![false; locals]; n];
    let mut drop_out = std::vec![std::vec![false; locals]; n];
    let local_mi_in = |s: usize, l: usize| -> bool {
        f.init.drop_may_run(&flow, Stmt(crate::low32(s)), flow.local_place(Local(crate::low32(l))))
    };
    let local_mi_out = |s: usize, l: usize| -> bool {
        let blk = flow.stmt_block[s];
        let bi = blk.index();
        if !f.init.reached[bi] {
            return false;
        }
        let range = flow.blocks[bi];
        let w = crate::bits::words_for(flow.places.len());
        let mut ci = std::vec![0u64; w];
        let mut cu = std::vec![0u64; w];
        f.init.copy_block_entry(&flow, blk, &mut ci, &mut cu);
        for t in range.start..=crate::low32(s) {
            crate::moves::transfer(&flow, Stmt(t), &mut ci, &mut cu);
        }
        (0..flow.places.len()).any(|q| {
            flow.places[q].local == Local(crate::low32(l)) && crate::bits::test(&ci, q)
        })
    };
    loop {
        let mut changed = false;
        for s in (0..n).rev() {
            let stmt = Stmt(crate::low32(s));
            let mut out_s = std::vec![false; locals];
            flow.for_each_succ(stmt, |t| {
                for l in 0..locals {
                    if drop_in[t.index()][l] && local_mi_out(s, l) {
                        out_s[l] = true;
                    }
                }
            });
            let mut in_s = out_s.clone();
            if let Some(d) = stmt_def(stmt) {
                in_s[d.index()] = false;
            }
            for l in 0..locals {
                in_s[l] &= local_mi_in(s, l);
            }
            if let StmtKind::Drop(p) = flow.stmt(stmt).kind {
                if f.init.drop_may_run(&flow, stmt, p) {
                    in_s[flow.place(p).local.index()] = true;
                }
            }
            if out_s != drop_out[s] || in_s != drop_in[s] {
                drop_out[s] = out_s;
                drop_in[s] = in_s;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Compare `Facts::is_live` at EVERY point (2*n) and EVERY origin (o) against the oracle!
    let mut expected_live = std::vec![std::vec![false; o]; 2 * n];
    for p in 0..(2 * n) {
        for x in 0..o {
            if flow.placeholder[x] {
                expected_live[p][x] = true;
            }
        }
    }
    for s in 0..n {
        for &(l, orig) in &flow.local_origins {
            let li = l.index();
            let oi = orig.index();
            if reg_in[s][li] {
                expected_live[2 * s][oi] = true;
                expected_live[2 * s + 1][oi] = true;
            } else if reg_out[s][li] {
                expected_live[2 * s + 1][oi] = true;
            }
            if flow.local_no_drop_origins.binary_search(&(l, orig)).is_err() {
                if drop_in[s][li] {
                    expected_live[2 * s][oi] = true;
                    expected_live[2 * s + 1][oi] = true;
                } else if drop_out[s][li] {
                    expected_live[2 * s + 1][oi] = true;
                }
            }
        }
    }
    for p in 0..(2 * n) {
        for x in 0..o {
            assert_eq!(
                f.is_live(&flow, Point(crate::low32(p)), Origin(crate::low32(x))),
                expected_live[p][x],
                "is_live mismatch at {} 'o{x}",
                Point(crate::low32(p)),
            );
        }
    }

    // 3) Dense statement-level activation fixpoint.
    let mut act_in = std::vec![std::vec![false; nl]; n];
    let mut act_reached = std::vec![false; n];
    act_reached[flow.entry().index()] = true;
    loop {
        let mut changed = false;
        for s in 0..n {
            if !act_reached[s] {
                continue;
            }
            let mut out_s = act_in[s].clone();
            match flow.stmt(Stmt(crate::low32(s))).kind {
                StmtKind::Activate(l) => out_s[l.index()] = true,
                StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } => {
                    out_s[loan.index()] = false
                }
                StmtKind::Assign { value: Value::Use(_) | Value::Aggregate(_), .. }
                | StmtKind::Call { .. } | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
                | StmtKind::Drop(_) | StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Switch { .. }
                | StmtKind::Return | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
            }
            flow.for_each_succ(Stmt(crate::low32(s)), |t| {
                let ti = t.index();
                if !act_reached[ti] {
                    act_reached[ti] = true;
                    changed = true;
                }
                for l in 0..nl {
                    if out_s[l] && !act_in[ti][l] {
                        act_in[ti][l] = true;
                        changed = true;
                    }
                }
            });
        }
        if !changed {
            break;
        }
    }
    for s in 0..n {
        for l in 0..nl {
            assert_eq!(
                f.is_active(&flow, Stmt(crate::low32(s)), Loan(crate::low32(l))),
                act_in[s][l],
                "is_active mismatch at s{s} L{l}",
            );
            let mut exp_inv = false;
            crate::loans::for_each_access(&flow, Stmt(crate::low32(s)), |a| {
                exp_inv |= crate::loans::conflicts(&flow, Loan(crate::low32(l)), a, act_in[s][l]);
            });
            assert_eq!(
                invalidated(&flow, &f, Stmt(crate::low32(s)), Loan(crate::low32(l))),
                exp_inv,
                "invalidated mismatch at s{s} L{l}",
            );
        }
    }

    // 4) Run `check_planted` (which also asserts `tier_two == tier_two_oracle`) across every `Plant`
    //    control and verify `loan_parts` matches the `Invalidated` findings.
    for plant in [
        Plant::None,
        Plant::TierOneUnclosed,
        Plant::TierTwoReversed,
        Plant::KnownIgnored,
        Plant::AllKnown,
        Plant::MovesIntersect,
        Plant::OperandsAtEntry,
    ] {
        let rec = must_ok(check_planted(&flow, plant, crate::test_alloc()), "check_planted converges");
        let inv_count = rec
            .borrows
            .iter()
            .filter(|f| matches!(f, BorrowFinding::Invalidated { .. }))
            .count();
        assert_eq!(rec.loan_parts.len(), inv_count, "loan_parts count mismatch for {plant:?}");
        let parts_direct = loan_parts(&flow, &f, &rec.borrows, crate::test_alloc());
        if plant != Plant::MovesIntersect {
            assert_eq!(rec.loan_parts.as_slice(), parts_direct.as_slice());
        }
    }
    // Verify `KnownIgnored` actually produces an `UnprovenOutlives` finding for `(ph_a, ph_b)`
    // while `Plant::None` does NOT (since `ph_a: ph_b` is known!).
    let clean = must_ok(check_planted(&flow, Plant::None, crate::test_alloc()), "clean");
    let ignored = must_ok(check_planted(&flow, Plant::KnownIgnored, crate::test_alloc()), "known_ignored");
    assert!(
        !clean.borrows.iter().any(|f| matches!(f, BorrowFinding::UnprovenOutlives { .. })),
        "known bound should produce no UnprovenOutlives: {:?}",
        clean.borrows,
    );
    assert!(
        ignored.borrows.iter().any(|f| matches!(
            *f,
            BorrowFinding::UnprovenOutlives { from, into, .. } if from == ph_a && into == ph_b
        )),
        "KnownIgnored must flag (ph_a, ph_b): {:?}",
        ignored.borrows,
    );
}

/// Large synthetic flow with 20,000 statements in 200 blocks, 1,000 origins, and 500 loans (with
/// subsets, two-phase activations, drop-liveness, placeholders, and a loop back-edge) must
/// complete full `blaze_flow::check()` inside a bounded small bump arena (`< 16 MiB`!) without OOM,
/// for BOTH Tier 1 (accepted) and Tier 2 (refused by Tier 1, solved by Tier 2 + `loan_parts`).
#[test]
fn large_synthetic_borrow_flow_fits_in_small_bounded_bump_frame() {
    use crate::loans::facts;

    for force_tier_two in [false, true] {
        const BUDGET: usize = 12 * 1024 * 1024; // 12 MiB (< 16 MiB)
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
        let alloc = &arena;

        // 200 blocks × 100 stmts = 20,000 statements; 1,000 origins; 500 loans.
        const N_BLOCKS: usize = 200;
        const STMTS_PER_BLOCK: usize = 100;
        const N_ORIGINS: usize = 1_000;
        const N_LOANS: usize = 500;
        const N_LOCALS: u32 = 600;

        let mut b = FlowBuilder::new_in(N_LOCALS, 2, alloc);
        let ph_a = b.origin(true);
        let ph_b = b.origin(true);
        b.known(ph_a, ph_b);
        let scratch = Alloc::of(&arena);
        let mut origs = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_ORIGINS)) };
        with alloc = scratch {
            origs.extend_from_slice(&[ph_a, ph_b]);
            origs.extend_from_iter((2..N_ORIGINS).map(|_| b.origin(false)));
        }
        b.mentions(0, ph_b);
        for i in 2..N_LOCALS {
            b.mentions(i, origs[crate::wide(i)]);
            if i % 10 == 0 {
                let oi2 = 600 + (crate::wide(i) / 10) % 390;
                b.mentions_no_drop(i, origs[oi2]);
            }
        }

        let mut bbs = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BLOCKS)) };
        with alloc = scratch { bbs.extend_from_iter((0..N_BLOCKS).map(|_| b.block())); }

        let mut loans_emitted = 0usize;
        for bi in 0..N_BLOCKS {
            b.start(bbs[bi]);
            let mut stmts_in_block = 0usize;

            if bi == 0 {
                // Seed a known placeholder bridge across blocks.
                b.assign(Place(2), Operand::Const, S);
                b.subset(ph_a, origs[2]);
                b.subset(origs[2], ph_b);
                stmts_in_block += 1;
            }

            // Emit 2 or 3 loans per block to reach exactly 500 loans total.
            let target_loans_in_block =
                if loans_emitted < N_LOANS { (N_LOANS - loans_emitted).min(if bi < 100 { 3 } else { 2 }) } else { 0 };
            for k in 0..target_loans_in_block {
                let loan_idx = loans_emitted;
                loans_emitted += 1;
                let ref_local = 10 + crate::low32(loan_idx);
                let target_local = 3 + crate::low32(loan_idx) % 6;
                // Give each loan its own unique `ref_local` and `o_base` so Tier 1
                // accepts the clean variant (`force_tier_two == false`).
                let o_base = origs[crate::wide(ref_local)];
                let o_next = origs[600 + (loan_idx % 390)];

                b.stmt(StmtKind::StorageLive(Local(ref_local)), S);
                b.assign(Place(target_local), Operand::Const, S);
                let kind = if loan_idx % 5 == 0 {
                    BorrowKind::TwoPhase
                } else if loan_idx % 3 == 0 {
                    BorrowKind::Mut
                } else {
                    BorrowKind::Shared
                };
                let loan = b.borrow(Place(ref_local), kind, Place(target_local), o_base, S);
                b.subset(o_base, o_next);
                if kind == BorrowKind::TwoPhase {
                    b.stmt(StmtKind::Activate(loan), S);
                    stmts_in_block += 1;
                }
                if force_tier_two && bi == 25 && k == 0 {
                    // Overwrite the borrowed local while the loan is still live: forces
                    // Tier 1 refusal and full Tier 2 solve + `loan_parts`.
                    b.assign(Place(target_local), Operand::Const, S);
                    stmts_in_block += 1;
                }
                b.call(&[Operand::Move(Place(ref_local))], Place(0), S);
                b.stmt(StmtKind::Drop(Place(ref_local)), S);
                b.stmt(StmtKind::StorageDead(Local(ref_local)), S);
                stmts_in_block += 6;
            }

            // Pad to 99 body statements + 1 terminator = 100 statements per block.
            while stmts_in_block < STMTS_PER_BLOCK - 1 {
                let tmp = 520 + crate::low32(bi * 31 + stmts_in_block) % (N_LOCALS - 520);
                b.assign(Place(tmp), Operand::Const, S);
                stmts_in_block += 1;
            }

            if bi + 1 == N_BLOCKS {
                b.ret(S);
            } else if bi == 50 {
                b.switch(Place(1), &[bbs[45], bbs[51]], S);
            } else {
                b.goto(bbs[bi + 1], S);
            }
        }

        let flow = must_ok(b.finish(), "synthetic borrow flow builds");
        assert_eq!(flow.blocks.len(), N_BLOCKS);
        assert_eq!(flow.stmts.len(), N_BLOCKS * STMTS_PER_BLOCK);
        assert_eq!(crate::wide(flow.origins), N_ORIGINS);
        assert_eq!(flow.loans.len(), N_LOANS);

        let after_build = arena.used();
        let f = must_ok(facts(&flow, alloc), "facts converge inside bounded bump");
        let after_facts = arena.used();
        let facts_bytes = after_facts - after_build;

        let rec = must_ok(check_body(&flow, alloc), "full check converges inside bounded bump");
        let total_used = arena.used();

        std::println!(
            "borrow_bump(tier2={force_tier_two}): stmts={} blocks={} origins={} loans={} facts_bytes={} total_used={} / {}",
            flow.stmts.len(),
            flow.blocks.len(),
            flow.origins,
            flow.loans.len(),
            facts_bytes,
            total_used,
            BUDGET,
        );

        // Dense statement-grain `live` (2*20_000 × 1000 bits = 5.12 MiB) + `active`
        // (20_000 × 500 bits = 1.28 MiB) alone would take 6.40 MiB!
        // Block-grain `Facts` must stay well under 1 MiB.
        assert!(
            facts_bytes < 1024 * 1024,
            "expected block-grain facts to use < 1 MiB, used {facts_bytes} bytes"
        );
        assert!(
            total_used < BUDGET,
            "total bump usage {total_used} exceeded budget {BUDGET}"
        );
        assert!(rec.moves.is_empty());
        if force_tier_two {
            assert_eq!(rec.borrows.len(), 1, "expected 1 invalidated loan, got {:?}", rec.borrows);
            assert_eq!(rec.loan_parts.len(), 1);
            assert!(rec.proof.is_none());
        } else {
            assert!(rec.borrows.is_empty(), "expected clean flow, got {:?}", rec.borrows);
            assert_eq!(rec.proof.map(|p| p.tier()), Some(1));
        }
        // Keep `f` alive until after measuring to ensure `facts` wasn't optimized away.
        assert!(f.is_live(&flow, Point::start(Stmt(0)), ph_a));
    }
}

/// The refinement: cross-block filtered + delta-from-default `inits` (both adaptive dense mode and
/// forced-sparse `BlockBits` mode) and `check_moves_with_inits` match the dense statement-level
/// reference oracle bit-for-bit across randomized CFGs (branches, loops, entry back-edges,
/// unreachable blocks, partial field moves, overwrites, drops, `StorageLive`/`StorageDead`, and
/// multi-word > 64 place counts).
#[test]
fn sparse_and_filtered_inits_match_dense_oracle() {
    use crate::moves::{check_moves_with_inits, inits_with_sparse};

    let check_case = |t: &Tape, plant: Plant| -> Result<(), Broke> {
        let wide = t.one_in(6, "wide_places");
        let locals = if wide {
            66 + must_ok(u32::try_from(t.below(10, "extra_locals")), "bounded draw fits u32")
        } else {
            2 + must_ok(u32::try_from(t.below(6, "locals")), "bounded draw fits u32")
        };
        let args = must_ok(u32::try_from(t.below(u64::from(locals.min(5)), "args")), "bounded draw fits u32");
        let alloc = crate::test_alloc();
        let mut b = FlowBuilder::new_in(locals, args, alloc);
        let mut places = with alloc = alloc { crate::guarded(cap::Vec::with_capacity(crate::wide(locals) + 8)) };
        with alloc = alloc { places.extend_from_iter((0..locals).map(Place)); }
        let max_proj_base = places.len().min(8);
        for _ in 0..t.below(6, "projections") {
            let parent = places[t.index(places.len().min(max_proj_base + 4), "parent")];
            let proj = match t.below(5, "proj") {
                0 => Proj::Field(0),
                1 => Proj::Field(1),
                2 => Proj::Deref,
                3 => Proj::DerefBox,
                _ => Proj::Index,
            };
            let marked = matches!(proj, Proj::Field(_)) && t.one_in(4, "drop_field");
            let p = b.project_marked(parent, proj, marked);
            if !places.iter().any(|&x| x == p) {
                with alloc = alloc { places.push(p); }
            }
        }
        let n_blocks = 1 + must_ok(usize::try_from(t.below(7, "blocks")), "bounded draw fits usize");
        let mut bbs = with alloc = alloc { crate::guarded(cap::Vec::with_capacity(n_blocks)) };
        with alloc = alloc { bbs.extend_from_iter((0..n_blocks).map(|_| b.block())); }
        let pick_place = |t: &Tape, label| {
            if wide && t.coin("high_word_place") {
                let lo = places.len().saturating_sub(12);
                places[lo + t.index(places.len() - lo, label)]
            } else {
                places[t.index(places.len().min(10), label)]
            }
        };
        let pick_op = |t: &Tape| match t.below(3, "op") {
            0 => Operand::Copy(pick_place(t, "copy")),
            1 => Operand::Move(pick_place(t, "move")),
            _ => Operand::Const,
        };
        for &bb in bbs.iter() {
            b.start(bb);
            for _ in 0..t.below(6, "stmts") {
                match t.below(7, "stmt_kind") {
                    0 | 1 => {
                        let dest = pick_place(t, "dest");
                        let op = pick_op(t);
                        b.assign(dest, op, S);
                    }
                    2 => {
                        let dest = pick_place(t, "agg_dest");
                        let o0 = pick_op(t);
                        let o1 = pick_op(t);
                        b.aggregate(dest, &[o0, o1], S);
                    }
                    3 => {
                        let dest = pick_place(t, "call_dest");
                        let o0 = pick_op(t);
                        b.call(&[o0], dest, S);
                    }
                    4 => {
                        let p = pick_place(t, "drop");
                        b.stmt(StmtKind::Drop(p), S);
                    }
                    5 => {
                        let l = Local(must_ok(
                            u32::try_from(t.below(u64::from(locals.min(10)), "stor")),
                            "bounded draw fits u32",
                        ));
                        let kind = if t.coin("dead") {
                            StmtKind::StorageDead(l)
                        } else {
                            StmtKind::StorageLive(l)
                        };
                        b.stmt(kind, S);
                    }
                    _ => {
                        let dest = pick_place(t, "bdest");
                        let of = pick_place(t, "bof");
                        let o = b.origin(false);
                        let _ = b.borrow(dest, BorrowKind::Shared, of, o, S);
                    }
                }
            }
            match t.below(5, "term") {
                0 => {
                    let _ = b.ret(S);
                }
                1 => {
                    let _ = b.stmt(StmtKind::Unreachable, S);
                }
                2 => {
                    let target = bbs[t.index(bbs.len(), "goto")];
                    let _ = b.goto(target, S);
                }
                3 => {
                    let on = pick_place(t, "switch_on");
                    let t0 = bbs[t.index(bbs.len(), "t0")];
                    let t1 = bbs[t.index(bbs.len(), "t1")];
                    let _ = b.switch(on, &[t0, t1], S);
                }
                _ => {
                    let r = bbs[t.index(bbs.len(), "resume")];
                    let c = bbs[t.index(bbs.len(), "cancel")];
                    let _ = b.stmt(StmtKind::Suspend { resume: r, cancel: c }, S);
                }
            }
        }
        let flow = finish(b);
        let (o_init, o_uninit, o_reached) = stmt_level_inits_oracle(&flow, plant);
        let exp_moves = stmt_level_check_moves_oracle(&flow, plant);

        for force_sparse in [false, true] {
            let st = inits_with_sparse(&flow, plant, force_sparse, alloc)
                .map_err(|e| Broke::Harness(format!("inits(sparse={force_sparse}, {plant:?}) bound: {e:?}")))?;
            let got_moves = check_moves_with_inits(&flow, &st, plant, alloc);
            if got_moves.as_slice() != exp_moves.as_slice() {
                return Err(Broke::Oracle(format!(
                    "moves mismatch (sparse={force_sparse}, {plant:?}): got {:?}, exp {:?}",
                    got_moves.as_slice(),
                    exp_moves.as_slice(),
                )));
            }
            for bi in 0..flow.blocks.len() {
                let blk = crate::flow::Block(crate::low32(bi));
                let start = crate::wide(flow.blocks[bi].start);
                if st.reached[bi] != o_reached[start] {
                    return Err(Broke::Oracle(format!(
                        "reached mismatch at bb{bi} (sparse={force_sparse}, {plant:?})"
                    )));
                }
                for p_idx in 0..flow.places.len() {
                    let p = Place(crate::low32(p_idx));
                    let got = st.block_entry_state(&flow, blk, p);
                    let exp = (o_init.get(start, p_idx), o_uninit.get(start, p_idx));
                    if got != exp {
                        return Err(Broke::Oracle(format!(
                            "block_entry_state mismatch at bb{bi} p{p_idx} (sparse={force_sparse}, {plant:?}): got {got:?}, exp {exp:?}"
                        )));
                    }
                }
            }
            // Check every statement × place for `drop_may_run` and `drop_kind` on compact flows
            // (and a dense subset on wide flows to keep sim cases fast).
            let check_places = if wide { flow.places.len().min(12) } else { flow.places.len() };
            for s_idx in 0..flow.stmts.len() {
                let s = Stmt(crate::low32(s_idx));
                for p_idx in 0..check_places {
                    let p = Place(crate::low32(p_idx));
                    let exp_may_run = o_reached[s_idx]
                        && (0..flow.places.len())
                            .any(|q| flow.is_prefix(p, Place(crate::low32(q))) && o_init.get(s_idx, q));
                    let exp_part_moved = (0..flow.places.len()).any(|q| {
                        let qp = Place(crate::low32(q));
                        qp != p && flow.is_prefix(p, qp) && o_uninit.get(s_idx, q)
                    });
                    let exp_kind = match (o_init.get(s_idx, p_idx), o_uninit.get(s_idx, p_idx)) {
                        (false, _) => DropKind::Nothing,
                        (true, true) => DropKind::Flag,
                        (true, false) if exp_part_moved => DropKind::Open,
                        (true, false) => DropKind::Static,
                    };
                    if st.drop_may_run(&flow, s, p) != exp_may_run {
                        return Err(Broke::Oracle(format!(
                            "drop_may_run mismatch at s{s_idx} p{p_idx} (sparse={force_sparse}, {plant:?})"
                        )));
                    }
                    if drop_kind(&flow, &st, s, p) != exp_kind {
                        return Err(Broke::Oracle(format!(
                            "drop_kind mismatch at s{s_idx} p{p_idx} (sparse={force_sparse}, {plant:?})"
                        )));
                    }
                }
            }
        }
        Ok(())
    };

    check(Config::cases(256), |t| -> Result<(), Broke> {
        check_case(t, Plant::None)?;
        if t.one_in(4, "check_planted") {
            check_case(t, Plant::MovesIntersect)?;
            check_case(t, Plant::OperandsAtEntry)?;
        }
        Ok(())
    });
}

/// Control for `sparse_and_filtered_inits_match_dense_oracle`: the oracle catches
/// `Plant::MovesIntersect` under forced-sparse mode.
#[test]
fn the_oracle_catches_sparse_moves_intersect() {
    use crate::moves::inits_with_sparse;

    let case = |t: &Tape, plant: Plant| -> Result<(), Broke> {
        let flow = random_flow(t);
        let (o_init, o_uninit, _) = stmt_level_inits_oracle(&flow, Plant::None);
        let st = inits_with_sparse(&flow, plant, true, crate::test_alloc())
            .map_err(|e| Broke::Harness(format!("{e:?}")))?;
        for bi in 0..flow.blocks.len() {
            let blk = crate::flow::Block(crate::low32(bi));
            let start = crate::wide(flow.blocks[bi].start);
            for p_idx in 0..flow.places.len() {
                let got = st.block_entry_state(&flow, blk, Place(crate::low32(p_idx)));
                let exp = (o_init.get(start, p_idx), o_uninit.get(start, p_idx));
                if got != exp {
                    return Err(Broke::Oracle(format!(
                        "block_entry_state mismatch at bb{bi} p{p_idx}: got {got:?}, exp {exp:?}"
                    )));
                }
            }
        }
        Ok(())
    };
    control(Config::cases(256), Plant::None, Plant::MovesIntersect, "block_entry_state mismatch", case);
}

/// Issue #2899 regression test: a 20,000-branch generated function (`if x == i { return i; }`,
/// both in borrow lowering's exact 5-block-per-branch shape with cross-block condition copies
/// AND a 3-block-per-branch no-`StorageDead` shape) must complete `inits()`, `check_moves()`, and
/// `check()` quickly and stay far below 32 MiB of frame scratch (down from `> 1 GiB` dense).
#[test]
fn twenty_thousand_branch_flow_stays_under_32_mib() {
    const N_BRANCHES: usize = 20_000;
    const LIMIT_BYTES: usize = 32 * 1024 * 1024;

    // Convert each half exactly before rounding the combined value to f64.
    let mib = |bytes: usize| {
        let high = must_ok(u32::try_from(crate::count64(bytes) >> 32), "high word fits u32");
        f64::from(high) * 4096.0 + f64::from(crate::low32(bytes)) / 1_048_576.0
    };

    // Shape A: Exact borrow lowering of `pub fn f(x: u32) -> u32 { if x == i { return i; } ...; 0 }`:
    // - 5 blocks per branch (`cond`, `te`, `fe`, `then_ret`, `next`) -> 100,001 blocks total.
    // - 3 locals per branch: 2 block-local inner temps (`lhs`, `rhs`, killed in `cond` -> Class 0)
    //   + 1 cross-block condition copy `c_i` (written in `cond`, `StorageDead(c_i)` in `te` and `fe` -> Class 2,
    //   20,000 tracked cross-block places across 100,001 blocks -> triggers sparse `BlockBits`!).
    // Dense `BlockBits` would need `2 * 100,001 * ceil(60,002/64) * 8 = 1.50 GiB` (> 1 GiB BODY_SCRATCH!).
    {
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
        let alloc = &arena;
        let locals = crate::low32(2 + N_BRANCHES * 3);
        let mut b = FlowBuilder::new_in(locals, 1, alloc);

        let scratch = Alloc::of(&arena);
        let mut b_cond = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES + 1)) };
        let mut b_te = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES)) };
        let mut b_fe = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES)) };
        let mut b_then = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES)) };
        with alloc = scratch {
            for _ in 0..N_BRANCHES {
                b_cond.push(b.block());
                b_te.push(b.block());
                b_fe.push(b.block());
                b_then.push(b.block());
            }
            b_cond.push(b.block()); // final `0; return` block
        }

        for i in 0..N_BRANCHES {
            let base = crate::low32(2 + i * 3);
            let (l_lhs, l_rhs, l_cond) = (Local(base), Local(base + 1), Local(base + 2));
            let (p_lhs, p_rhs, p_cond) = (Place(base), Place(base + 1), Place(base + 2));

            b.start(b_cond[i]);
            b.stmt(StmtKind::StorageLive(l_lhs), S);
            b.assign(p_lhs, Operand::Copy(Place(1)), S);
            b.stmt(StmtKind::StorageLive(l_rhs), S);
            b.assign(p_rhs, Operand::Const, S);
            b.stmt(StmtKind::StorageLive(l_cond), S);
            b.call(&[Operand::Move(p_lhs), Operand::Move(p_rhs)], p_cond, S);
            b.stmt(StmtKind::StorageDead(l_rhs), S);
            b.stmt(StmtKind::StorageDead(l_lhs), S);
            b.switch(p_cond, &[b_te[i], b_fe[i]], S);

            b.start(b_te[i]);
            b.stmt(StmtKind::StorageDead(l_cond), S);
            b.goto(b_then[i], S);

            b.start(b_then[i]);
            b.assign(Place(0), Operand::Const, S);
            b.ret(S);

            b.start(b_fe[i]);
            b.stmt(StmtKind::StorageDead(l_cond), S);
            b.goto(b_cond[i + 1], S);
        }
        b.start(b_cond[N_BRANCHES]);
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);

        let flow = must_ok(b.finish(), "20k-branch Shape A flow builds");
        assert_eq!(flow.blocks.len(), N_BRANCHES * 4 + 1);
        assert_eq!(flow.places.len(), crate::wide(locals));

        let after_build = arena.used();
        let t0 = std::time::Instant::now();
        let st = must_ok(inits(&flow, Plant::None, alloc), "20k-branch Shape A inits converges");
        let inits_elapsed = t0.elapsed();
        let after_inits = arena.used();
        let inits_bytes = after_inits - after_build;

        assert!(st.reached.iter().all(|&r| r), "all Shape A blocks reachable");
        assert!(st.is_sparse(), "Shape A must exercise sparse BlockBits path");
        assert_eq!(st.tracked_places(), N_BRANCHES, "Class-0 filtering must keep only the 20,000 cross-block condition copies");
        // Spot-check exact entry states: `c_i` is initialized at `te_i` & `fe_i`, uninit at `cond_{i+1}`.
        for i in [0usize, 1, 9_999, 19_999] {
            let p_cond = Place(crate::low32(2 + i * 3 + 2));
            assert_eq!(st.block_entry_state(&flow, b_cond[i], p_cond), (false, true));
            assert_eq!(st.block_entry_state(&flow, b_te[i], p_cond), (true, false));
            assert_eq!(st.block_entry_state(&flow, b_fe[i], p_cond), (true, false));
            assert_eq!(st.block_entry_state(&flow, b_cond[i + 1], p_cond), (false, true));
        }

        let moves = must_ok(check_moves(&flow, alloc), "20k-branch Shape A check_moves converges");
        let after_moves = arena.used();
        assert!(moves.is_empty(), "expected clean 20k-branch flow, got {} findings", moves.len());

        let rec = must_ok(check_body(&flow, alloc), "20k-branch Shape A full check converges");
        let after_check = arena.used();
        let check_bytes = after_check - after_moves;
        assert!(rec.moves.is_empty());
        assert!(rec.borrows.is_empty());
        assert_eq!(rec.proof.map(|p| p.tier()), Some(1));

        std::eprintln!(
            "issue_2899_shape_a: blocks={} places={} tracked={} sparse={} inits_bytes={} ({:.2} MiB) inits_ms={} check_bytes={} ({:.2} MiB)",
            flow.blocks.len(),
            flow.places.len(),
            st.tracked_places(),
            st.is_sparse(),
            inits_bytes,
            mib(inits_bytes),
            inits_elapsed.as_millis(),
            check_bytes,
            mib(check_bytes),
        );
        assert!(
            inits_bytes < LIMIT_BYTES,
            "Shape A inits used {inits_bytes} bytes (>= 32 MiB limit)"
        );
        assert!(
            check_bytes < LIMIT_BYTES,
            "Shape A full check used {check_bytes} bytes (>= 32 MiB limit)"
        );
    }

    // Shape B: 20,000 branches with NO `StorageDead` on per-branch temps (Class-1 single-block escape).
    {
        let arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
        let alloc = &arena;
        let locals = crate::low32(2 + N_BRANCHES * 2);
        let mut b = FlowBuilder::new_in(locals, 1, alloc);

        let scratch = Alloc::of(&arena);
        let mut b_cond = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES + 1)) };
        let mut b_then = with alloc = scratch { crate::guarded(cap::Vec::with_capacity(N_BRANCHES)) };
        with alloc = scratch {
            for _ in 0..N_BRANCHES {
                b_cond.push(b.block());
                b_then.push(b.block());
            }
            b_cond.push(b.block());
        }

        for i in 0..N_BRANCHES {
            let base = crate::low32(2 + i * 2);
            let (p_tmp, p_cond) = (Place(base), Place(base + 1));
            b.start(b_cond[i]);
            b.assign(p_tmp, Operand::Copy(Place(1)), S);
            b.call(&[Operand::Copy(p_tmp)], p_cond, S);
            b.switch(p_cond, &[b_then[i], b_cond[i + 1]], S);

            b.start(b_then[i]);
            b.assign(Place(0), Operand::Const, S);
            b.ret(S);
        }
        b.start(b_cond[N_BRANCHES]);
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);

        let flow = must_ok(b.finish(), "20k-branch Shape B flow builds");
        let after_build = arena.used();
        let t0 = std::time::Instant::now();
        let st = must_ok(inits(&flow, Plant::None, alloc), "20k-branch Shape B inits converges");
        let inits_elapsed = t0.elapsed();
        let after_inits = arena.used();
        let inits_bytes = after_inits - after_build;

        assert_eq!(st.tracked_places(), 0, "Class-1 single-block escape must track 0 cross-block columns");
        let moves = must_ok(check_moves(&flow, alloc), "20k-branch Shape B check_moves converges");
        assert!(moves.is_empty());
        assert_eq!(st.block_entry_state(&flow, b_cond[0], Place(3)), (false, true));
        assert_eq!(st.block_entry_state(&flow, b_then[0], Place(3)), (true, false));

        std::eprintln!(
            "issue_2899_shape_b: blocks={} places={} tracked={} inits_bytes={} ({:.2} MiB) inits_ms={}",
            flow.blocks.len(),
            flow.places.len(),
            st.tracked_places(),
            inits_bytes,
            mib(inits_bytes),
            inits_elapsed.as_millis(),
        );
        assert!(
            inits_bytes < LIMIT_BYTES,
            "Shape B inits used {inits_bytes} bytes (>= 32 MiB limit)"
        );
    }
}

#[test]
fn future_out_borrow_does_not_retarget_a_parameter() {
    let a = crate::test_alloc();
    let mut b = FlowBuilder::new_in(4, 1, a);
    let entry = b.block();
    let origin = b.origin(false);
    let r = Place(1);
    let x = Place(2);
    b.start(entry);
    b.call(&[Operand::Move(r)], Place(3), S);
    b.assign(Place(0), Operand::Copy(x), S);
    b.borrow(r, BorrowKind::Out, x, origin, S);
    b.ret(S);
    let flow = must_ok(b.finish(), "valid parameter flow");
    let findings = must_ok(check_moves(&flow, a), "move check");
    assert!(findings.iter().any(|f| f.kind == MoveFindingKind::UseOfMoved && f.place == x));
}

#[test]
fn parameter_copy_invalidates_a_local_out_target() {
    let a = crate::test_alloc();
    let mut b = FlowBuilder::new_in(5, 1, a);
    let entry = b.block();
    let origin = b.origin(false);
    let x = Place(2);
    let r = Place(3);
    b.start(entry);
    b.borrow(r, BorrowKind::Out, x, origin, S);
    b.assign(r, Operand::Copy(Place(1)), S);
    b.call(&[Operand::Move(r)], Place(4), S);
    b.assign(Place(0), Operand::Copy(x), S);
    b.ret(S);
    let flow = must_ok(b.finish(), "valid copy flow");
    let findings = must_ok(check_moves(&flow, a), "move check");
    assert!(findings.iter().any(|f| f.kind == MoveFindingKind::UseOfMoved && f.place == x));
}

#[test]
fn out_borrow_reaches_the_end_of_a_reverse_order_alias_chain() {
    let a = crate::test_alloc();
    let mut b = FlowBuilder::new_in(16, 0, a);
    let entry = b.block();
    let first = b.block();
    let origin = b.origin(false);
    let x = Place(1);
    b.start(entry);
    b.borrow(Place(2), BorrowKind::Out, x, origin, S);
    b.goto(first, S);

    // Emit the twelve edges in reverse storage order. Execution still moves 2 -> 3 -> ... -> 14.
    let mut next = b.block();
    b.start(next);
    b.call(&[Operand::Move(Place(14))], Place(15), S);
    b.assign(Place(0), Operand::Move(x), S);
    b.ret(S);
    for src in (2u32..14).rev() {
        let block = if src == 2 { first } else { b.block() };
        b.start(block);
        b.assign(Place(src + 1), Operand::Move(Place(src)), S);
        b.goto(next, S);
        next = block;
    }
    let flow = must_ok(b.finish(), "valid alias chain");
    let findings = must_ok(check_moves(&flow, a), "move check");
    assert!(findings.is_empty(), "unexpected move findings: {findings:?}");
}

#[test]
fn out_parameter_requires_initialization_on_every_return_path() {
    use crate::cert::{FlowCertError, certify_flow};
    #[derive(Clone, Copy, Debug)]
    enum Arm {
        Skip,
        Write,
        Forward,
        ViaTemp,
        Abandon,
        MoveOut,
        FieldOnly,
    }
    use Arm::{Abandon, FieldOnly, Forward, MoveOut, Skip, ViaTemp, Write};

    let alloc = crate::test_alloc();
    let dst = Place(1);
    let tmp = Place(3);
    // A pure wrapper or empty body can reach finish() without projecting *dst.
    for (project, left, right, valid) in [
        (false, Skip, Skip, false),
        (true, Skip, Skip, false),
        (true, Write, Skip, false),
        (true, Forward, Skip, false),
        (true, Write, Abandon, false),
        (true, Write, MoveOut, false),
        (true, Write, FieldOnly, false),
        (true, Write, Write, true),
        (true, Write, Forward, true),
        (true, Forward, ViaTemp, true),
        (false, Forward, ViaTemp, true),
    ] {
        let mut b = FlowBuilder::new_in(4, 2, alloc);
        b.mark_out_param(Local(1));
        if project {
            b.project(dst, Proj::Deref);
        }
        let entry = b.block();
        let yes = b.block();
        let no = b.block();
        let join = b.block();
        b.start(entry);
        b.assign(Place(0), Operand::Const, S);
        b.switch(Place(2), &[yes, no], S);
        for (block, arm) in [(yes, left), (no, right)] {
            b.start(block);
            match arm {
                Skip => {}
                Write | MoveOut => {
                    let p = b.project(dst, Proj::Deref);
                    b.assign(p, Operand::Const, S);
                    if matches!(arm, MoveOut) {
                        b.assign(tmp, Operand::Move(p), S);
                    }
                }
                FieldOnly => {
                    let p = b.project(dst, Proj::Deref);
                    let field = b.project(p, Proj::Field(0));
                    b.project(p, Proj::Field(1));
                    b.assign(field, Operand::Const, S);
                }
                Forward => {
                    b.call(&[Operand::Move(dst)], Place(0), S);
                }
                ViaTemp | Abandon => {
                    b.assign(tmp, Operand::Move(dst), S);
                    if matches!(arm, ViaTemp) {
                        b.call(&[Operand::Move(tmp)], Place(0), S);
                    }
                }
            }
            b.goto(join, S);
        }
        b.start(join);
        let ret = b.ret(S);
        let flow = must_ok(b.finish(), "out parameter branches");
        let findings = must_ok(check_moves(&flow, alloc), "move check");
        let cert = with alloc = alloc { certify_flow(&flow) };
        if valid {
            assert!(findings.is_empty(), "{project} {left:?} {right:?}: {findings:?}");
            let (_witness, _proof) = must_ok(cert, "both arms initialize the pointee");
        } else {
            assert!(
                findings.iter().any(|f| f.at == Point::start(ret)
                    && f.kind == MoveFindingKind::UseOfMoved
                    && flow.place(f.place).local == Local(1)),
                "{project} {left:?} {right:?}: {findings:?}"
            );
            // The verifier can reject a forbidden move or partial assignment before Return.
            if matches!(right, MoveOut | FieldOnly) {
                assert!(cert.is_err());
            } else {
                assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: ret.0, local: 1 }));
            }
        }
    }
}

#[test]
fn moving_an_out_pointer_preserves_the_pointee_state() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for read_first in [false, true] {
        let mut b = FlowBuilder::new_in(3, 1, alloc);
        b.mark_out_param(Local(1));
        let y = Place(2);
        let pointee = b.project(y, Proj::Deref);
        let entry = b.block();
        b.start(entry);
        b.assign(y, Operand::Move(Place(1)), S);
        let access = if read_first {
            let read = b.assign(Place(0), Operand::Copy(pointee), S);
            // The call fulfills the return obligation, but comes too late for the read.
            b.call(&[Operand::Move(y)], Place(0), S);
            read
        } else {
            let write = b.assign(pointee, Operand::Const, S);
            b.assign(Place(0), Operand::Copy(pointee), S);
            write
        };
        b.ret(S);
        let flow = must_ok(b.finish(), "moved out pointer");
        let findings = must_ok(check_moves(&flow, alloc), "move check");
        let cert = with alloc = alloc { certify_flow(&flow) };
        if read_first {
            assert!(findings.iter().any(|f| f.at == Point::start(access)
                && f.place == pointee && f.kind == MoveFindingKind::UseOfMoved));
            assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: access.0, local: 2 }));
        } else {
            assert!(findings.is_empty(), "{findings:?}");
            let (_witness, _proof) = must_ok(cert, "write through y initializes caller storage");
        }
    }
}

#[test]
fn ending_out_parameter_storage_preserves_the_callers_obligation() {
    use crate::cert::{FlowCertError, certify_flow, verify_safety_witness};

    let alloc = crate::test_alloc();
    for write in [false, true] {
        let mut b = FlowBuilder::new_in(2, 1, alloc);
        b.mark_out_param(Local(1));
        let p = b.project(Place(1), Proj::Deref);
        let entry = b.block();
        b.start(entry);
        b.assign(Place(0), Operand::Const, S);
        if write {
            b.assign(p, Operand::Const, S);
        }
        let dead = b.stmt(StmtKind::StorageDead(Local(1)), S);
        let ret = b.ret(S);
        let flow = must_ok(b.finish(), "out parameter scope exit");
        let findings = must_ok(check_moves(&flow, alloc), "move check");
        let cert = with alloc = alloc { certify_flow(&flow) };
        if write {
            assert!(findings.is_empty(), "{findings:?}");
            let (mut witness, _proof) = must_ok(cert, "caller storage survives the parameter");
            assert!(witness.is_place_uninit(ret, Place(1)));
            witness.set_place_uninit(ret, Place(1), false);
            assert_eq!(
                verify_safety_witness(&flow, &witness),
                Err(FlowCertError::EdgeNotPreserved { from: dead.0, to: ret.0, kind: "uninit" })
            );
        } else {
            assert!(findings.iter().any(|f| f.at == Point::start(ret) && f.kind == MoveFindingKind::UseOfMoved));
            assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: ret.0, local: 1 }));
        }
    }
}

#[test]
fn return_witness_cannot_claim_an_omitted_out_write() {
    use crate::cert::{FlowCertError, certify_flow, verify_safety_witness};

    let alloc = crate::test_alloc();
    let build = |write: bool| {
        let mut b = FlowBuilder::new_in(3, 2, alloc);
        b.mark_out_param(Local(1));
        let p = b.project(Place(1), Proj::Deref);
        let entry = b.block();
        b.start(entry);
        b.assign(Place(0), Operand::Const, S);
        let last = b.assign(if write { p } else { Place(2) }, Operand::Const, S);
        let ret = b.ret(S);
        (must_ok(b.finish(), "same dimensions"), p, last, ret)
    };
    let (good, p, last, ret) = build(true);
    let (bad, _, _, _) = build(false);
    // Replaying the good witness claims a cleared pointee bit at Return on the bad edge.
    let (witness, _proof) = must_ok(with alloc = alloc { certify_flow(&good) }, "out write");
    assert!(witness.is_place_uninit(last, p));
    assert!(!witness.is_place_uninit(ret, p));
    assert_eq!(
        verify_safety_witness(&bad, &witness),
        Err(FlowCertError::EdgeNotPreserved { from: last.0, to: ret.0, kind: "uninit" })
    );
}

#[test]
fn sequential_out_calls_use_the_definition_reaching_each_call() {
    let a = crate::test_alloc();
    let (x, y, r) = (Place(1), Place(2), Place(3));
    for second_call in [false, true] {
        let mut b = FlowBuilder::new_in(4, 0, a);
        let entry = b.block();
        let exit = b.block();
        let origin = b.origin(false);
        b.start(entry);
        b.borrow(r, BorrowKind::Out, x, origin, S);
        b.call(&[Operand::Move(r)], Place(0), S);
        let between = if second_call {
            let second = b.origin(false);
            b.borrow(r, BorrowKind::Out, y, second, S);
            b.call(&[Operand::Move(r)], Place(0), S)
        } else {
            b.assign(r, Operand::Const, S)
        };
        b.goto(exit, S);
        b.start(exit);
        b.assign(Place(0), Operand::Copy(x), S);
        if second_call {
            b.assign(Place(0), Operand::Copy(y), S);
        }
        b.ret(S);
        let flow = must_ok(b.finish(), "sequential out calls");
        let st = must_ok(inits(&flow, Plant::None, a), "initialization states");
        assert_eq!(st.place_state_at(&flow, entry, between, x), (true, false));
        assert_eq!(st.place_state_at(&flow, entry, between, y), (false, true));
        let findings = must_ok(check_moves(&flow, a), "move check");
        assert!(findings.is_empty(), "{findings:?}");
    }
}

#[test]
fn conflicting_out_targets_do_not_initialize_either_place() {
    let a = crate::test_alloc();
    let (x, y, r) = (Place(2), Place(3), Place(4));
    for other_out in [false, true] {
        let mut b = FlowBuilder::new_in(5, 1, a);
        let entry = b.block();
        let left = b.block();
        let right = b.block();
        let join = b.block();
        let ox = b.origin(false);
        let oy = b.origin(false);
        b.start(entry);
        b.switch(Place(1), &[left, right], S);
        b.start(left);
        b.borrow(r, BorrowKind::Out, x, ox, S);
        b.goto(join, S);
        b.start(right);
        if other_out {
            b.borrow(r, BorrowKind::Out, y, oy, S);
        } else {
            b.assign(r, Operand::Const, S);
        }
        b.goto(join, S);
        b.start(join);
        b.call(&[Operand::Move(r)], Place(0), S);
        b.assign(Place(0), Operand::Copy(x), S);
        b.assign(Place(0), Operand::Copy(y), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "merged out calls");
        let findings = must_ok(check_moves(&flow, a), "move check");
        for p in [x, y] {
            assert!(findings.iter().any(|f| f.kind == MoveFindingKind::UseOfMoved && f.place == p));
        }
    }
}

#[test]
fn mutably_borrowing_an_out_reference_invalidates_its_call_target() {
    let a = crate::test_alloc();
    let (x, r) = (Place(1), Place(2));
    for kind in [BorrowKind::Mut, BorrowKind::TwoPhase, BorrowKind::Out] {
        let mut b = FlowBuilder::new_in(4, 0, a);
        let entry = b.block();
        let ox = b.origin(false);
        let or = b.origin(false);
        b.start(entry);
        b.borrow(r, BorrowKind::Out, x, ox, S);
        b.borrow(Place(3), kind, r, or, S);
        b.call(&[Operand::Move(r)], Place(0), S);
        b.assign(Place(0), Operand::Copy(x), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "escaped out reference");
        let findings = must_ok(check_moves(&flow, a), "move check");
        assert!(findings.iter().any(|f| f.kind == MoveFindingKind::UseOfMoved && f.place == x));
    }
}

#[test]
fn extracting_an_out_pointer_from_an_aggregate_cannot_hide_an_uninitialized_read() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for by_move in [false, true] {
        let mut b = FlowBuilder::new_in(5, 0, alloc);
        let (x, r, tuple, y) = (Place(1), Place(2), Place(3), Place(4));
        let field = b.project(tuple, Proj::Field(0));
        let star = b.project(y, Proj::Deref);
        let origin = b.origin(false);
        let entry = b.block();
        b.start(entry);
        b.borrow(r, BorrowKind::Out, x, origin, S);
        b.aggregate(tuple, &[Operand::Move(r), Operand::Const], S);
        b.assign(y, if by_move { Operand::Move(field) } else { Operand::Copy(field) }, S);
        let read = b.assign(Place(0), Operand::Copy(star), S);
        b.ret(S);
        let flow = finish(b);
        assert_eq!(kinds(&flow), [(read, star, MoveFindingKind::UseOfMoved)]);
        let cert = with alloc = alloc { certify_flow(&flow) };
        assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 4 }));
    }
}

#[test]
fn indirect_store_preserves_out_pointer_provenance() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(6, 0, alloc);
    let (x, y, slot, r, t) = (Place(1), Place(2), Place(3), Place(4), Place(5));
    let dest = b.project(r, Proj::Deref);
    let src = b.project(t, Proj::Deref);
    let ox = b.origin(false);
    let os = b.origin(false);
    let entry = b.block();
    b.start(entry);
    b.borrow(y, BorrowKind::Out, x, ox, S);
    b.borrow(r, BorrowKind::Out, slot, os, S);
    b.assign(dest, Operand::Move(y), S);
    b.assign(t, Operand::Move(slot), S);
    let read = b.assign(Place(0), Operand::Copy(src), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(read, src, MoveFindingKind::UseOfMoved)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 5 }));
}

#[test]
fn aliased_dynamic_index_overlaps_a_moved_element() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(3, 1, alloc);
    let (x, r) = (Place(1), Place(2));
    let first = b.project(x, Proj::ConstantIndex { offset: 0, min_length: 1, from_end: false });
    let index = b.project(x, Proj::Index);
    let _mapped = b.project(index, Proj::Field(0));
    let star = b.project(r, Proj::Deref);
    let alias_index = b.project(star, Proj::Index);
    let field = b.project(alias_index, Proj::Field(0));
    let origin = b.origin(false);
    let entry = b.block();
    b.start(entry);
    b.borrow(r, BorrowKind::Out, x, origin, S);
    b.assign(Place(0), Operand::Move(first), S);
    let read = b.assign(Place(0), Operand::Copy(field), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(read, field, MoveFindingKind::UseOfMoved)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 2 }));
}

#[test]
fn reborrowed_out_call_reinitializes_the_original_alias() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for reinit in [false, true] {
        let mut b = FlowBuilder::new_in(4, 0, alloc);
        let (x, r, s) = (Place(1), Place(2), Place(3));
        let star = b.project(r, Proj::Deref);
        let origin = b.origin(false);
        let entry = b.block();
        b.start(entry);
        b.borrow(r, BorrowKind::Out, x, origin, S);
        b.assign(star, Operand::Const, S);
        b.stmt(StmtKind::Drop(star), S);
        if reinit {
            let second = b.origin(false);
            b.borrow(s, BorrowKind::Out, star, second, S);
            b.call(&[Operand::Move(s)], Place(0), S);
        }
        let read = b.assign(Place(0), Operand::Copy(star), S);
        b.ret(S);
        let flow = finish(b);
        let cert = with alloc = alloc { certify_flow(&flow) };
        if reinit {
            assert!(kinds(&flow).is_empty());
            let (_witness, _proof) = must_ok(cert, "the call initialized x through s");
        } else {
            assert_eq!(kinds(&flow), [(read, star, MoveFindingKind::UseOfMoved)]);
            assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 2 }));
        }
    }
}

#[test]
fn dropping_an_aliased_field_preserves_its_sibling() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    for tracked in [false, true] {
        let mut b = FlowBuilder::new_in(3, 0, alloc);
        let (x, r) = (Place(1), Place(2));
        let star = b.project(r, Proj::Deref);
        let field = b.project(star, Proj::Field(0));
        let first = if tracked { Some(b.project(x, Proj::Field(0))) } else { None };
        let sibling = b.project(x, Proj::Field(1));
        let origin = b.origin(false);
        let entry = b.block();
        b.start(entry);
        b.borrow(r, BorrowKind::Out, x, origin, S);
        b.assign(star, Operand::Const, S);
        let partial = b.stmt(StmtKind::Drop(field), S);
        b.assign(Place(0), Operand::Copy(sibling), S);
        let whole = b.stmt(StmtKind::Drop(x), S);
        b.ret(S);
        let flow = finish(b);
        let st = must_ok(inits(&flow, Plant::None, alloc), "initialization states");
        assert_eq!(st.place_state_at(&flow, entry, whole, x), (true, false));
        assert_eq!(st.place_state_at(&flow, entry, whole, sibling), (true, false));
        let cert = with alloc = alloc { certify_flow(&flow) };
        if let Some(first) = first {
            assert_eq!(drop_kind(&flow, &st, whole, x), DropKind::Open);
            assert!(kinds(&flow).is_empty());
            let (witness, _proof) = must_ok(cert, "sibling remains initialized");
            assert!(witness.is_place_uninit(whole, first));
            assert!(!witness.is_place_uninit(whole, sibling));
            assert!(!witness.is_place_uninit(whole, x));
        } else {
            assert_eq!(kinds(&flow), [(partial, field, MoveFindingKind::UseOfMoved)]);
            assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: partial.0, local: 2 }));
        }
    }
}

#[test]
fn dropping_through_a_moved_out_parameter_requires_the_pointer() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(3, 1, alloc);
    b.mark_out_param(Local(1));
    let dst = b.project(Place(1), Proj::Deref);
    let replacement = b.project(Place(2), Proj::Deref);
    let entry = b.block();
    b.start(entry);
    b.assign(dst, Operand::Const, S);
    b.assign(Place(2), Operand::Move(Place(1)), S);
    let drop = b.stmt(StmtKind::Drop(dst), S);
    b.assign(replacement, Operand::Const, S);
    b.assign(Place(0), Operand::Const, S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(drop, Place(1), MoveFindingKind::UseOfMoved)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: drop.0, local: 1 }));
}

#[test]
fn dropping_a_boxed_field_checks_the_moved_box_prefix() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(2, 1, alloc);
    let pointer = b.project(Place(1), Proj::Field(0));
    let boxed = b.project(pointer, Proj::DerefBox);
    let field = b.project(boxed, Proj::Field(0));
    let entry = b.block();
    b.start(entry);
    b.assign(Place(0), Operand::Move(pointer), S);
    let drop = b.stmt(StmtKind::Drop(field), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(drop, pointer, MoveFindingKind::UseOfMoved)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: drop.0, local: 1 }));
}

#[test]
fn dropping_an_out_alias_keeps_the_targets_origins_live() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let (source, guard, alias) = (Place(1), Place(2), Place(3));
    let star = b.project(alias, Proj::Deref);
    let inner = b.origin(false);
    let outer = b.origin(false);
    b.mentions(2, inner);
    b.mentions(3, outer);
    let entry = b.block();
    let exit = b.block();
    b.start(entry);
    b.assign(Place(0), Operand::Const, S);
    let loan = b.borrow(guard, BorrowKind::Shared, source, inner, S);
    b.borrow(alias, BorrowKind::Out, guard, outer, S);
    let dead = b.stmt(StmtKind::StorageDead(Local(1)), S);
    b.goto(exit, S);
    b.start(exit);
    b.stmt(StmtKind::Drop(star), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(invalidated(&flow), [(dead, loan)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::LoanConflict { point: dead.0, loan: loan.0 }));
}

#[test]
fn indirect_drop_reads_the_pointers_no_drop_origin() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let (x, r, y) = (Place(1), Place(2), Place(3));
    let star = b.project(r, Proj::Deref);
    let out = b.origin(false);
    let shared = b.origin(false);
    b.mentions_no_drop(2, out);
    b.mentions(3, shared);
    let entry = b.block();
    b.start(entry);
    let loan = b.borrow(r, BorrowKind::Out, x, out, S);
    let other = b.borrow(y, BorrowKind::Shared, x, shared, S);
    b.stmt(StmtKind::Drop(star), S);
    b.assign(Place(0), Operand::Copy(y), S);
    b.ret(S);
    let flow = finish(b);
    let conflict = flow.loan(other).at;
    assert_eq!(invalidated(&flow), [(conflict, loan)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::LoanConflict { point: conflict.0, loan: loan.0 }));
}

#[test]
fn ambiguous_out_writes_cannot_hide_a_linear_obligation() {
    use crate::cert::{FlowCertError, certify_flow_with_linear};

    let alloc = crate::test_alloc();
    for call in [false, true] {
        let mut b = FlowBuilder::new_in(5, 1, alloc);
        let (x, y, r) = (Place(2), Place(3), Place(4));
        let star = b.project(r, Proj::Deref);
        let entry = b.block();
        let left = b.block();
        let right = b.block();
        let join = b.block();
        b.start(entry);
        b.assign(Place(0), Operand::Const, S);
        b.switch(Place(1), &[left, right], S);
        for (branch, target) in [(left, x), (right, y)] {
            let origin = b.origin(false);
            b.start(branch);
            b.borrow(r, BorrowKind::Out, target, origin, S);
            b.goto(join, S);
        }
        b.start(join);
        let expected = if call {
            let write = b.call(&[Operand::Move(r)], Place(0), S);
            FlowCertError::LinearLeakAtExit { point: write.0, local: 2 }
        } else {
            let write = b.assign(star, Operand::Const, S);
            FlowCertError::UseAfterMoveOrUninit { point: write.0, local: 4 }
        };
        b.ret(S);
        let flow = finish(b);
        let cert = with alloc = alloc { certify_flow_with_linear(&flow, &[Local(2)]) };
        assert_eq!(cert.err(), Some(expected));
    }
}

#[test]
fn out_writes_create_linear_obligations_and_reject_overwrites() {
    use crate::cert::{FlowCertError, certify_flow_with_linear, verify_safety_witness};

    let alloc = crate::test_alloc();
    for call in [false, true] {
        for (overwrite, consume) in [(false, false), (true, true), (false, true)] {
            let mut b = FlowBuilder::new_in(3, 0, alloc);
            let (x, r) = (Place(1), Place(2));
            let star = b.project(r, Proj::Deref);
            let origin = b.origin(false);
            let entry = b.block();
            b.start(entry);
            b.assign(Place(0), Operand::Const, S);
            if overwrite {
                b.assign(x, Operand::Const, S);
            }
            b.borrow(r, BorrowKind::Out, x, origin, S);
            let write = if call {
                b.call(&[Operand::Move(r)], Place(0), S)
            } else {
                b.assign(star, Operand::Const, S)
            };
            let next = if consume { b.assign(Place(0), Operand::Move(x), S) } else { b.ret(S) };
            if consume {
                b.ret(S);
            }
            let flow = finish(b);
            let cert = with alloc = alloc { certify_flow_with_linear(&flow, &[Local(1)]) };
            if overwrite || !consume {
                let point = if overwrite { write.0 } else { next.0 };
                assert_eq!(cert.err(), Some(FlowCertError::LinearLeakAtExit { point, local: 1 }));
            } else {
                let (mut witness, _proof) = must_ok(cert, "consumed output");
                assert!(witness.is_linear_live(next, Local(1)));
                witness.set_linear_live(next, Local(1), false);
                assert_eq!(
                    verify_safety_witness(&flow, &witness),
                    Err(FlowCertError::EdgeNotPreserved { from: write.0, to: next.0, kind: "linear_live" })
                );
            }
        }
    }
}

#[test]
fn fresh_storage_for_an_escaped_reference_can_initialize_an_out_target() {
    use crate::cert::certify_flow;

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(4, 0, alloc);
    let (x, r) = (Place(1), Place(2));
    let old = b.origin(false);
    let escape = b.origin(false);
    let fresh = b.origin(false);
    let entry = b.block();
    let exit = b.block();
    b.start(entry);
    b.borrow(r, BorrowKind::Out, x, old, S);
    b.borrow(Place(3), BorrowKind::Mut, r, escape, S);
    b.stmt(StmtKind::StorageDead(Local(2)), S);
    b.goto(exit, S);
    b.start(exit);
    b.stmt(StmtKind::StorageLive(Local(2)), S);
    b.borrow(r, BorrowKind::Out, x, fresh, S);
    b.call(&[Operand::Move(r)], Place(0), S);
    b.assign(Place(0), Operand::Copy(x), S);
    b.ret(S);
    let flow = finish(b);
    assert!(kinds(&flow).is_empty());
    let (_witness, _proof) = must_ok(with alloc = alloc { certify_flow(&flow) }, "fresh reference");
}

#[test]
fn out_ref_caller_and_callee_definite_init_moves() {
    let a = crate::test_alloc();

    // 1. Caller: `let x: T; let r = &out x; init(r); use(x);` — ZERO `UseOfMoved` findings!
    {
        let mut b = FlowBuilder::new_in(4, 0, a);
        let bb0 = b.block();
        let o = b.origin(false);
        b.start(bb0);
        b.stmt(StmtKind::StorageLive(Local(1)), S); // x (uninit)
        b.stmt(StmtKind::StorageLive(Local(2)), S); // r: &out T
        b.borrow(Place(2), BorrowKind::Out, Place(1), o, S);
        b.call(&[Operand::Move(Place(2))], Place(3), S); // init(r) -> x is now definitely initialized!
        b.stmt(StmtKind::StorageDead(Local(2)), S);
        b.assign(Place(0), Operand::Move(Place(1)), S); // use(x) succeeds!
        b.stmt(StmtKind::StorageDead(Local(1)), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "valid caller flow");
        let findings = must_ok(crate::moves::check_moves(&flow, a), "move check");
        assert!(findings.is_empty(), "caller `&out x` init must have zero move findings, got: {findings:?}");
    }

    // 2. Callee: `fn init(dst: &out T)` — reading `*dst` before write fails; first-write Drop is
    //    `DropKind::Nothing` (no garbage drop!), second-write Drop is `DropKind::Static`!
    {
        let mut b = FlowBuilder::new_in(3, 1, a);
        b.mark_out_param(Local(1));
        let star_dst = b.project(Place(1), Proj::Deref);
        let bb0 = b.block();
        b.start(bb0);
        let first_drop = b.stmt(StmtKind::Drop(star_dst), S); // before first write: uninit!
        b.assign(star_dst, Operand::Const, S); // *dst = v1
        let second_drop = b.stmt(StmtKind::Drop(star_dst), S); // before overwrite: init!
        b.assign(star_dst, Operand::Const, S); // *dst = v2
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);
        let flow = must_ok(b.finish(), "valid callee flow");
        let st = must_ok(crate::moves::inits(&flow, crate::record::Plant::None, a), "inits");
        assert_eq!(
            crate::moves::drop_kind(&flow, &st, first_drop, star_dst),
            crate::moves::DropKind::Nothing,
            "first write to `*dst` must see Uninit (no drop of garbage)"
        );
        assert_eq!(
            crate::moves::drop_kind(&flow, &st, second_drop, star_dst),
            crate::moves::DropKind::Static,
            "second overwrite of `*dst` must see Init (drop old value)"
        );
    }

    // 3. Callee negative control: reading `*dst` before initialization MUST report `UseOfMoved`.
    {
        let mut b = FlowBuilder::new_in(2, 1, a);
        b.mark_out_param(Local(1));
        let star_dst = b.project(Place(1), Proj::Deref);
        let bb0 = b.block();
        b.start(bb0);
        b.assign(Place(0), Operand::Copy(star_dst), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "valid bad callee flow");
        let findings = must_ok(crate::moves::check_moves(&flow, a), "move check");
        assert!(
            findings.iter().any(|f| f.kind == crate::moves::MoveFindingKind::UseOfMoved && f.place == star_dst),
            "uninit read of `*dst` must report UseOfMoved, got: {findings:?}"
        );
    }
}

#[test]
fn polonius_proj_fields_disjoint_views_pass_and_overlapping_conflict() {
    use crate::view_borrows::FieldMask;

    let build = |second_mask: FieldMask, second_kind: BorrowKind| {
        // Local(1) = self: &mut S, Local(2) = r1 (keeps L0 live), Local(3) = r2
        let mut b = FlowBuilder::new_in(4, 1, crate::test_alloc());
        let o1 = b.origin(false);
        let o2 = b.origin(false);
        b.mentions(2, o1);
        b.mentions(3, o2);
        let star_self = b.project(Place(1), Proj::Deref);
        let p_a = b.project_fields(star_self, FieldMask::bit(0));
        let p_second = b.project_fields(star_self, second_mask);
        let bb = b.block();
        b.start(bb);
        b.borrow(Place(2), BorrowKind::Shared, p_a, o1, S);
        b.borrow(Place(3), second_kind, p_second, o2, S);
        // Keep both references live across both borrows.
        b.assign(Place(0), Operand::Copy(Place(2)), S);
        b.assign(Place(0), Operand::Copy(Place(3)), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "valid flow");
        must_ok(crate::check(&flow, crate::test_alloc()), "check succeeds")
    };

    // Disjoint: `&self.{a}` (bit 0) + `&mut self.{b}` (bit 1) -> CLEAN!
    let disjoint = build(FieldMask::bit(1), BorrowKind::Mut);
    assert!(disjoint.borrows.is_empty(), "disjoint views must pass borrowck: {:?}", disjoint.borrows);

    // Overlapping shared + shared on bit 0 -> CLEAN!
    let shared_overlap = build(FieldMask::bit(0), BorrowKind::Shared);
    assert!(shared_overlap.borrows.is_empty(), "shared overlapping views must pass: {:?}", shared_overlap.borrows);

    // Empty view `&self.{}` + `&mut self.{a}` -> CLEAN!
    let empty_overlap = build(FieldMask::EMPTY, BorrowKind::Mut);
    assert!(empty_overlap.borrows.is_empty(), "empty view must conflict with nothing: {:?}", empty_overlap.borrows);

    // Conflicting: `&self.{a}` (bit 0) + `&mut self.{a, b}` (bits 0|1) -> REJECTED!
    let conflict = build(FieldMask::bit(0).union(FieldMask::bit(1)), BorrowKind::Mut);
    assert_eq!(conflict.borrows.len(), 1, "overlapping shared+mut views must conflict: {:?}", conflict.borrows);
}

/// Regression for rustc's nested-index / slice-pattern UAF soundness bug:
/// `let mut arr = [[Box::new(42)]]; let alias = &mut arr[0][{ let [row] = arr; drop(row); 0 }];`
/// Moving `arr[0 of 1]` (`ConstantIndex`) and then borrowing `arr[_][_]` (`Index`) MUST report
/// `MoveFindingKind::UseOfMoved`, because `ConstantIndex` and `Index` overlap on `arr`.
/// Likewise `Subslice` moved out then `Index` borrowed MUST report `UseOfMoved`, while
/// disjoint `ConstantIndex { offset: 0 }` moved out then `ConstantIndex { offset: 1 }` borrowed
/// remains valid with zero findings.
#[test]
fn constant_index_and_subslice_move_then_index_borrow_is_use_of_moved() {
    let alloc = crate::test_alloc();
    let sp = Span { lo: 0, hi: 0 };

    // Case 1: `let [row] = arr; &mut arr[0][0];` (ConstantIndex -> Index overlap)
    {
        let mut b = FlowBuilder::new_in(3, 0, alloc);
        let o0 = b.origin(false);
        b.mentions(0, o0);
        let blk = b.block();
        b.start(blk);
        let p_arr = Place(1);
        let p_row = Place(2);
        let p_alias = Place(0);
        let p_ci0 = b.project(
            p_arr,
            Proj::ConstantIndex { offset: 0, min_length: 1, from_end: false },
        );
        let p_idx0 = b.project(p_arr, Proj::Index);
        let p_idx00 = b.project(p_idx0, Proj::Index);

        b.assign(p_arr, Operand::Const, sp);
        b.assign(p_row, Operand::Move(p_ci0), sp);
        let _ = b.borrow(p_alias, BorrowKind::Mut, p_idx00, o0, sp);
        b.ret(sp);

        let flow = must_ok(b.finish(), "valid flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(
            rec.moves.iter().any(|f| f.kind == crate::moves::MoveFindingKind::UseOfMoved),
            "ConstantIndex move followed by Index borrow MUST be rejected as UseOfMoved, got {:?}",
            rec.moves
        );
        assert!(rec.proof.is_none(), "UAF flow must not receive a Checked proof");
    }

    // Case 2: `let [rest @ ..] = arr; &mut arr[0];` (Subslice -> Index overlap)
    {
        let mut b = FlowBuilder::new_in(3, 0, alloc);
        let o0 = b.origin(false);
        b.mentions(0, o0);
        let blk = b.block();
        b.start(blk);
        let p_arr = Place(1);
        let p_rest = Place(2);
        let p_alias = Place(0);
        let p_sub = b.project(
            p_arr,
            Proj::Subslice { from: 0, to: 1, from_end: false },
        );
        let p_idx = b.project(p_arr, Proj::Index);

        b.assign(p_arr, Operand::Const, sp);
        b.assign(p_rest, Operand::Move(p_sub), sp);
        let _ = b.borrow(p_alias, BorrowKind::Mut, p_idx, o0, sp);
        b.ret(sp);

        let flow = must_ok(b.finish(), "valid flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(
            rec.moves.iter().any(|f| f.kind == crate::moves::MoveFindingKind::UseOfMoved),
            "Subslice move followed by Index borrow MUST be rejected as UseOfMoved, got {:?}",
            rec.moves
        );
    }

    // Case 3: disjoint `ConstantIndex { offset: 0 }` moved out, then `ConstantIndex { offset: 1 }` borrowed -> CLEAN!
    {
        let mut b = FlowBuilder::new_in(3, 0, alloc);
        let o0 = b.origin(false);
        b.mentions(0, o0);
        let blk = b.block();
        b.start(blk);
        let p_arr = Place(1);
        let p_e0 = Place(2);
        let p_alias = Place(0);
        let p_ci0 = b.project(
            p_arr,
            Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false },
        );
        let p_ci1 = b.project(
            p_arr,
            Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false },
        );

        b.assign(p_arr, Operand::Const, sp);
        b.assign(p_e0, Operand::Move(p_ci0), sp);
        let _ = b.borrow(p_alias, BorrowKind::Mut, p_ci1, o0, sp);
        b.ret(sp);

        let flow = must_ok(b.finish(), "valid flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(
            rec.moves.is_empty(),
            "disjoint ConstantIndex[0] move and ConstantIndex[1] borrow must remain clean, got {:?}",
            rec.moves
        );
        assert!(rec.proof.is_some());
        assert!(
            rec.proof.and_then(|p| p.tcb_proof()).is_some(),
            "clean flow must carry an independent TCB FlowSafetyProof"
        );
    }
}

/// Zero-drift exhaustive verification of the REAL compiler function `crate::loans::constant_disjoint`
/// against concrete array cell membership across every array length `len in 1..=6` and every pair
/// of `(ConstantIndex, Subslice, Index)` projections. Editing a single character of `loans.rs:87-97`
/// to introduce an unsound disjointness claim immediately fails this test.
#[test]
fn zero_drift_exhaustive_constant_disjoint_soundness_over_real_loans_fn() {
    use core::ops::Range;

    fn cells_of(p: Proj, len: u32) -> Option<Range<u32>> {
        match p {
            Proj::ConstantIndex { offset, min_length, from_end: false } => {
                if len < min_length || offset >= len {
                    return None;
                }
                Some(offset..(offset + 1))
            }
            Proj::ConstantIndex { offset, min_length, from_end: true } => {
                if len < min_length || offset == 0 || offset > len {
                    return None;
                }
                let idx = len - offset;
                Some(idx..(idx + 1))
            }
            Proj::Subslice { from, to, from_end: false } => {
                if from > to || to > len {
                    return None;
                }
                Some(from..to)
            }
            Proj::Subslice { from, to, from_end: true } => {
                if to > len || from > len - to {
                    return None;
                }
                Some(from..(len - to))
            }
            Proj::Index => Some(0..len),
            Proj::Field(_) | Proj::Fields(_) | Proj::Deref | Proj::DerefBox | Proj::Downcast(_) => None,
        }
    }

    let mut projs = std::vec::Vec::new();
    projs.push(Proj::Index);
    for min_length in 1u32..=6 {
        for offset in 0u32..min_length {
            projs.push(Proj::ConstantIndex { offset, min_length, from_end: false });
        }
        for offset in 1u32..=min_length {
            projs.push(Proj::ConstantIndex { offset, min_length, from_end: true });
        }
    }
    for from in 0u32..=6 {
        for to in from..=6 {
            projs.push(Proj::Subslice { from, to, from_end: false });
        }
        for to in 0u32..=(6 - from) {
            projs.push(Proj::Subslice { from, to, from_end: true });
        }
    }

    let mut pairs_checked = 0u64;
    let mut disjoint_pairs = 0u64;
    for &x in &projs {
        for &y in &projs {
            pairs_checked += 1;
            let says_disjoint = crate::loans::constant_disjoint(x, y);
            // Symmetry check on the real function.
            assert_eq!(
                says_disjoint,
                crate::loans::constant_disjoint(y, x),
                "constant_disjoint must be symmetric for {x:?} vs {y:?}"
            );
            if says_disjoint {
                disjoint_pairs += 1;
                for len in 1u32..=6 {
                    if let (Some(rx), Some(ry)) = (cells_of(x, len), cells_of(y, len)) {
                        for cell in 0..len {
                            assert!(
                                !(rx.contains(&cell) && ry.contains(&cell)),
                                "SOUNDNESS BUG IN loans::constant_disjoint: claimed disjoint for {x:?} and {y:?}, \
                                 but both contain cell {cell} at len={len} (rx={rx:?}, ry={ry:?})"
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(pairs_checked > 5_000);
    assert!(disjoint_pairs > 1_000);
}

/// Proves that even if the untrusted analyzer (`moves.rs`) has a planted soundness bug
/// (`Plant::OperandsAtEntry`), the independent zero-search TCB verifier `cert::certify_flow`
/// still catches the unsafe double-move and refuses to certify it.
#[test]
fn tcb_verifier_catches_planted_bug_in_untrusted_analyzer() {
    let alloc = crate::test_alloc();
    let sp = Span { lo: 0, hi: 0 };
    let mut b = FlowBuilder::new_in(2, 1, alloc);
    let blk = b.block();
    b.start(blk);
    // Double-move in a single statement: `_0 = (move _1, move _1)`.
    b.aggregate(Place(0), &[Operand::Move(Place(1)), Operand::Move(Place(1))], sp);
    b.ret(sp);
    let flow = must_ok(b.finish(), "valid flow");

    // 1. With Plant::OperandsAtEntry, the untrusted analyzer misses the double-move.
    let planted_rec = must_ok(
        crate::record::check_planted(&flow, crate::record::Plant::OperandsAtEntry, alloc),
        "check",
    );
    assert!(planted_rec.moves.is_empty(), "planted control hides finding in untrusted moves.rs");

    // 2. The independent TCB verifier STILL catches it — proving moves.rs is NOT in the TCB!
    assert!(
        with alloc = alloc { crate::cert::certify_flow(&flow).is_err() },
        "independent TCB verifier MUST reject double-move regardless of untrusted moves.rs"
    );

    // 3. Normal `check` rejects it AND never mints `Checked`.
    let real_rec = must_ok(crate::record::check(&flow, alloc), "check");
    assert!(!real_rec.moves.is_empty());
    assert!(real_rec.proof.is_none());
}

/// Rule 23 causal test: large synthetic body with 1,000+ sequential drop-origin locals and
/// shared borrows stays strictly linear (no O(B^2 * |dl|) Class-1 DFS explosion, no
/// O(len * |case3_dls|) drop-liveness sweep, and 64-bit word-parallel loan filtering skips
/// all 1,000 `Shared` loans on read accesses in O(1) word checks).
#[test]
fn linear_scaling_large_drop_and_borrow_body_and_bit_parallel_loan_mask() {
    let alloc = crate::test_alloc();
    let sp = Span { lo: 0, hi: 0 };

    // 1. 1,024 sequential `let` bindings carrying drop-live origins in one large block plus
    //    shared borrows & reads on local 1.
    const N: usize = 1024;
    let locals = crate::low32(2 + N);
    let mut b = FlowBuilder::new_in(locals, 1, alloc);
    let mut origins = Vec::with_capacity(N);
    for i in 0..N {
        let o = b.origin(false);
        b.mentions(crate::low32(2 + i), o);
        origins.push(o);
    }
    let bb0 = b.block();
    let bb1 = b.block();
    b.start(bb0);
    let mut long_loans = Vec::with_capacity(N + 1);
    for i in 0..N {
        let p = Place(crate::low32(2 + i));
        let l = b.borrow(p, BorrowKind::Shared, Place(1), origins[i], sp);
        long_loans.push((1usize, l));
        // Read local 1 while `i + 1` shared borrows are live.
        b.assign(Place(0), Operand::Copy(Place(1)), sp);
    }
    // One mutable borrow at the end of bb0 after all shared borrows are dropped.
    let mut_o = b.origin(false);
    for i in (0..N).rev() {
        b.stmt(StmtKind::Drop(Place(crate::low32(2 + i))), sp);
    }
    let mut_loan = b.borrow(Place(0), BorrowKind::Mut, Place(1), mut_o, sp);
    long_loans.push((1usize, mut_loan));
    b.goto(bb1, sp);
    b.start(bb1);
    b.ret(sp);

    let flow = must_ok(b.finish(), "valid large flow");
    let rec = must_ok(crate::record::check(&flow, alloc), "large body borrow check converges");
    assert!(rec.moves.is_empty(), "expected 0 move errors");
    assert!(rec.borrows.is_empty(), "expected 0 borrow errors");

    // 2. Causal proof of 64-bit word-parallel skipping in `LocalLoanBitTable`:
    //    with 1,024 Shared loans + 1 Mut loan on local 1, a read access (`write = false`)
    //    visits ONLY the 1 Mut loan instead of scanning all 1,025 loans!
    let mut table = crate::loans::LocalLoanBitTable::new_in(&flow, &long_loans, false, alloc);
    let mut read_visited = 0usize;
    let mut saw_mut = false;
    table.for_each_candidate(1, false, |_, loan| {
        read_visited += 1;
        if loan == mut_loan {
            saw_mut = true;
        }
        true
    });
    assert_eq!(read_visited, 1, "read access must skip all 1,024 Shared loans via 64-bit mut_words mask");
    assert!(saw_mut);

    // Clearing the single Mut slot makes subsequent read accesses visit 0 loans.
    let mut mut_slot = None;
    table.for_each_candidate(1, false, |slot, loan| {
        if loan == mut_loan {
            mut_slot = Some(slot);
        }
        true
    });
    table.clear_slot(1, must_some(mut_slot, "mut slot"));
    let mut after_clear = 0usize;
    table.for_each_candidate(1, false, |_, _| {
        after_clear += 1;
        true
    });
    assert_eq!(after_clear, 0);

    // 3. Multi-block CFG (256 blocks x 128 drop-origin locals) proving Class-1 exclusion keeps
    //    `init_tracked_block` O(1) via `BlockBits` (no O(B^2 * |dl|) `single_block_entry_state` DFS).
    const NB: usize = 256;
    const NDL: usize = 128;
    let mut mb = FlowBuilder::new_in(crate::low32(2 + NDL), 1, alloc);
    let mut dl_origins = Vec::with_capacity(NDL);
    for i in 0..NDL {
        let o = mb.origin(false);
        mb.mentions(crate::low32(2 + i), o);
        dl_origins.push(o);
    }
    let mut bbs = Vec::with_capacity(NB);
    for _ in 0..NB {
        bbs.push(mb.block());
    }
    for bi in 0..NB {
        mb.start(bbs[bi]);
        if bi < NDL {
            let p = Place(crate::low32(2 + bi));
            mb.stmt(StmtKind::Drop(p), sp);
            mb.borrow(p, BorrowKind::Shared, Place(1), dl_origins[bi], sp);
        } else {
            mb.assign(Place(0), Operand::Copy(Place(1)), sp);
        }
        if bi + 1 < NB {
            mb.goto(bbs[bi + 1], sp);
        } else {
            mb.ret(sp);
        }
    }
    let mflow = must_ok(mb.finish(), "valid multi-block flow");
    let minits = must_ok(crate::moves::inits(&mflow, crate::record::Plant::None, alloc), "multi-block inits");
    assert!(minits.tracked_places() >= NDL, "drop-origin locals with Drop must stay in BlockBits, never Class-1");
    let mrec = must_ok(crate::record::check(&mflow, alloc), "multi-block borrow check converges");
    assert!(mrec.moves.is_empty());
    assert!(mrec.borrows.is_empty());
}

/// Match guard fake shallow borrow (`BorrowKind::Shallow`) over a scrutinee whose variant payload
/// is already mutably borrowed by a `ref mut` pattern binding (`miniz_oxide` `CallbackOut::Buf(ref
/// mut cb) if cb.out_buf.len() ...`):
/// - POSITIVE: `cb = &mut (*self as Buf).0` followed by `fake = &shallow (*self)`, reading through
///   `cb` in the guard, `FakeUse(fake)`, and writing through `cb` in the arm body -> accepted AND
///   certified by `cert::certify_flow`.
/// - NEGATIVE 1: writing `*self` during the guard while `fake = &shallow (*self)` is live -> MUST
///   be rejected by both `check` and `cert::certify_flow`.
/// - NEGATIVE 2: real discriminant `Switch` on `*self` while `cb = &mut (*self as Buf).0` is live
///   -> MUST still be rejected (`E0503`), proving only erased fake borrows skip the issuance read.
#[test]
fn shallow_fake_borrow_allows_pattern_ref_mut_but_blocks_guard_writes() {
    let alloc = crate::test_alloc();
    let sp = Span { lo: 0, hi: 0 };

    // POSITIVE: `cb = &mut (*_1 as V0).0; fake = &shallow (*_1); _ = *cb; fake = fake; *cb = const;`
    {
        let mut b = FlowBuilder::new_in(5, 1, alloc);
        let deref_self = b.project(Place(1), Proj::Deref);
        let variant_buf = b.project(deref_self, Proj::Downcast(0));
        let payload = b.project(variant_buf, Proj::Field(0));
        let cb_deref = b.project(Place(2), Proj::Deref);
        let o_cb = b.origin(false);
        let o_fake = b.origin(false);
        b.mentions(2, o_cb);
        b.mentions(3, o_fake);
        let bb = b.block();
        b.start(bb);
        b.borrow(Place(2), BorrowKind::Mut, payload, o_cb, sp);
        b.borrow(Place(3), BorrowKind::Shallow, deref_self, o_fake, sp);
        // Guard reads through `cb`, then `FakeUse(fake)`.
        b.assign(Place(4), Operand::Copy(cb_deref), sp);
        b.assign(Place(3), Operand::Copy(Place(3)), sp);
        // Arm body mutates through `cb`.
        b.assign(cb_deref, Operand::Const, sp);
        b.assign(Place(0), Operand::Const, sp);
        b.ret(sp);
        let flow = must_ok(b.finish(), "valid positive flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(
            rec.moves.is_empty() && rec.borrows.is_empty(),
            "POSITIVE: ref mut + &shallow guard must pass: moves={:?} borrows={:?}",
            rec.moves,
            rec.borrows,
        );
        assert!(rec.proof.is_some(), "POSITIVE: check must mint Checked proof");
        assert!(with alloc = alloc { crate::cert::certify_flow(&flow).is_ok() }, "POSITIVE: TCB verifier must certify");
    }

    // NEGATIVE 1: guard writes `*self` while `&shallow (*self)` is live (no `ref mut` binding at all).
    {
        let mut b = FlowBuilder::new_in(4, 1, alloc);
        let deref_self = b.project(Place(1), Proj::Deref);
        let o_fake = b.origin(false);
        b.mentions(2, o_fake);
        let bb = b.block();
        b.start(bb);
        b.borrow(Place(2), BorrowKind::Shallow, deref_self, o_fake, sp);
        // Guard mutates `*self` before `FakeUse(fake)`.
        b.assign(deref_self, Operand::Const, sp);
        b.assign(Place(2), Operand::Copy(Place(2)), sp);
        b.assign(Place(0), Operand::Const, sp);
        b.ret(sp);
        let flow = must_ok(b.finish(), "valid negative1 flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(!rec.borrows.is_empty(), "NEGATIVE 1: writing scrutinee while &shallow is live must fail");
        assert!(with alloc = alloc { crate::cert::certify_flow(&flow).is_err() }, "NEGATIVE 1: TCB verifier must reject");
    }

    // NEGATIVE 2: real `Switch` on `*self` while `cb = &mut (*self as V0).0` is live -> MUST fail.
    {
        let mut b = FlowBuilder::new_in(4, 1, alloc);
        let deref_self = b.project(Place(1), Proj::Deref);
        let variant_buf = b.project(deref_self, Proj::Downcast(0));
        let payload = b.project(variant_buf, Proj::Field(0));
        let cb_deref = b.project(Place(2), Proj::Deref);
        let o_cb = b.origin(false);
        b.mentions(2, o_cb);
        let bb0 = b.block();
        let bb1 = b.block();
        b.start(bb0);
        b.borrow(Place(2), BorrowKind::Mut, payload, o_cb, sp);
        b.switch(deref_self, &[bb1], sp);
        b.start(bb1);
        b.assign(cb_deref, Operand::Const, sp);
        b.assign(Place(0), Operand::Const, sp);
        b.ret(sp);
        let flow = must_ok(b.finish(), "valid negative2 flow");
        let rec = must_ok(crate::record::check(&flow, alloc), "check");
        assert!(!rec.borrows.is_empty(), "NEGATIVE 2: Switch on *self while payload is mutably borrowed must fail");
        assert!(with alloc = alloc { crate::cert::certify_flow(&flow).is_err() }, "NEGATIVE 2: TCB verifier must reject");
    }
}

#[test]
fn flow_certificate_requires_a_write_before_reading_an_out_pointee() {
    use crate::cert::{FlowCertError, certify_flow, verify_safety_witness};

    let alloc = crate::test_alloc();
    for write_first in [false, true] {
        let mut b = FlowBuilder::new_in(2, 1, alloc);
        b.mark_out_param(Local(1));
        let pointee = b.project(Place(1), Proj::Deref);
        let bb = b.block();
        b.start(bb);
        if write_first {
            b.assign(pointee, Operand::Const, S);
        }
        let read = b.assign(Place(0), Operand::Copy(pointee), S);
        b.ret(S);
        let flow = must_ok(b.finish(), "valid out parameter flow");
        let result = with alloc = alloc { certify_flow(&flow) };
        if write_first {
            let (mut witness, _proof) = must_ok(result, "write initializes the pointee");
            assert!(!witness.is_place_uninit(flow.entry(), Place(1)));
            assert!(witness.is_place_uninit(flow.entry(), pointee));
            assert!(!witness.is_place_uninit(read, pointee));

            witness.set_place_uninit(flow.entry(), pointee, false);
            assert_eq!(
                verify_safety_witness(&flow, &witness),
                Err(FlowCertError::EntryInvariantViolated { local: 1 })
            );
        } else {
            assert_eq!(result.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 1 }));
        }
    }
}

#[test]
fn flow_certificate_applies_storage_dead_after_all_places_are_initialized() {
    use crate::cert::{certify_flow, verify_safety_witness};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(2, 1, alloc);
    let bb0 = b.block();
    let bb1 = b.block();
    let bb2 = b.block();
    b.start(bb0);
    b.assign(Place(0), Operand::Const, S);
    b.switch(Place(1), &[bb1, bb2], S);
    b.start(bb1);
    b.stmt(StmtKind::StorageDead(Local(1)), S);
    let dead = b.ret(S);
    b.start(bb2);
    let live = b.ret(S);
    let flow = must_ok(b.finish(), "valid branching flow");

    let (witness, proof) = must_ok(with alloc = alloc { certify_flow(&flow) }, "both branches certify");
    assert!(witness.is_place_uninit(dead, Place(1)));
    assert!(!witness.is_place_uninit(live, Place(1)));
    assert_eq!(verify_safety_witness(&flow, &witness), Ok(proof));
}

#[test]
fn shared_borrow_of_out_reference_does_not_allow_uninitialized_double_deref() {
    use crate::cert::{FlowCertError, certify_flow};

    let alloc = crate::test_alloc();
    let mut b = FlowBuilder::new_in(4, 0, alloc);
    let (x, r, s) = (Place(1), Place(2), Place(3));
    let star_s = b.project(s, Proj::Deref);
    let star_star_s = b.project(star_s, Proj::Deref);
    let o_out = b.origin(false);
    let o_ref = b.origin(false);
    let entry = b.block();
    b.start(entry);
    b.borrow(r, BorrowKind::Out, x, o_out, S);
    b.borrow(s, BorrowKind::Shared, r, o_ref, S);
    let read = b.assign(Place(0), Operand::Copy(star_star_s), S);
    b.ret(S);
    let flow = finish(b);
    assert_eq!(kinds(&flow), [(read, star_star_s, MoveFindingKind::UseOfMoved)]);
    let cert = with alloc = alloc { certify_flow(&flow) };
    assert_eq!(cert.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: read.0, local: 3 }));
}
