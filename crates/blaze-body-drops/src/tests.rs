//! Drop elaboration's tests, in blaze-body's text form: a body in, the elaborated body out,
//! compared as text; every output verifies, and a path checker (`first_bad_drop`) walks every
//! path of it to a bounded depth and finds no place dropped twice, dropped while moved out, or
//! dropped uninitialized. A planted bug (a flag not cleared at a move) is caught by that checker.
//!
//! Types are handles: t0 `()`, t1 `bool`, t2 a type with drop glue, t3 a struct of four t2
//! fields, t4 `u32`, t5 a type parameter.

// Rust's `alloc`, so the tests name no Rust `std` path (bstd's test surface is not built: S5b).
use alloc::alloc::Global;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use blaze_body::body::{ExprId, ItemKey, List, Mutbl, PTy, PatId};
use blaze_body::{
    Block, BlockKind, Body, BodyBuilder, BorrowKind, Callee, CalleeId, ConstKind, Local, LocalDecl,
    LocalKind, Operand, Place, Proj, Role, Span, Stmt, StmtKind, Unwind, Value, Verified, verify,
};

use crate::{
    DropFacts, DropState, DropWithCallee, DropWithContextPass, DropWithPlan, ElabError, Field,
    NeedsDrop, Part, PartState, Plant, elaborate_planted,
};

/// A table of answers: the state at each drop row, and the types that need no drop or are
/// generic (every other type needs drop).
struct Facts {
    at: &'static [(u32, DropState<'static>)],
    no_drop: &'static [u32],
    generic: &'static [u32],
}

impl DropFacts for Facts {
    fn at(&self, drop: Stmt) -> DropState<'_> {
        match self.at.iter().find(|(s, _)| *s == drop.0) {
            Some((_, d)) => *d,
            None => panic!("the table has no answer for the drop at {drop}"),
        }
    }

    fn needs_drop(&self, ty: PTy) -> NeedsDrop {
        if self.no_drop.contains(&ty.0) {
            NeedsDrop::No
        } else if self.generic.contains(&ty.0) {
            NeedsDrop::Generic
        } else {
            NeedsDrop::Yes
        }
    }

    fn bool_ty(&self) -> PTy {
        PTy(1)
    }
}

fn print<A: core::alloc::Allocator + Copy>(b: &Body<A>) -> String {
    let mut out = String::new();
    blaze_body::print(&b.view(), &mut out).expect("a built body prints");
    out
}

fn test_alloc() -> impl core::alloc::Allocator + Copy {
    Global
}

fn try_run<F: DropFacts>(text: &str, facts: &F, plant: Plant) -> Result<Body<Global>, crate::ElabError> {
    let a = Default::default();
    let input = blaze_body::parse(text, a).unwrap_or_else(|e| panic!("{e:?} in:\n{text}"));
    let v = verify(&input).unwrap_or_else(|e| panic!("the input is refused: {e:?}:\n{text}"));
    elaborate_planted(v, facts, a, plant)
}

fn run(text: &str, facts: &Facts, plant: Plant) -> Body<Global> {
    let out = try_run(text, facts, plant).unwrap_or_else(|e| panic!("elaboration failed: {e:?}"));
    if let Err(e) = verify(&out) {
        panic!("the output is refused: {e:?}:\n{}", print(&out));
    }
    out
}

/// Elaborates `text`, which must give `want`, with no bad drop on any path.
fn check(text: &str, facts: &Facts, want: &str) {
    let out = run(text, facts, Plant::None);
    assert_eq!(print(&out), want);
    assert_eq!(first_bad_drop(&out), None, "in:\n{want}");
}

const UNINIT: u8 = 0;
const INIT: u8 = 1;
const MOVED: u8 = 2;
const DROPPED: u8 = 3;
const DEPTH: u32 = 64;

fn name(v: Verified<'_>, p: Place) -> String {
    let row = v.place(p);
    match (row.parent, row.proj) {
        (Some(up), Some(Proj::Field { index, .. })) => format!("{}.{index}", name(v, up)),
        (Some(up), Some(_)) => format!("{}.?", name(v, up)),
        _ => format!("{}", row.local),
    }
}

fn value_operands(v: Verified<'_>, value: Value) -> Vec<Operand> {
    match value {
        Value::Use(o) | Value::Unary { operand: o, .. } | Value::Cast { operand: o, .. } => vec![o],
        Value::Repeat { operand, .. } => vec![operand],
        Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => vec![lhs, rhs],
        Value::Aggregate { operands, .. } => v.ops(operands).collect(),
        _ => vec![],
    }
}

/// Walks every path of `out` from its entry, `DEPTH` blocks deep, tracking each place's state
/// (initialized, moved out, dropped, uninitialized: moves.rs's transfer, with a place covering
/// its parts) and each drop flag's value (a switch on a known flag takes only its case). The
/// first drop of a place some part of which is not initialized is the answer.
fn first_bad_drop(out: &Body<Global>) -> Option<String> {
    let v = verify(out).expect("the output verifies");
    let places = v.places();
    let under = move |p: Place| (0..places).map(Place).filter(move |&q| v.is_prefix(p, q));
    let set = |st: &mut Vec<u8>, p: Place, to: u8| {
        for q in under(p) {
            st[q.index()] = to;
        }
    };
    let moved = |st: &mut Vec<u8>, o: Operand| {
        if let Operand::Move(p) = o {
            set(st, p, MOVED);
        }
    };
    let mut start = vec![UNINIT; places as usize];
    for q in 0..places {
        let l = v.place(Place(q)).local.0;
        if l >= 1 && l <= v.args() {
            start[q as usize] = INIT;
        }
    }
    let mut stack = vec![(Block(0), start, vec![None::<bool>; v.locals() as usize], 0u32)];
    while let Some((block, mut st, mut fl, depth)) = stack.pop() {
        if depth >= DEPTH {
            continue;
        }
        let row = v.block(block);
        for s in row.stmts.start..row.stmts.end - 1 {
            match v.stmt(Stmt(s)).kind {
                StmtKind::Assign { dest, value } => {
                    for o in value_operands(v, value) {
                        moved(&mut st, o);
                    }
                    set(&mut st, dest, INIT);
                    let l = v.place(dest).local;
                    if let Value::Use(Operand::Const(c)) = value
                        && let LocalKind::DropFlag(_) = v.local(l).kind
                        && let ConstKind::Scalar { bits } = v.konst(c).kind
                    {
                        fl[l.index()] = Some(bits != 0);
                    }
                }
                StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => set(&mut st, v.local_place(l), UNINIT),
                _ => {}
            }
        }
        let t = v.terminator(block);
        let next = depth + 1;
        match v.stmt(t).kind {
            StmtKind::Goto(b) => stack.push((b, st, fl, next)),
            StmtKind::Switch { on, cases, otherwise } => {
                let known = match on {
                    Operand::Copy(p) if v.place(p).parent.is_none() => fl[v.place(p).local.index()],
                    _ => None,
                };
                let taken: Vec<Block> = match known {
                    Some(b) => vec![v.cases(cases).find(|c| c.0 == u128::from(b)).map_or(otherwise, |c| c.1)],
                    None => v.cases(cases).map(|c| c.1).chain([otherwise]).collect(),
                };
                for b in taken {
                    stack.push((b, st.clone(), fl.clone(), next));
                }
            }
            StmtKind::Call { callee, args, dest, target, unwind } => {
                if let Callee::Value(o) = v.callee(callee) {
                    moved(&mut st, o);
                }
                for o in v.ops(args) {
                    moved(&mut st, o);
                }
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), next));
                }
                if let (Some(d), Some(b)) = (dest, target) {
                    set(&mut st, d, INIT);
                    stack.push((b, st, fl, next));
                }
            }
            StmtKind::Drop { place, target, unwind } => {
                for q in under(place) {
                    let why = match st[q.index()] {
                        INIT => continue,
                        MOVED => "while moved out",
                        DROPPED => "twice",
                        _ => "uninitialized",
                    };
                    return Some(format!("{} dropped {why} at {t}", name(v, place)));
                }
                set(&mut st, place, DROPPED);
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), next));
                }
                stack.push((target, st, fl, next));
            }
            StmtKind::Assert { target, unwind, .. } => {
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), next));
                }
                stack.push((target, st, fl, next));
            }
            StmtKind::Suspend { resume, cancel } => {
                stack.push((cancel, st.clone(), fl.clone(), next));
                stack.push((resume, st, fl, next));
            }
            StmtKind::InlineAsm { target, unwind, .. } => {
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), next));
                }
                if let Some(b) = target {
                    stack.push((b, st, fl, next));
                }
            }
            _ => {}
        }
    }
    None
}

const ALWAYS: &str = "\
local _0: t0 return
local _1: t2 binding pat0
bb0:
  live _1
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  drop _1 then bb2 unwind continue
bb2:
  dead _1
  return
";

/// Prints "drops: a local dropped on every path keeps its one drop".
#[test]
fn a_local_dropped_on_every_path_keeps_its_drop() {
    let facts = Facts { at: &[(2, DropState::Init)], no_drop: &[], generic: &[] };
    check(ALWAYS, &facts, ALWAYS);
}

/// `let x = f(); if c { g(x) }; h();` with `h` unwinding: `x` is moved on one arm only.
const ONE_ARM: &str = "\
local _0: t0 return
local _1: t1 arg 0
local _2: t2 binding pat0
local _3: t0 temp e1 value
bb0:
  live _2
  call fn k1<0,0>() -> _2 then bb1 unwind continue
bb1:
  switch copy _1 [0 -> bb3] else bb2
bb2:
  call fn k2<0,0>(move _2) -> _3 then bb3 unwind continue
bb3:
  call fn k3<0,0>() -> _0 then bb4 unwind bb6
bb4:
  drop _2 then bb5 unwind continue
bb5:
  dead _2
  return
bb6 cleanup:
  drop _2 then bb7 unwind terminate
bb7 cleanup:
  resume
";

const ONE_ARM_FACTS: Facts = Facts { at: &[(5, DropState::Maybe), (8, DropState::Maybe)], no_drop: &[], generic: &[] };

/// Prints "drops: a local moved on one arm gets one flag, tested on both paths".
#[test]
fn a_local_moved_on_one_arm_gets_one_flag() {
    let want = "\
local _0: t0 return
local _1: t1 arg 0
local _2: t2 binding pat0
local _3: t0 temp e1 value
local _4: t1 flag _2 mut
const c0 = scalar 0x0: t1
const c1 = scalar 0x1: t1
bb0:
  _4 = const c0
  live _2
  _4 = const c0
  call fn k1<0,0>() -> _2 then bb8 unwind continue
bb8:
  _4 = const c1
  goto bb1
bb1:
  switch copy _1 [0 -> bb3] else bb2
bb2:
  _4 = const c0
  call fn k2<0,0>(move _2) -> _3 then bb3 unwind continue
bb3:
  call fn k3<0,0>() -> _0 then bb4 unwind bb6
bb4:
  switch copy _4 [0 -> bb5] else bb9
bb9:
  _4 = const c0
  drop _2 then bb5 unwind continue
bb5:
  dead _2
  _4 = const c0
  return
bb6 cleanup:
  switch copy _4 [0 -> bb7] else bb10
bb10 cleanup:
  _4 = const c0
  drop _2 then bb7 unwind terminate
bb7 cleanup:
  resume
";
    check(ONE_ARM, &ONE_ARM_FACTS, want);
}

/// Prints "drops: a forgotten clear at the move is caught: _2 dropped while moved out".
#[test]
fn a_flag_kept_at_the_move_is_caught() {
    let out = run(ONE_ARM, &ONE_ARM_FACTS, Plant::KeepFlagAtMove);
    let found = first_bad_drop(&out).expect("the checker catches the planted bug");
    assert!(found.starts_with("_2 dropped while moved out at "), "{found}");
}

const ALL_PATHS: &str = "\
local _0: t0 return
local _1: t2 binding pat0
local _2: t0 temp e1 value
bb0:
  live _1
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  call fn k2<0,0>(move _1) -> _2 then bb2 unwind continue
bb2:
  drop _1 then bb3 unwind continue
bb3:
  dead _1
  return
";

/// Prints "drops: a local moved on every path loses its drop and has no flag".
#[test]
fn a_local_moved_on_every_path_loses_its_drop() {
    let facts = Facts { at: &[(3, DropState::Uninit)], no_drop: &[], generic: &[] };
    let want = ALL_PATHS.replace("  drop _1 then bb3 unwind continue\n", "  goto bb3\n");
    check(ALL_PATHS, &facts, &want);
}

const PARTIAL: &str = "\
local _0: t0 return
local _1: t3 binding pat0
local _2: t0 temp e1 value
bb0:
  live _1
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  call fn k2<0,0>(move _1.1:t2) -> _2 then bb2 unwind continue
bb2:
  drop _1 then bb3 unwind continue
bb3:
  dead _1
  return
";

/// Listed out of order: the pass orders them. A `const`, so `&PARTS` is promoted to `'static`.
const PARTS: [Part<'static>; 3] = [
    Part { path: &[Field { index: 3, ty: PTy(2) }], state: PartState::Init },
    Part { path: &[Field { index: 0, ty: PTy(2) }], state: PartState::Init },
    Part { path: &[Field { index: 2, ty: PTy(2) }], state: PartState::Init },
];

/// Prints "drops: a struct with field 1 moved drops fields 0, 2, 3 in order, each landing
/// dropping the rest".
#[test]
fn a_partly_moved_struct_drops_the_rest_in_order_with_a_ladder() {
    let facts = Facts { at: &[(3, DropState::Partial(&PARTS))], no_drop: &[], generic: &[] };
    let want = "\
local _0: t0 return
local _1: t3 binding pat0
local _2: t0 temp e1 value
bb0:
  live _1
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  call fn k2<0,0>(move _1.1:t2) -> _2 then bb2 unwind continue
bb2:
  drop _1.0:t2 then bb4 unwind bb6
bb4:
  drop _1.2:t2 then bb5 unwind bb7
bb5:
  drop _1.3:t2 then bb3 unwind continue
bb6 cleanup:
  drop _1.2:t2 then bb7 unwind terminate
bb7 cleanup:
  drop _1.3:t2 then bb8 unwind terminate
bb8 cleanup:
  resume
bb3:
  dead _1
  return
";
    check(PARTIAL, &facts, want);
}

/// `let a = f(); let b = g();` with `g` unwinding into the scope's cleanup, which the lowering
/// wrote un-elaborated as "drop b, drop a".
const TWO: &str = "\
local _0: t0 return
local _1: t2 binding pat0
local _2: t2 binding pat1
bb0:
  live _1
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  live _2
  call fn k2<0,0>() -> _2 then bb2 unwind bb4
bb2:
  drop _2 then bb3 unwind bb5
bb3:
  drop _1 then bb6 unwind continue
bb4 cleanup:
  drop _2 then bb5 unwind terminate
bb5 cleanup:
  drop _1 then bb7 unwind terminate
bb6:
  dead _2
  dead _1
  return
bb7 cleanup:
  resume
";

/// Prints "drops: the call's unwind edge reaches a cleanup that drops only the first local".
#[test]
fn a_call_between_two_locals_unwinds_dropping_only_the_first() {
    let facts = Facts {
        at: &[(4, DropState::Init), (5, DropState::Init), (6, DropState::Uninit), (7, DropState::Init)],
        no_drop: &[],
        generic: &[],
    };
    let want = TWO.replace("bb4 cleanup:\n  drop _2 then bb5 unwind terminate\n", "bb4 cleanup:\n  goto bb5\n");
    check(TWO, &facts, &want);
}

const NO_DROP: &str = "\
local _0: t0 return
local _1: t4 binding pat0
local _2: t5 binding pat1
bb0:
  live _1
  live _2
  call fn k1<0,0>() -> _1 then bb1 unwind continue
bb1:
  call fn k2<0,0>() -> _2 then bb2 unwind continue
bb2:
  drop _2 then bb3 unwind continue
bb3:
  drop _1 then bb4 unwind continue
bb4:
  dead _2
  dead _1
  return
";

/// Prints "drops: a type that needs no drop loses its drop; a generic one keeps it".
#[test]
fn a_type_that_needs_no_drop_loses_its_drop() {
    let facts = Facts { at: &[(4, DropState::Init), (5, DropState::Init)], no_drop: &[4], generic: &[5] };
    let want = NO_DROP.replace("  drop _1 then bb4 unwind continue\n", "  goto bb4\n");
    check(NO_DROP, &facts, &want);
}

/// Non-field projections (`Deref`, `DerefBox`, `Index`, `ConstIndex`, `Downcast`) resolve their
/// dropped place's type iteratively through `DropFacts::project_ty`, while an unanswered non-field
/// projection (other than `Downcast`) still reports `ElabError::PlaceType`.
#[test]
fn non_field_projections_elaborate_via_project_ty() {
    struct ProjFacts {
        answer: bool,
    }
    impl DropFacts for ProjFacts {
        fn at(&self, _: Stmt) -> DropState<'_> {
            DropState::Init
        }
        fn needs_drop(&self, ty: PTy) -> NeedsDrop {
            // t4 (`u32`) needs no drop; t2 needs drop.
            if ty == PTy(4) { NeedsDrop::No } else { NeedsDrop::Yes }
        }
        fn bool_ty(&self) -> PTy {
            PTy(1)
        }
        fn project_ty(&self, parent: PTy, proj: Proj) -> Option<PTy> {
            if !self.answer {
                return None;
            }
            match (parent, proj) {
                // t6 = Box<u32>, t7 = &mut Droppable, t8 = [u32; 2], t9 = [Droppable; 2]
                (PTy(6), Proj::DerefBox) => Some(PTy(4)),
                (PTy(7), Proj::Deref) => Some(PTy(2)),
                (PTy(8), Proj::Index(_) | Proj::ConstIndex { .. }) => Some(PTy(4)),
                (PTy(9), Proj::Index(_) | Proj::ConstIndex { .. }) => Some(PTy(2)),
                _ => None,
            }
        }
    }

    let text = "\
local _0: t0 return
local _1: t6 arg 0
local _2: t7 arg 1
local _3: t8 arg 2
local _4: t4 arg 3
local _5: t9 arg 4
bb0:
  drop _1.box then bb1 unwind continue
bb1:
  drop _2.* then bb2 unwind continue
bb2:
  drop _3[_4] then bb3 unwind continue
bb3:
  drop _5[0 of 2] then bb4 unwind continue
bb4:
  return
";
    // Without `project_ty`, `DerefBox` still returns `ElabError::PlaceType`.
    let refused = try_run(text, &ProjFacts { answer: false }, Plant::None);
    assert!(matches!(refused, Err(crate::ElabError::PlaceType { stmt, .. }) if stmt == Stmt(0)));

    // With `project_ty`: `_1.box` (u32) and `_3[_4]` (u32) lose their drops (`goto`),
    // while `_2.*` (t2) and `_5[0 of 2]` (t2) keep their drops!
    let out = try_run(text, &ProjFacts { answer: true }, Plant::None).unwrap();
    verify(&out).expect("elaborated body verifies");
    let printed = print(&out);
    assert!(!printed.contains("drop _1.box"), "u32 DerefBox drop must be removed:\n{printed}");
    assert!(printed.contains("drop _2.*"), "droppable Deref drop must stay:\n{printed}");
    assert!(!printed.contains("drop _3[_4]"), "u32 Index drop must be removed:\n{printed}");
    assert!(printed.contains("drop _5[0 of 2]"), "droppable ConstIndex drop must stay:\n{printed}");
}

#[test]
fn enum_partial_drop_switches_on_discriminant() {
    use crate::VariantDrop;
    let v0_fields = [Part { path: &[Field { index: 0, ty: PTy(2) }], state: PartState::Init }];
    let v1_fields = [
        Part { path: &[Field { index: 0, ty: PTy(2) }], state: PartState::Maybe },
        Part { path: &[Field { index: 1, ty: PTy(2) }], state: PartState::Init },
    ];
    let variants = [
        VariantDrop { discr: 0, variant: 0, parts: &v0_fields },
        VariantDrop { discr: 1, variant: 1, parts: &v1_fields },
    ];
    struct EnumFacts<'a>(&'a [VariantDrop<'a>]);
    impl<'a> DropFacts for EnumFacts<'a> {
        fn at(&self, _: Stmt) -> DropState<'_> {
            DropState::Enum { discr_ty: PTy(4), variants: self.0 }
        }
        fn needs_drop(&self, ty: PTy) -> NeedsDrop {
            if ty == PTy(4) || ty == PTy(0) || ty == PTy(1) { NeedsDrop::No } else { NeedsDrop::Yes }
        }
        fn bool_ty(&self) -> PTy {
            PTy(1)
        }
    }
    let text = "\
local _0: t0 return
local _1: t3 arg 0
bb0:
  drop _1 then bb1 unwind continue
bb1:
  return
";
    let out = try_run(text, &EnumFacts(&variants), Plant::None).unwrap();
    verify(&out).expect("enum partial drop body verifies");
    let printed = print(&out);
    assert!(printed.contains("discr _1"), "expected discriminant read:\n{printed}");
    assert!(printed.contains("switch"), "expected discriminant switch:\n{printed}");
    assert!(printed.contains("_1#0.0:t2"), "expected variant 0 field 0 drop:\n{printed}");
    assert!(printed.contains("_1#1.0:t2"), "expected variant 1 field 0 drop:\n{printed}");
    assert!(printed.contains("_1#1.1:t2"), "expected variant 1 field 1 drop:\n{printed}");
    assert!(printed.contains("cleanup:"), "expected unwind cleanup ladder:\n{printed}");
}

#[test]
fn out_of_block_order_loans_replay_without_id_mismatch() {
    let a = test_alloc();
    let mut b = BodyBuilder::new_in(a);
    let _r0 = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let x = b.new_local(LocalDecl { ty: PTy(1), kind: LocalKind::Temp(ExprId(0), Role::Value), mutbl: Mutbl::Not });
    let r1 = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Temp(ExprId(1), Role::Borrow), mutbl: Mutbl::Not });
    let r2 = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Temp(ExprId(2), Role::Borrow), mutbl: Mutbl::Not });
    let xp = b.local_place(x);
    let r1p = b.local_place(r1);
    let r2p = b.local_place(r2);
    let o0 = b.origin(false);
    let o1 = b.origin(false);

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);

    // Fill bb0, then bb2 (emitting L0), then bb1 (emitting L1): loan IDs follow statement order,
    // not block index order.
    b.start(bb0);
    b.terminate(StmtKind::Goto(bb2), Span::default());

    b.start(bb2);
    let _l0 = b.borrow(r1p, BorrowKind::Shared, xp, o0, Span::default());
    b.terminate(StmtKind::Goto(bb1), Span::default());

    b.start(bb1);
    let _l1 = b.borrow(r2p, BorrowKind::Shared, xp, o1, Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let body = b.finish().expect("build body");
    let v = verify(&body).expect("verify input");
    struct NoDrops;
    impl DropFacts for NoDrops {
        fn at(&self, _: Stmt) -> DropState<'_> { DropState::Uninit }
        fn needs_drop(&self, _: PTy) -> NeedsDrop { NeedsDrop::No }
        fn bool_ty(&self) -> PTy { PTy(1) }
    }
    let out = crate::elaborate(v, &NoDrops, a).expect("elaborate out-of-order loans");
    verify(&out).expect("elaborated body verifies");
}

/// A non-`Copy` local conditionally moved before `StmtKind::Suspend` gets one drop flag checked on
/// BOTH the `cancel` path (ending in `StmtKind::Cancelled`) and the `resume` path (ending in
/// `StmtKind::Return`), with zero double-drops and zero leaked drops.
#[test]
fn coroutine_suspend_elaborates_cancel_and_resume_drop_flags() {
    let text = "\
local _0: t0 return mut
local _1: t1 arg 0
local _2: t2 binding pat0 mut
local _3: t2 temp e0 value
const c0 = scalar 0x0: t0
const c1 = scalar 0x1: t2
bb0:
  live _2
  _2 = const c1
  switch copy _1 [0 -> bb2] else bb1
bb1:
  _3 = move _2
  goto bb2
bb2:
  suspend resume bb3 cancel bb4
bb3:
  drop _2 then bb5 unwind continue
bb5:
  dead _2
  _0 = const c0
  return
bb4:
  drop _2 then bb6 unwind continue
bb6:
  dead _2
  cancelled
";
    struct MaybeOnDrops;
    impl DropFacts for MaybeOnDrops {
        fn at(&self, _: Stmt) -> DropState<'_> {
            DropState::Maybe
        }
        fn needs_drop(&self, ty: PTy) -> NeedsDrop {
            if ty == PTy(2) { NeedsDrop::Yes } else { NeedsDrop::No }
        }
        fn bool_ty(&self) -> PTy {
            PTy(1)
        }
    }
    let out = try_run(text, &MaybeOnDrops, Plant::None).expect("elaborates coroutine drops");
    verify(&out).expect("elaborated coroutine body verifies");
    let printed = print(&out);
    assert!(printed.contains("suspend resume"), "suspend preserved:\n{printed}");
    assert!(printed.contains("cancelled"), "cancelled preserved:\n{printed}");
    assert!(printed.contains("flag _2"), "drop flag created for _2:\n{printed}");
    assert_eq!(first_bad_drop(&out), None, "zero double-drops or leaked drops on both resume and cancel:\n{printed}");
}

/// Test `DropFacts` supporting per-statement `DropWithPlan` answers.
struct DropWithFacts<'a> {
    at: &'a [(Stmt, DropState<'static>)],
    plans: &'a [(Stmt, DropWithPlan)],
    no_drop: &'a [u32],
}

impl DropFacts for DropWithFacts<'_> {
    fn at(&self, drop: Stmt) -> DropState<'_> {
        match self.at.iter().find(|&&(s, _)| s == drop) {
            Some(&(_, d)) => d,
            None => panic!("the table has no DropState for {drop}"),
        }
    }

    fn needs_drop(&self, ty: PTy) -> NeedsDrop {
        if self.no_drop.contains(&ty.0) { NeedsDrop::No } else { NeedsDrop::Yes }
    }

    fn bool_ty(&self) -> PTy {
        PTy(1)
    }

    fn drop_with(&self, drop: Stmt) -> DropWithPlan {
        match self.plans.iter().find(|&&(s, _)| s == drop) {
            Some(&(_, p)) => p,
            None => DropWithPlan::Normal,
        }
    }
}

/// Path-walking oracle for contextual `DropWith<C>` teardown:
/// - verifies `out` via `blaze_body::verify`,
/// - checks no unelaborated raw `Drop` remains for `linear_local`,
/// - checks every `drop_with_callee` call receives `[Move(linear_place), Move(ctx_ref)]` where
///   `linear_place` is initialized and `ctx_ref` holds a live `expected_borrow` of `expected_ctx`,
/// - checks every `drop_with_callee` call in a `BlockKind::Cleanup` block uses `Unwind::Terminate`,
/// - checks `linear_local` is never leaked (still `INIT`) at `StorageDead`, `Return`, or `Resume`.
fn first_bad_drop_with(
    out: &Body<Global>,
    linear_local: Local,
    expected_ctx: Local,
    expected_borrow: BorrowKind,
    drop_with_callee: CalleeId,
) -> Option<String> {
    let v = verify(out).expect("elaborated DropWith body verifies");
    let places = v.places();
    let under = move |p: Place| (0..places).map(Place).filter(move |&q| v.is_prefix(p, q));
    let set = |st: &mut Vec<u8>, p: Place, to: u8| {
        for q in under(p) {
            st[q.index()] = to;
        }
    };
    let moved = |st: &mut Vec<u8>, o: Operand| {
        if let Operand::Move(p) = o {
            set(st, p, MOVED);
        }
    };
    let mut start = vec![UNINIT; usize::try_from(places).expect("places fit usize")];
    for q in 0..places {
        let l = v.place(Place(q)).local.0;
        if l >= 1 && l <= v.args() {
            start[usize::try_from(q).expect("place fits usize")] = INIT;
        }
    }
    let locals_n = usize::try_from(v.locals()).expect("locals fit usize");
    let mut stack = vec![(
        Block(0),
        start,
        vec![None::<bool>; locals_n],
        vec![None::<(Local, BorrowKind)>; locals_n],
        0u32,
    )];
    while let Some((block, mut st, mut fl, mut borrowed_ctx, depth)) = stack.pop() {
        if depth >= DEPTH {
            continue;
        }
        let row = v.block(block);
        for s in row.stmts.start..row.stmts.end - 1 {
            match v.stmt(Stmt(s)).kind {
                StmtKind::Assign { dest, value } => {
                    for o in value_operands(v, value) {
                        moved(&mut st, o);
                    }
                    let l = v.place(dest).local;
                    if let Value::Borrow { kind, place, .. } = value {
                        if st[place.index()] != INIT {
                            return Some(format!(
                                "{} borrowed while not initialized at {}",
                                name(v, place),
                                Stmt(s)
                            ));
                        }
                        borrowed_ctx[l.index()] = Some((v.place(place).local, kind));
                    } else {
                        borrowed_ctx[l.index()] = None;
                    }
                    set(&mut st, dest, INIT);
                    if let Value::Use(Operand::Const(c)) = value
                        && let LocalKind::DropFlag(_) = v.local(l).kind
                        && let ConstKind::Scalar { bits } = v.konst(c).kind
                    {
                        fl[l.index()] = Some(bits != 0);
                    }
                }
                StmtKind::StorageLive(l) => {
                    set(&mut st, v.local_place(l), UNINIT);
                    borrowed_ctx[l.index()] = None;
                }
                StmtKind::StorageDead(l) => {
                    if l == linear_local && st[v.local_place(l).index()] == INIT {
                        return Some(format!("{l} leaked (still init) at dead {}", Stmt(s)));
                    }
                    set(&mut st, v.local_place(l), UNINIT);
                    borrowed_ctx[l.index()] = None;
                }
                _ => {}
            }
        }
        let t = v.terminator(block);
        let next = depth + 1;
        match v.stmt(t).kind {
            StmtKind::Goto(b) => stack.push((b, st, fl, borrowed_ctx, next)),
            StmtKind::Switch { on, cases, otherwise } => {
                let known = match on {
                    Operand::Copy(p) if v.place(p).parent.is_none() => fl[v.place(p).local.index()],
                    _ => None,
                };
                let taken: Vec<Block> = match known {
                    Some(b) => vec![v.cases(cases).find(|c| c.0 == u128::from(b)).map_or(otherwise, |c| c.1)],
                    None => v.cases(cases).map(|c| c.1).chain([otherwise]).collect(),
                };
                for b in taken {
                    stack.push((b, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                }
            }
            StmtKind::Call { callee, args, dest, target, unwind } => {
                if callee == drop_with_callee {
                    let arg_list: Vec<Operand> = v.ops(args).collect();
                    let [Operand::Move(val_place), Operand::Move(ctx_ref_place)] = arg_list.as_slice() else {
                        return Some(format!("drop_with call at {t} had unexpected args: {arg_list:?}"));
                    };
                    if v.place(*val_place).local != linear_local {
                        return Some(format!("drop_with call at {t} moved wrong local {}", name(v, *val_place)));
                    }
                    if st[val_place.index()] != INIT {
                        return Some(format!("{} dropped_with while not init at {t}", name(v, *val_place)));
                    }
                    let ctx_ref_local = v.place(*ctx_ref_place).local;
                    if st[ctx_ref_place.index()] != INIT {
                        return Some(format!("ctx_ref {ctx_ref_local} not init at {t}"));
                    }
                    if borrowed_ctx[ctx_ref_local.index()] != Some((expected_ctx, expected_borrow)) {
                        return Some(format!(
                            "ctx_ref {ctx_ref_local} borrow mismatch at {t}: got {:?}",
                            borrowed_ctx[ctx_ref_local.index()]
                        ));
                    }
                    if st[v.local_place(expected_ctx).index()] != INIT {
                        return Some(format!("context {expected_ctx} not init at {t}"));
                    }
                    if row.kind == BlockKind::Cleanup && unwind != Unwind::Terminate {
                        return Some(format!("cleanup drop_with call at {t} must unwind terminate, got {unwind:?}"));
                    }
                }
                if let Callee::Value(o) = v.callee(callee) {
                    moved(&mut st, o);
                }
                for o in v.ops(args) {
                    moved(&mut st, o);
                }
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                }
                if let (Some(d), Some(b)) = (dest, target) {
                    set(&mut st, d, INIT);
                    stack.push((b, st, fl, borrowed_ctx, next));
                }
            }
            StmtKind::Drop { place, target, unwind } => {
                if v.place(place).local == linear_local {
                    return Some(format!("unelaborated raw drop of linear {} at {t}", name(v, place)));
                }
                set(&mut st, place, DROPPED);
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                }
                stack.push((target, st, fl, borrowed_ctx, next));
            }
            StmtKind::Return | StmtKind::Resume => {
                if st[v.local_place(linear_local).index()] == INIT {
                    return Some(format!("{linear_local} leaked (still init) at {t} ({:?})", v.stmt(t).kind));
                }
            }
            StmtKind::Assert { target, unwind, .. } => {
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                }
                stack.push((target, st, fl, borrowed_ctx, next));
            }
            StmtKind::Suspend { resume, cancel } => {
                stack.push((cancel, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                stack.push((resume, st, fl, borrowed_ctx, next));
            }
            StmtKind::InlineAsm { target, unwind, .. } => {
                if let Unwind::Cleanup(c) = unwind {
                    stack.push((c, st.clone(), fl.clone(), borrowed_ctx.clone(), next));
                }
                if let Some(b) = target {
                    stack.push((b, st, fl, borrowed_ctx, next));
                }
            }
            _ => {}
        }
    }
    None
}

/// `DropState::Init` on normal exit rewrites `Drop(place)` into `Borrow(ctx)` + `Call(drop_with, [Move(place), Move(ctx_ref)])`
/// for both shared (`&C`) and exclusive (`&mut C`) contexts, even when `needs_drop(ty) == NeedsDrop::No`
/// (linear types have no `Drop` impl).
#[test]
fn drop_with_init_normal_exit_shared_and_mut() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Mut });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let lin_p = b.local_place(lin);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let f_dw = b.callee(Callee::Method { key: ItemKey(0xd001), args: List::EMPTY });

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let drop_stmt = b.terminate(StmtKind::Drop { place: lin_p, target: bb2, unwind: Unwind::Continue }, Span::default());

    b.start(bb2);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build DropWith init body");
    let v = verify(&input).expect("verify input body");

    for (borrow_mut, ref_ty, want_borrow, want_kind) in [
        (false, PTy(7), "borrow shared _1", BorrowKind::Shared),
        (true, PTy(8), "borrow mut _1", BorrowKind::Mut),
    ] {
        let at = [(drop_stmt, DropState::Init)];
        let plans = [(
            drop_stmt,
            DropWithPlan::Elaborate {
                callee: DropWithCallee::Interned(f_dw),
                context_local: ctx,
                pass: DropWithContextPass::Borrow { borrow_mut, context_ref_ty: Some(ref_ty) },
                unit_ty: Some(PTy(0)),
            },
        )];
        let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 6, 7, 8] };
        let out = elaborate_planted(v, &facts, a, Plant::None).expect("elaborate DropWith Init");
        verify(&out).expect("elaborated DropWith Init body verifies");
        let printed = print(&out);
        assert!(!printed.contains("drop _2"), "raw drop must be replaced:\n{printed}");
        assert!(printed.contains(want_borrow), "expected `{want_borrow}`:\n{printed}");
        assert!(printed.contains("call method kd001<0,0>(move _2, move _"), "expected drop_with call:\n{printed}");
        assert_eq!(first_bad_drop(&out), None, "in:\n{printed}");
        assert_eq!(first_bad_drop_with(&out, lin, ctx, want_kind, f_dw), None, "in:\n{printed}");
    }
}

/// `DropState::Uninit` (already consumed/moved) becomes `Goto(target)` with zero calls and zero errors
/// even when `DropWithPlan::MissingContext` or `DropWithPlan::AmbiguousContext` is reported.
#[test]
fn drop_with_uninit_consumed_becomes_goto_even_without_context() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Not });
    let tmp = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Temp(ExprId(0), Role::Value), mutbl: Mutbl::Mut });
    let lin_p = b.local_place(lin);
    let tmp_p = b.local_place(tmp);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let f_consume = b.callee(Callee::FnItem { key: ItemKey(0x2), args: List::EMPTY });
    let f_dw = b.callee(Callee::Method { key: ItemKey(0xd001), args: List::EMPTY });

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    let bb3 = b.new_block(BlockKind::Normal);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let consume_args = b.operands(&[Operand::Move(lin_p)]);
    b.terminate(
        StmtKind::Call {
            callee: f_consume,
            args: consume_args,
            dest: Some(tmp_p),
            target: Some(bb2),
            unwind: Unwind::Continue,
        },
        Span::default(),
    );

    b.start(bb2);
    let drop_stmt = b.terminate(StmtKind::Drop { place: lin_p, target: bb3, unwind: Unwind::Continue }, Span::default());

    b.start(bb3);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build consumed DropWith body");
    let v = verify(&input).expect("verify input body");

    let cases = [
        DropWithPlan::MissingContext { required_ty: PTy(7) },
        DropWithPlan::AmbiguousContext { first: ctx, second: lin },
        DropWithPlan::Elaborate {
            callee: DropWithCallee::Interned(f_dw),
            context_local: ctx,
            pass: DropWithContextPass::Borrow { borrow_mut: false, context_ref_ty: Some(PTy(7)) },
            unit_ty: Some(PTy(0)),
        },
    ];
    for plan in cases {
        let at = [(drop_stmt, DropState::Uninit)];
        let plans = [(drop_stmt, plan)];
        let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 6, 7] };
        let out = elaborate_planted(v, &facts, a, Plant::None).expect("consumed linear drop must succeed");
        verify(&out).expect("elaborated consumed DropWith body verifies");
        let printed = print(&out);
        assert!(printed.contains("goto bb3"), "expected goto bb3:\n{printed}");
        assert!(!printed.contains("drop _2"), "raw drop must be removed:\n{printed}");
        assert!(!printed.contains("kd001"), "drop_with must not be called for consumed value:\n{printed}");
        assert_eq!(first_bad_drop(&out), None, "in:\n{printed}");
        assert_eq!(first_bad_drop_with(&out, lin, ctx, BorrowKind::Shared, f_dw), None, "in:\n{printed}");
    }
}

/// `DropState::Maybe` (conditional consumption + fallible call / `?` / unwind) emits a drop-flag
/// guarded `DropWith` call on both normal and cleanup paths; planted bugs `KeepFlagAtMove` and
/// `SkipDropWithUnwind` are both caught by the path oracle.
#[test]
fn drop_with_maybe_uses_drop_flag_on_normal_and_cleanup_paths() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let cond = b.new_local(LocalDecl { ty: PTy(1), kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let tmp = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Temp(ExprId(0), Role::Value), mutbl: Mutbl::Mut });
    let ret_p = b.local_place(ret);
    let cond_p = b.local_place(cond);
    let lin_p = b.local_place(lin);
    let tmp_p = b.local_place(tmp);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let f_consume = b.callee(Callee::FnItem { key: ItemKey(0x2), args: List::EMPTY });
    let f_work = b.callee(Callee::FnItem { key: ItemKey(0x3), args: List::EMPTY });
    let f_dw = b.callee(Callee::Method { key: ItemKey(0xd001), args: List::EMPTY });

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    let bb3 = b.new_block(BlockKind::Normal);
    let bb4 = b.new_block(BlockKind::Normal);
    let bb5 = b.new_block(BlockKind::Normal);
    let bb6 = b.new_block(BlockKind::Cleanup);
    let bb7 = b.new_block(BlockKind::Cleanup);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let cases = b.cases(&[(0, bb3)]);
    b.terminate(StmtKind::Switch { on: Operand::Copy(cond_p), cases, otherwise: bb2 }, Span::default());

    b.start(bb2);
    let consume_args = b.operands(&[Operand::Move(lin_p)]);
    b.terminate(
        StmtKind::Call {
            callee: f_consume,
            args: consume_args,
            dest: Some(tmp_p),
            target: Some(bb3),
            unwind: Unwind::Continue,
        },
        Span::default(),
    );

    b.start(bb3);
    let work_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_work, args: work_args, dest: Some(ret_p), target: Some(bb4), unwind: Unwind::Cleanup(bb6) },
        Span::default(),
    );

    b.start(bb4);
    let normal_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb5, unwind: Unwind::Continue }, Span::default());

    b.start(bb5);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    b.start(bb6);
    let cleanup_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb7, unwind: Unwind::Terminate }, Span::default());

    b.start(bb7);
    b.terminate(StmtKind::Resume, Span::default());

    let input = b.finish().expect("build Maybe DropWith body");
    let v = verify(&input).expect("verify input body");

    let plan = DropWithPlan::Elaborate {
        callee: DropWithCallee::Interned(f_dw),
        context_local: ctx,
        pass: DropWithContextPass::Borrow { borrow_mut: false, context_ref_ty: Some(PTy(7)) },
        unit_ty: Some(PTy(0)),
    };
    let at = [(normal_drop, DropState::Maybe), (cleanup_drop, DropState::Maybe)];
    let plans = [(normal_drop, plan), (cleanup_drop, plan)];
    let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 6, 7] };

    let out = elaborate_planted(v, &facts, a, Plant::None).expect("elaborate Maybe DropWith");
    verify(&out).expect("elaborated Maybe DropWith verifies");
    let printed = print(&out);
    assert!(printed.contains("flag _3"), "expected drop flag for _3:\n{printed}");
    assert!(printed.contains("borrow shared _1"), "expected shared borrow of context:\n{printed}");
    assert!(printed.contains("call method kd001<0,0>(move _3, move _"), "expected drop_with call:\n{printed}");
    assert!(!printed.contains("drop _3"), "no raw drop may remain:\n{printed}");
    assert_eq!(first_bad_drop(&out), None, "in:\n{printed}");
    assert_eq!(first_bad_drop_with(&out, lin, ctx, BorrowKind::Shared, f_dw), None, "in:\n{printed}");

    // Planted-bug control 1: keeping the drop flag across an explicit move causes double-teardown.
    let bad_move = elaborate_planted(v, &facts, a, Plant::KeepFlagAtMove).expect("planted KeepFlagAtMove builds");
    verify(&bad_move).expect("planted KeepFlagAtMove body verifies");
    let caught_move = first_bad_drop_with(&bad_move, lin, ctx, BorrowKind::Shared, f_dw)
        .expect("oracle must catch KeepFlagAtMove");
    assert!(caught_move.contains("dropped_with while not init"), "{caught_move}");

    // Planted-bug control 2: skipping DropWith in cleanup blocks leaks the linear value on unwind.
    let bad_unwind = elaborate_planted(v, &facts, a, Plant::SkipDropWithUnwind).expect("planted SkipDropWithUnwind builds");
    verify(&bad_unwind).expect("planted SkipDropWithUnwind body verifies");
    let caught_unwind = first_bad_drop_with(&bad_unwind, lin, ctx, BorrowKind::Shared, f_dw)
        .expect("oracle must catch SkipDropWithUnwind");
    assert!(caught_unwind.contains("leaked (still init)"), "{caught_unwind}");
}

/// Unwind cleanup block `DropWith` runs with `Unwind::Terminate` (matching `drop-with.md` rule 5),
/// and `Plant::SkipDropWithUnwind` is caught by the path oracle.
#[test]
fn drop_with_unwind_cleanup_terminates_and_planted_bug_is_caught() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Mut });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let ret_p = b.local_place(ret);
    let lin_p = b.local_place(lin);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let f_may_panic = b.callee(Callee::FnItem { key: ItemKey(0x3), args: List::EMPTY });
    let f_dw = b.callee(Callee::Method { key: ItemKey(0xd002), args: List::EMPTY });

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    let bb3 = b.new_block(BlockKind::Normal);
    let bb4 = b.new_block(BlockKind::Cleanup);
    let bb5 = b.new_block(BlockKind::Cleanup);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let work_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call {
            callee: f_may_panic,
            args: work_args,
            dest: Some(ret_p),
            target: Some(bb2),
            unwind: Unwind::Cleanup(bb4),
        },
        Span::default(),
    );

    b.start(bb2);
    let normal_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb3, unwind: Unwind::Continue }, Span::default());

    b.start(bb3);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    b.start(bb4);
    let cleanup_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb5, unwind: Unwind::Unreachable }, Span::default());

    b.start(bb5);
    b.terminate(StmtKind::Resume, Span::default());

    let input = b.finish().expect("build unwind DropWith body");
    let v = verify(&input).expect("verify input body");

    let plan = DropWithPlan::Elaborate {
        callee: DropWithCallee::Interned(f_dw),
        context_local: ctx,
        pass: DropWithContextPass::Borrow { borrow_mut: true, context_ref_ty: Some(PTy(8)) },
        unit_ty: Some(PTy(0)),
    };
    let at = [(normal_drop, DropState::Init), (cleanup_drop, DropState::Init)];
    let plans = [(normal_drop, plan), (cleanup_drop, plan)];
    let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 6, 8] };

    let out = elaborate_planted(v, &facts, a, Plant::None).expect("elaborate unwind DropWith");
    let ov = verify(&out).expect("elaborated unwind DropWith verifies");
    let cleanup_term = ov.stmt(ov.terminator(bb4)).kind;
    assert!(
        matches!(cleanup_term, StmtKind::Call { callee, unwind: Unwind::Terminate, .. } if callee == f_dw),
        "cleanup block must invoke drop_with with Unwind::Terminate, got {cleanup_term:?}"
    );
    assert_eq!(first_bad_drop_with(&out, lin, ctx, BorrowKind::Mut, f_dw), None);

    let planted = elaborate_planted(v, &facts, a, Plant::SkipDropWithUnwind).expect("planted unwind DropWith builds");
    verify(&planted).expect("planted unwind DropWith verifies");
    let caught = first_bad_drop_with(&planted, lin, ctx, BorrowKind::Mut, f_dw)
        .expect("oracle must catch SkipDropWithUnwind leak");
    assert!(caught.contains("leaked (still init)"), "{caught}");
}

/// `DropWithPlan::MissingContext` and `DropWithPlan::AmbiguousContext` return exact typed `ElabError`
/// values whenever the linear place is not `DropState::Uninit` (no silent fallback).
#[test]
fn drop_with_missing_and_ambiguous_context_return_typed_errors() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx1 = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let ctx2 = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Not });
    let lin_p = b.local_place(lin);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let drop_stmt = b.terminate(StmtKind::Drop { place: lin_p, target: bb2, unwind: Unwind::Continue }, Span::default());

    b.start(bb2);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build error DropWith body");
    let v = verify(&input).expect("verify input body");

    for state in [DropState::Init, DropState::Maybe] {
        let at = [(drop_stmt, state)];
        let missing = [(drop_stmt, DropWithPlan::MissingContext { required_ty: PTy(7) })];
        let facts_missing = DropWithFacts { at: &at, plans: &missing, no_drop: &[0, 1, 2, 6, 7] };
        assert_eq!(
            elaborate_planted(v, &facts_missing, a, Plant::None).err(),
            Some(ElabError::DropWithMissingContext { stmt: drop_stmt, place: lin_p, required_ty: PTy(7) }),
        );

        let ambig = [(drop_stmt, DropWithPlan::AmbiguousContext { first: ctx1, second: ctx2 })];
        let facts_ambig = DropWithFacts { at: &at, plans: &ambig, no_drop: &[0, 1, 2, 6, 7] };
        assert_eq!(
            elaborate_planted(v, &facts_ambig, a, Plant::None).err(),
            Some(ElabError::DropWithAmbiguousContext { stmt: drop_stmt, place: lin_p, first: ctx1, second: ctx2 }),
        );
    }
}

/// A `DropWith` drop placed in an earlier block than an original input `Value::Borrow` preserves
/// every original input `Loan` ID (including `Activate(loan)`) while elaborating cleanly.
#[test]
fn drop_with_before_later_input_loan_preserves_loan_ids() {
    let a = Global;
    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: PTy(6), kind: LocalKind::Arg(0), mutbl: Mutbl::Mut });
    let cond = b.new_local(LocalDecl { ty: PTy(1), kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
    let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let r_tmp = b.new_local(LocalDecl { ty: PTy(7), kind: LocalKind::Temp(ExprId(0), Role::Borrow), mutbl: Mutbl::Not });
    let ctx_p = b.local_place(ctx);
    let cond_p = b.local_place(cond);
    let lin_p = b.local_place(lin);
    let r_tmp_p = b.local_place(r_tmp);
    let o0 = b.origin(false);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let f_dw = b.callee(Callee::Method { key: ItemKey(0xd001), args: List::EMPTY });

    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    let bb3 = b.new_block(BlockKind::Normal);
    let bb4 = b.new_block(BlockKind::Normal);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let cases = b.cases(&[(0, bb3)]);
    b.terminate(StmtKind::Switch { on: Operand::Copy(cond_p), cases, otherwise: bb2 }, Span::default());

    // Earlier block: DropWith runs BEFORE bb3's original input loan L0.
    b.start(bb2);
    let drop_early = b.terminate(StmtKind::Drop { place: lin_p, target: bb4, unwind: Unwind::Continue }, Span::default());

    // Later block: issues original input loan L0 and activates it before its own DropWith.
    b.start(bb3);
    let l0 = b.borrow(r_tmp_p, BorrowKind::TwoPhase, ctx_p, o0, Span::default());
    b.push(StmtKind::Activate(l0), Span::default());
    let drop_late = b.terminate(StmtKind::Drop { place: lin_p, target: bb4, unwind: Unwind::Continue }, Span::default());

    b.start(bb4);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build early DropWith + later loan body");
    let v = verify(&input).expect("verify input body");

    let plan = DropWithPlan::Elaborate {
        callee: DropWithCallee::Interned(f_dw),
        context_local: ctx,
        pass: DropWithContextPass::Borrow { borrow_mut: false, context_ref_ty: Some(PTy(7)) },
        unit_ty: Some(PTy(0)),
    };
    let at = [(drop_early, DropState::Init), (drop_late, DropState::Init)];
    let plans = [(drop_early, plan), (drop_late, plan)];
    let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 6, 7] };

    let out = elaborate_planted(v, &facts, a, Plant::None).expect("elaborate preserving later input loan ID");
    let ov = verify(&out).expect("elaborated body verifies");
    assert_eq!(ov.loan(l0).kind, BorrowKind::TwoPhase, "original input L0 must keep its ID");
    assert_eq!(first_bad_drop(&out), None);
    assert_eq!(first_bad_drop_with(&out, lin, ctx, BorrowKind::Shared, f_dw), None);
}

/// `DropWithCallee::Method` with `context_ref_ty: None` and `unit_ty: None` interns `&Cx`, `()`,
/// and `Callee::Method { key, args: [self_ty, &Cx] }` into the output body's type overlay, and
/// deduplicates the callee across multiple drop sites.
#[test]
fn drop_with_method_callee_interns_overlay_types_and_deduplicates() {
    use blaze_body::body::{PNode, PTys};
    use crate::{DropWithCtxTy, MoveInitState, elaborate_with_inits_drop_with};

    let a = Global;
    let nodes = [
        PNode::Tuple(List::EMPTY),
        PNode::Bool,
        PNode::Adt(ItemKey(0xc1), List::EMPTY),
        PNode::Adt(ItemKey(0x11), List::EMPTY),
    ];
    let ptys = PTys::flat(&nodes, &[]);
    let unit_ty = PTy(0);
    let bool_ty = PTy(1);
    let ctx_ty = PTy(2);
    let lin_ty = PTy(3);

    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: ctx_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let cond = b.new_local(LocalDecl { ty: bool_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
    let lin = b.new_local(LocalDecl { ty: lin_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let cond_p = b.local_place(cond);
    let lin_p = b.local_place(lin);

    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    let bb3 = b.new_block(BlockKind::Normal);
    let bb4 = b.new_block(BlockKind::Normal);

    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );

    b.start(bb1);
    let cases = b.cases(&[(0, bb3)]);
    b.terminate(StmtKind::Switch { on: Operand::Copy(cond_p), cases, otherwise: bb2 }, Span::default());

    b.start(bb2);
    let d1 = b.terminate(StmtKind::Drop { place: lin_p, target: bb4, unwind: Unwind::Continue }, Span::default());

    b.start(bb3);
    let d2 = b.terminate(StmtKind::Drop { place: lin_p, target: bb4, unwind: Unwind::Continue }, Span::default());

    b.start(bb4);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build body");
    let v = verify(&input).expect("verify input");

    let dw_key = ItemKey(0xd002);
    let plan = DropWithPlan::Elaborate {
        callee: DropWithCallee::Method { key: dw_key, self_ty: lin_ty, ctx_ty: DropWithCtxTy::SharedRef(ctx_ty) },
        context_local: ctx,
        pass: DropWithContextPass::Borrow { borrow_mut: false, context_ref_ty: None },
        unit_ty: None,
    };

    let out = elaborate_with_inits_drop_with(
        v,
        &[(d1, MoveInitState::Init), (d2, MoveInitState::Init)],
        bool_ty,
        ptys,
        |_| NeedsDrop::No,
        |_, _| None,
        |s| if s == d1 || s == d2 { plan } else { DropWithPlan::Normal },
        crate::StructuralDropTree::default(),
        a,
    )
    .expect("elaborate_with_inits_drop_with succeeds");

    let ov = verify(&out).expect("elaborated body verifies");
    let mut method_callees = Vec::new();
    for s in 0..ov.stmts() {
        if let StmtKind::Call { callee, .. } = ov.stmt(Stmt(s)).kind
            && let Callee::Method { key, args } = ov.callee(callee)
            && key == dw_key
        {
            method_callees.push((callee, args));
        }
    }
    assert_eq!(method_callees.len(), 2, "both drop sites emit DropWith::drop_with calls");
    assert_eq!(method_callees[0].0, method_callees[1].0, "callee is deduplicated");
    let arg_tys: Vec<PTy> = ov
        .body()
        .ty_list(&ptys, method_callees[0].1)
        .expect("overlay callee arg list")
        .iter()
        .collect();
    assert_eq!(arg_tys.len(), 2);
    assert_eq!(arg_tys[0], lin_ty);
    assert!(matches!(ov.body().ty(&ptys, arg_tys[1]), Ok(PNode::Ref(Mutbl::Not, inner)) if inner == ctx_ty));
}

/// `DropWithContextPass::CopyLocal` passes a `&Ctx` local directly via `Operand::Copy(ctx)` (no
/// double-reference `&&Ctx`), and `DropWithContextPass::Reborrow` reborrows `&*ctx` / `&mut *ctx`.
#[test]
fn drop_with_copy_local_and_reborrow_pass_modes() {
    use blaze_body::body::{PNode, PTys};
    use crate::{DropWithCtxTy, MoveInitState, elaborate_with_inits_drop_with};

    let a = Global;
    let nodes = [
        PNode::Tuple(List::EMPTY),
        PNode::Bool,
        PNode::Adt(ItemKey(0xc2), List::EMPTY),
        PNode::Ref(Mutbl::Not, PTy(2)),
        PNode::Ref(Mutbl::Mut, PTy(2)),
        PNode::Adt(ItemKey(0x12), List::EMPTY),
    ];
    let ptys = PTys::flat(&nodes, &[]);
    let unit_ty = PTy(0);
    let bool_ty = PTy(1);
    let shared_ctx_ty = PTy(3);
    let mut_ctx_ty = PTy(4);
    let lin_ty = PTy(5);

    // Case 1: CopyLocal (`cx: &Ctx` -> `DropWith<&Ctx>`).
    {
        let mut b = BodyBuilder::new_in(a);
        let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let ctx = b.new_local(LocalDecl { ty: shared_ctx_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let lin = b.new_local(LocalDecl { ty: lin_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
        let lin_p = b.local_place(lin);
        let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.push(StmtKind::StorageLive(lin), Span::default());
        let no_args = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
            Span::default(),
        );
        b.start(bb1);
        let drop_s = b.terminate(StmtKind::Drop { place: lin_p, target: bb2, unwind: Unwind::Continue }, Span::default());
        b.start(bb2);
        b.push(StmtKind::StorageDead(lin), Span::default());
        b.terminate(StmtKind::Return, Span::default());

        let input = b.finish().expect("build CopyLocal body");
        let v = verify(&input).expect("verify");
        let plan = DropWithPlan::Elaborate {
            callee: DropWithCallee::Method { key: ItemKey(0xd003), self_ty: lin_ty, ctx_ty: DropWithCtxTy::Direct(shared_ctx_ty) },
            context_local: ctx,
            pass: DropWithContextPass::CopyLocal,
            unit_ty: Some(unit_ty),
        };
        let out = elaborate_with_inits_drop_with(
            v,
            &[(drop_s, MoveInitState::Init)],
            bool_ty,
            ptys,
            |_| NeedsDrop::No,
            |_, _| None,
            |s| if s == drop_s { plan } else { DropWithPlan::Normal },
            crate::StructuralDropTree::default(),
            a,
        )
        .expect("CopyLocal elaboration succeeds");
        let ov = verify(&out).expect("CopyLocal verifies");
        let mut saw_copy = false;
        for s in 0..ov.stmts() {
            if let StmtKind::Call { callee, args, .. } = ov.stmt(Stmt(s)).kind
                && matches!(ov.callee(callee), Callee::Method { key, .. } if key == ItemKey(0xd003))
            {
                let ops: Vec<Operand> = ov.ops(args).collect();
                assert_eq!(ops.len(), 2);
                assert!(matches!(ops[1], Operand::Copy(p) if ov.place(p).local == ctx && ov.place(p).parent.is_none()));
                saw_copy = true;
            }
        }
        assert!(saw_copy, "CopyLocal must pass Operand::Copy(ctx) directly");
    }

    // Case 2: Reborrow (`cx: &mut Ctx` -> `DropWith<&mut Ctx>`).
    {
        let mut b = BodyBuilder::new_in(a);
        let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let ctx = b.new_local(LocalDecl { ty: mut_ctx_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Mut });
        let lin = b.new_local(LocalDecl { ty: lin_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
        let lin_p = b.local_place(lin);
        let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.push(StmtKind::StorageLive(lin), Span::default());
        let no_args = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
            Span::default(),
        );
        b.start(bb1);
        let drop_s = b.terminate(StmtKind::Drop { place: lin_p, target: bb2, unwind: Unwind::Continue }, Span::default());
        b.start(bb2);
        b.push(StmtKind::StorageDead(lin), Span::default());
        b.terminate(StmtKind::Return, Span::default());

        let input = b.finish().expect("build Reborrow body");
        let v = verify(&input).expect("verify");
        let plan = DropWithPlan::Elaborate {
            callee: DropWithCallee::Method { key: ItemKey(0xd004), self_ty: lin_ty, ctx_ty: DropWithCtxTy::Direct(mut_ctx_ty) },
            context_local: ctx,
            pass: DropWithContextPass::Reborrow { borrow_mut: true, context_ref_ty: Some(mut_ctx_ty) },
            unit_ty: Some(unit_ty),
        };
        let out = elaborate_with_inits_drop_with(
            v,
            &[(drop_s, MoveInitState::Init)],
            bool_ty,
            ptys,
            |_| NeedsDrop::No,
            |_, _| None,
            |s| if s == drop_s { plan } else { DropWithPlan::Normal },
            crate::StructuralDropTree::default(),
            a,
        )
        .expect("Reborrow elaboration succeeds");
        let ov = verify(&out).expect("Reborrow verifies");
        let mut saw_deref_borrow = false;
        for s in 0..ov.stmts() {
            if let StmtKind::Assign { value: Value::Borrow { kind: BorrowKind::Mut, place, .. }, .. } = ov.stmt(Stmt(s)).kind {
                let row = ov.place(place);
                if row.local == ctx && row.proj == Some(Proj::Deref) {
                    saw_deref_borrow = true;
                }
            }
        }
        assert!(saw_deref_borrow, "Reborrow must emit `&mut *ctx`");
    }
}

#[test]
fn out_ref_drop_elaboration_callee_and_caller() {
    use blaze_body::ConstDecl;
    use blaze_body::body::{ExprId, ItemKey, List, PatId};
    let a = blaze_own::testing::heap().alloc();

    struct OutRefFacts<'a> {
        at: &'a [(Stmt, DropState<'a>)],
        out_ref_ty: PTy,
        drop_ty: PTy,
        bool_ty: PTy,
    }
    impl DropFacts for OutRefFacts<'_> {
        fn at(&self, drop: Stmt) -> DropState<'_> {
            self.at.iter().find(|&&(s, _)| s == drop).map_or(DropState::Maybe, |&(_, st)| st)
        }
        fn needs_drop(&self, ty: PTy) -> NeedsDrop {
            if ty == self.drop_ty { NeedsDrop::Yes } else { NeedsDrop::No }
        }
        fn bool_ty(&self) -> PTy {
            self.bool_ty
        }
        fn project_ty(&self, parent_ty: PTy, proj: Proj) -> Option<PTy> {
            if parent_ty == self.out_ref_ty && proj == Proj::Deref {
                Some(self.drop_ty)
            } else {
                None
            }
        }
        fn is_out_ref(&self, ty: PTy) -> bool {
            ty == self.out_ref_ty
        }
    }

    // 1. Callee `fn init(dst: &out DropTy, cond: bool)`:
    //    - First write `*dst = v1` has `Drop(*dst)` with `DropState::Uninit` -> REMOVED (`Goto`, zero drop of garbage!).
    //    - Second write `*dst = v2` has `Drop(*dst)` with `DropState::Init` -> KEPT (drops `v1`!).
    //    - Unwind cleanup `Drop(*dst)` with `DropState::Maybe` -> flag initialized to `false` at entry, set to `true` by write!
    {
        let mut b = BodyBuilder::new_in(a);
        let unit_ty = PTy(0);
        let bool_ty = PTy(1);
        let drop_ty = PTy(2);
        let out_ref_ty = PTy(3);

        let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let dst = b.new_local(LocalDecl { ty: out_ref_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let cond = b.new_local(LocalDecl { ty: bool_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let dst_p = b.local_place(dst);
        let cond_p = b.local_place(cond);
        let star_dst = b.project(dst_p, Proj::Deref);
        let c_val = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 7 }, ty: drop_ty });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb3 = b.new_block(BlockKind::Normal);
        let bb4 = b.new_block(BlockKind::Normal);
        let bb_clean = b.new_block(BlockKind::Cleanup);
        let bb_res = b.new_block(BlockKind::Cleanup);

        b.start(bb0);
        let cases = b.cases(&[(0, bb4)]);
        b.terminate(StmtKind::Switch { on: Operand::Copy(cond_p), cases, otherwise: bb1 }, Span::default());

        // First write path: Drop(*dst) is Uninit -> MUST be removed!
        b.start(bb1);
        let first_drop = b.terminate(
            StmtKind::Drop { place: star_dst, target: bb2, unwind: Unwind::Cleanup(bb_clean) },
            Span::default(),
        );

        // Write *dst = v1, then second overwrite: Drop(*dst) is Init -> MUST stay!
        b.start(bb2);
        b.assign(star_dst, Value::Use(Operand::Const(c_val)), Span::default());
        let second_drop = b.terminate(
            StmtKind::Drop { place: star_dst, target: bb3, unwind: Unwind::Cleanup(bb_clean) },
            Span::default(),
        );

        b.start(bb3);
        b.assign(star_dst, Value::Use(Operand::Const(c_val)), Span::default());
        b.terminate(StmtKind::Goto(bb4), Span::default());

        b.start(bb4);
        b.terminate(StmtKind::Return, Span::default());

        b.start(bb_clean);
        let unwind_drop = b.terminate(
            StmtKind::Drop { place: star_dst, target: bb_res, unwind: Unwind::Terminate },
            Span::default(),
        );

        b.start(bb_res);
        b.terminate(StmtKind::Resume, Span::default());

        let input = b.finish().expect("callee body builds");
        let v = verify(&input).expect("callee body verifies");
        let at = [
            (first_drop, DropState::Uninit),
            (second_drop, DropState::Init),
            (unwind_drop, DropState::Maybe),
        ];
        let facts = OutRefFacts { at: &at, out_ref_ty, drop_ty, bool_ty };
        let out = crate::elaborate(v, &facts, a).expect("callee elaborates");
        let ov = verify(&out).expect("elaborated callee verifies");

        // bb1 (first write's Drop) MUST have been eliminated to `Goto(bb2)` (zero garbage drop!).
        assert_eq!(
            ov.stmt(ov.terminator(bb1)).kind,
            StmtKind::Goto(bb2),
            "first write to `&out T` must not drop uninitialized garbage"
        );
        // bb2 (second overwrite's Drop) MUST stay a `Drop(*dst)`.
        assert!(
            matches!(ov.stmt(ov.terminator(bb2)).kind, StmtKind::Drop { place, .. } if place == star_dst),
            "second overwrite to `&out T` must drop the previous value"
        );
        // Entry block bb0 MUST initialize the drop flag for `(*dst)` to `false` (0), NOT `true` (1)!
        let mut saw_flag_false = false;
        let bb0_row = ov.block(bb0);
        for s in bb0_row.stmts.start..bb0_row.stmts.end {
            if let StmtKind::Assign { dest, value: Value::Use(Operand::Const(c)) } = ov.stmt(Stmt(s)).kind {
                let l = ov.place(dest).local;
                if matches!(ov.local(l).kind, LocalKind::DropFlag(_))
                    && matches!(ov.konst(c).kind, ConstKind::Scalar { bits: 0 })
                {
                    saw_flag_false = true;
                }
            }
        }
        assert!(saw_flag_false, "entry drop flag for `(*dst)` of `&out T` must start `false`");
    }

    // 2. Caller `let x: DropTy; if cond { init(&out x); } Drop(x)`:
    //    drop flag for `x` starts `false`, is set to `true` on `Call`'s normal return trampoline!
    {
        let mut b = BodyBuilder::new_in(a);
        let unit_ty = PTy(0);
        let bool_ty = PTy(1);
        let drop_ty = PTy(2);
        let out_ref_ty = PTy(3);

        let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let cond = b.new_local(LocalDecl { ty: bool_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let x = b.new_local(LocalDecl { ty: drop_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
        let tmp_ref = b.new_local(LocalDecl { ty: out_ref_ty, kind: LocalKind::Temp(ExprId(0), Role::Borrow), mutbl: Mutbl::Mut });
        let call_ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Temp(ExprId(1), Role::Value), mutbl: Mutbl::Mut });
        let cond_p = b.local_place(cond);
        let x_p = b.local_place(x);
        let ref_p = b.local_place(tmp_ref);
        let call_ret_p = b.local_place(call_ret);
        let init_callee = b.callee(Callee::FnItem { key: ItemKey(99), args: List::EMPTY });
        let o0 = b.origin(false);

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb3 = b.new_block(BlockKind::Normal);

        b.start(bb0);
        b.push(StmtKind::StorageLive(x), Span::default());
        let cases = b.cases(&[(0, bb2)]);
        b.terminate(StmtKind::Switch { on: Operand::Copy(cond_p), cases, otherwise: bb1 }, Span::default());

        b.start(bb1);
        b.push(StmtKind::StorageLive(tmp_ref), Span::default());
        b.borrow(ref_p, BorrowKind::Out, x_p, o0, Span::default());
        let args = b.operands(&[Operand::Move(ref_p)]);
        b.terminate(
            StmtKind::Call { callee: init_callee, args, dest: Some(call_ret_p), target: Some(bb2), unwind: Unwind::Continue },
            Span::default(),
        );

        b.start(bb2);
        let drop_x = b.terminate(StmtKind::Drop { place: x_p, target: bb3, unwind: Unwind::Continue }, Span::default());

        b.start(bb3);
        b.push(StmtKind::StorageDead(x), Span::default());
        b.terminate(StmtKind::Return, Span::default());

        let input = b.finish().expect("caller body builds");
        let v = verify(&input).expect("caller body verifies");
        let at = [(drop_x, DropState::Maybe)];
        let facts = OutRefFacts { at: &at, out_ref_ty, drop_ty, bool_ty };
        let out = crate::elaborate(v, &facts, a).expect("caller elaborates");
        let ov = verify(&out).expect("elaborated caller verifies");

        // The Call in bb1 must redirect to a return trampoline that sets `x`'s drop flag to `true` (1)!
        let StmtKind::Call { target: Some(tramp), .. } = ov.stmt(ov.terminator(bb1)).kind else {
            panic!("expected Call terminator in bb1");
        };
        assert_ne!(tramp, bb2, "Call taking `&out x` must redirect to a drop-flag trampoline");
        let mut sets_true = false;
        let trow = ov.block(tramp);
        for s in trow.stmts.start..trow.stmts.end {
            if let StmtKind::Assign { dest, value: Value::Use(Operand::Const(c)) } = ov.stmt(Stmt(s)).kind {
                let l = ov.place(dest).local;
                if matches!(ov.local(l).kind, LocalKind::DropFlag(of) if of == x)
                    && matches!(ov.konst(c).kind, ConstKind::Scalar { bits: 1 })
                {
                    sets_true = true;
                }
            }
        }
        assert!(sets_true, "normal return trampoline of `init(&out x)` must set `x`'s drop flag to `true`");
    }
}

#[test]
fn drop_with_elide_emits_zero_calls_and_goto() {
    use blaze_body::body::{PNode, PTys};
    use crate::{MoveInitState, StructuralDropTree, elaborate_with_inits_drop_with};

    let a = Global;
    let nodes = [
        PNode::Tuple(List::EMPTY),
        PNode::Bool,
        PNode::Adt(ItemKey(0xb0), List::EMPTY),
    ];
    let ptys = PTys::flat(&nodes, &[]);
    let unit_ty = PTy(0);
    let bool_ty = PTy(1);
    let lin_ty = PTy(2);

    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let lin = b.new_local(LocalDecl { ty: lin_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let lin_p = b.local_place(lin);
    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x1), args: List::EMPTY });
    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    b.start(bb0);
    b.push(StmtKind::StorageLive(lin), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );
    b.start(bb1);
    let drop_s = b.terminate(StmtKind::Drop { place: lin_p, target: bb2, unwind: Unwind::Continue }, Span::default());
    b.start(bb2);
    b.push(StmtKind::StorageDead(lin), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build body");
    let v = verify(&input).expect("verify");
    let out = elaborate_with_inits_drop_with(
        v,
        &[(drop_s, MoveInitState::Init)],
        bool_ty,
        ptys,
        |_| NeedsDrop::Yes,
        |_, _| None,
        |s| if s == drop_s { DropWithPlan::Elide } else { DropWithPlan::Normal },
        StructuralDropTree::default(),
        a,
    )
    .expect("Elide elaboration succeeds");
    let ov = verify(&out).expect("Elide body verifies");
    assert!(matches!(ov.stmt(ov.terminator(bb1)).kind, StmtKind::Goto(t) if t == bb2));
    for s in 0..ov.stmts() {
        assert!(!matches!(ov.stmt(Stmt(s)).kind, StmtKind::Drop { .. }), "no Drop rows should remain");
    }
}

#[test]
fn drop_with_structural_3_field_struct_reverse_order_with_unwind_ladder() {
    use blaze_body::body::{PNode, PTys};
    use crate::{
        DropWithCtxTy, MoveInitState, StructuralDropNode, StructuralDropTree, StructuralField,
        StructuralProj, elaborate_with_inits_drop_with,
    };

    let a = Global;
    let nodes = [
        PNode::Tuple(List::EMPTY),
        PNode::Bool,
        PNode::Adt(ItemKey(0xc1), List::EMPTY), // Ctx
        PNode::Ref(Mutbl::Not, PTy(2)),         // &Ctx
        PNode::Adt(ItemKey(0xb1), List::EMPTY), // Buf
        PNode::Adt(ItemKey(0xa1), List::EMPTY), // Ast { a: Buf, b: Buf, c: Buf }
    ];
    let ptys = PTys::flat(&nodes, &[]);
    let unit_ty = PTy(0);
    let bool_ty = PTy(1);
    let ctx_ref_ty = PTy(3);
    let buf_ty = PTy(4);
    let ast_ty = PTy(5);

    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: ctx_ref_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let ast = b.new_local(LocalDecl { ty: ast_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let ast_p = b.local_place(ast);
    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x2), args: List::EMPTY });
    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    b.start(bb0);
    b.push(StmtKind::StorageLive(ast), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(ast_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );
    b.start(bb1);
    let drop_s = b.terminate(StmtKind::Drop { place: ast_p, target: bb2, unwind: Unwind::Continue }, Span::default());
    b.start(bb2);
    b.push(StmtKind::StorageDead(ast), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build body");
    let v = verify(&input).expect("verify");
    let dw_key = ItemKey(0xd009);
    let leaf = StructuralDropNode::DropWith {
        callee: DropWithCallee::Method {
            key: dw_key,
            self_ty: buf_ty,
            ctx_ty: DropWithCtxTy::Direct(ctx_ref_ty),
        },
        context_local: ctx,
        pass: DropWithContextPass::CopyLocal,
        unit_ty: Some(unit_ty),
    };
    let s_nodes = [
        leaf,
        StructuralDropNode::Fields { start: 0, end: 3 },
    ];
    let s_fields = [
        StructuralField { proj: StructuralProj::Field { index: 2, ty: buf_ty }, node: 0, maybe_flag: false },
        StructuralField { proj: StructuralProj::Field { index: 1, ty: buf_ty }, node: 0, maybe_flag: false },
        StructuralField { proj: StructuralProj::Field { index: 0, ty: buf_ty }, node: 0, maybe_flag: false },
    ];
    let tree = StructuralDropTree {
        nodes: &s_nodes,
        fields: &s_fields,
        arms: &[],
        types: Some(ptys),
    };

    let out = elaborate_with_inits_drop_with(
        v,
        &[(drop_s, MoveInitState::Init)],
        bool_ty,
        ptys,
        |_| NeedsDrop::No,
        |_, _| None,
        |s| if s == drop_s { DropWithPlan::Structural { root: 1 } } else { DropWithPlan::Normal },
        tree,
        a,
    )
    .expect("Structural elaboration succeeds");
    let ov = verify(&out).expect("Structural body verifies");

    // Walk normal-path drops from bb1 and verify exact reverse field order: .2, .1, .0!
    let mut dropped_fields = Vec::new();
    let mut cur = bb1;
    for _ in 0..16 {
        match ov.stmt(ov.terminator(cur)).kind {
            StmtKind::Goto(next) => cur = next,
            StmtKind::Call { callee, args, target: Some(next), .. }
                if matches!(ov.callee(callee), Callee::Method { key, .. } if key == dw_key) =>
            {
                let ops: Vec<Operand> = ov.ops(args).collect();
                let Operand::Move(p) = ops[0] else { panic!("expected Move(field)") };
                let Some(Proj::Field { index, .. }) = ov.place(p).proj else { panic!("expected Field proj") };
                dropped_fields.push(index);
                cur = next;
            }
            StmtKind::Return => break,
            other => panic!("unexpected terminator on normal path: {other:?}"),
        }
    }
    assert_eq!(dropped_fields, vec![2, 1, 0], "expected reverse field drop order [2, 1, 0]");
}

#[test]
fn drop_with_structural_array_loop_512_lifo_with_unwind_cleanup() {
    use blaze_body::body::{PNode, PTys};
    use blaze_body::{BinOp, Value};
    use crate::{
        DropWithCtxTy, MoveInitState, StructuralDropNode, StructuralDropTree,
        elaborate_with_inits_drop_with,
    };

    let a = Global;
    let nodes = [
        PNode::Tuple(List::EMPTY),                      // 0: ()
        PNode::Bool,                                    // 1: bool
        PNode::Uint(blaze_body::body::UintTy::Usize),   // 2: usize
        PNode::Adt(ItemKey(0xc1), List::EMPTY),         // 3: Ctx
        PNode::Ref(Mutbl::Not, PTy(3)),                 // 4: &Ctx
        PNode::Adt(ItemKey(0xb1), List::EMPTY),         // 5: Buf
        PNode::ConstValue { ty: PTy(2), bits: 512 },    // 6: 512usize
        PNode::Array(PTy(5), PTy(6)),                   // 7: [Buf; 512]
    ];
    let ptys = PTys::flat(&nodes, &[]);
    let unit_ty = PTy(0);
    let bool_ty = PTy(1);
    let usize_ty = PTy(2);
    let ctx_ref_ty = PTy(4);
    let buf_ty = PTy(5);
    let arr_ty = PTy(7);

    let mut b = BodyBuilder::new_in(a);
    let _ret = b.new_local(LocalDecl { ty: unit_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let ctx = b.new_local(LocalDecl { ty: ctx_ref_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let arr = b.new_local(LocalDecl { ty: arr_ty, kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Mut });
    let arr_p = b.local_place(arr);
    let f_make = b.callee(Callee::FnItem { key: ItemKey(0x3), args: List::EMPTY });
    let bb0 = b.new_block(BlockKind::Normal);
    let bb1 = b.new_block(BlockKind::Normal);
    let bb2 = b.new_block(BlockKind::Normal);
    b.start(bb0);
    b.push(StmtKind::StorageLive(arr), Span::default());
    let no_args = b.operands(&[]);
    b.terminate(
        StmtKind::Call { callee: f_make, args: no_args, dest: Some(arr_p), target: Some(bb1), unwind: Unwind::Continue },
        Span::default(),
    );
    b.start(bb1);
    let drop_s = b.terminate(StmtKind::Drop { place: arr_p, target: bb2, unwind: Unwind::Continue }, Span::default());
    b.start(bb2);
    b.push(StmtKind::StorageDead(arr), Span::default());
    b.terminate(StmtKind::Return, Span::default());

    let input = b.finish().expect("build body");
    let v = verify(&input).expect("verify");
    let dw_key = ItemKey(0xd009);
    let leaf = StructuralDropNode::DropWith {
        callee: DropWithCallee::Method {
            key: dw_key,
            self_ty: buf_ty,
            ctx_ty: DropWithCtxTy::Direct(ctx_ref_ty),
        },
        context_local: ctx,
        pass: DropWithContextPass::CopyLocal,
        unit_ty: Some(unit_ty),
    };
    let s_nodes = [
        leaf,
        StructuralDropNode::ArrayLoop { len: 512, elem_node: 0, usize_ty },
    ];
    let tree = StructuralDropTree {
        nodes: &s_nodes,
        fields: &[],
        arms: &[],
        types: Some(ptys),
    };

    let out = elaborate_with_inits_drop_with(
        v,
        &[(drop_s, MoveInitState::Init)],
        bool_ty,
        ptys,
        |_| NeedsDrop::No,
        |_, _| None,
        |s| if s == drop_s { DropWithPlan::Structural { root: 1 } } else { DropWithPlan::Normal },
        tree,
        a,
    )
    .expect("ArrayLoop elaboration succeeds");
    let ov = verify(&out).expect("ArrayLoop elaborated body verifies");

    // Must be O(1) blocks (not 512 unrolled blocks!).
    assert!(
        ov.blocks() <= 12,
        "ArrayLoop for [Buf; 512] must emit O(1) loop blocks, got {} blocks",
        ov.blocks()
    );

    let mut saw_len_512 = false;
    let mut saw_sub = false;
    let mut saw_indexed_drop_with_normal = false;
    let mut saw_indexed_drop_with_cleanup = false;
    let mut saw_resume = false;
    for bi in 0..ov.blocks() {
        let blk = Block(bi);
        let row = ov.block(blk);
        for si in row.stmts.start..row.stmts.end {
            match ov.stmt(Stmt(si)).kind {
                StmtKind::Assign { value: Value::Use(Operand::Const(c)), .. }
                    if matches!(ov.konst(c).kind, ConstKind::Scalar { bits: 512 }) =>
                {
                    saw_len_512 = true;
                }
                StmtKind::Assign { value: Value::Binary { op: BinOp::Sub, .. }, .. } => {
                    saw_sub = true;
                }
                StmtKind::Call { callee, args, unwind, .. }
                    if matches!(ov.callee(callee), Callee::Method { key, .. } if key == dw_key) =>
                {
                    let ops: Vec<Operand> = ov.ops(args).collect();
                    if let Operand::Move(p) = ops[0]
                        && matches!(ov.place(p).proj, Some(Proj::Index(_)))
                    {
                        if row.kind == BlockKind::Cleanup {
                            assert_eq!(unwind, Unwind::Terminate);
                            saw_indexed_drop_with_cleanup = true;
                        } else {
                            assert!(matches!(unwind, Unwind::Cleanup(_)));
                            saw_indexed_drop_with_normal = true;
                        }
                    }
                }
                StmtKind::Resume => saw_resume = true,
                _ => {}
            }
        }
    }
    assert!(saw_len_512, "expected loop counter initialized to 512");
    assert!(saw_sub, "expected LIFO countdown decrement `idx = idx - 1`");
    assert!(saw_indexed_drop_with_normal, "expected normal-path indexed DropWith call");
    assert!(saw_indexed_drop_with_cleanup, "expected unwind-path indexed DropWith cleanup loop");
    assert!(saw_resume, "expected cleanup loop to terminate at Resume");
}

/// Cleanup-block drops are omitted from `blaze-body-flow::Projected::drop_kinds`, so `InitsDropFacts`
/// conservatively reports `DropState::Maybe` for them. Exact CFG may-init analysis must prove a
/// cleanup `Drop(lin)` is uninitialized when `lin` was either never written yet (constructor unwound
/// before writing `dest`) or already moved into a consuming call before unwinding — avoiding spurious
/// `ElabError::DropWithMissingContext` while still refusing when `lin` IS live on unwind.
#[test]
fn drop_with_cleanup_provably_uninit_avoids_spurious_missing_context_with_live_control() {
    let a = blaze_own::testing::heap().alloc();
    let f_make = ItemKey(0x101);
    let f_consume = ItemKey(0x102);
    let f_may_panic = ItemKey(0x103);

    // 1. Positive A: `lin = make() [unwind -> cleanup]`; `consume(Move(lin)) [unwind -> cleanup]`.
    // On BOTH unwind paths `lin` is provably uninitialized (not yet written on make's unwind,
    // already moved on consume's unwind). Even with `DropState::Maybe` + `MissingContext` on
    // `cleanup`'s `Drop(lin)`, elaboration must remove the dead cleanup drop cleanly!
    {
        let mut b = BodyBuilder::new_in(a);
        let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Not });
        let tmp = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Temp(ExprId(0), Role::Value), mutbl: Mutbl::Mut });
        let lin_p = b.local_place(lin);
        let tmp_p = b.local_place(tmp);
        let c_make = b.callee(Callee::FnItem { key: f_make, args: List::EMPTY });
        let c_consume = b.callee(Callee::FnItem { key: f_consume, args: List::EMPTY });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb_clean = b.new_block(BlockKind::Cleanup);
        let bb_res = b.new_block(BlockKind::Cleanup);

        b.start(bb0);
        b.push(StmtKind::StorageLive(lin), Span::default());
        let no_args = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: c_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Cleanup(bb_clean) },
            Span::default(),
        );

        b.start(bb1);
        let mv = b.operands(&[Operand::Move(lin_p)]);
        b.terminate(
            StmtKind::Call { callee: c_consume, args: mv, dest: Some(tmp_p), target: Some(bb2), unwind: Unwind::Cleanup(bb_clean) },
            Span::default(),
        );

        b.start(bb2);
        b.push(StmtKind::StorageDead(lin), Span::default());
        b.terminate(StmtKind::Return, Span::default());

        b.start(bb_clean);
        let clean_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb_res, unwind: Unwind::Terminate }, Span::default());

        b.start(bb_res);
        b.terminate(StmtKind::Resume, Span::default());

        let input = b.finish().expect("build provably-uninit cleanup body");
        let v = verify(&input).expect("verify input");
        let at = [(clean_drop, DropState::Maybe)];
        let plans = [(clean_drop, DropWithPlan::MissingContext { required_ty: PTy(7) })];
        let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 7] };
        let out = elaborate_planted(v, &facts, a, Plant::None)
            .expect("provably-uninit cleanup DropWith must be removed without MissingContext");
        verify(&out).expect("elaborated body verifies");
        let printed = print(&out);
        assert!(!printed.contains("drop _1"), "dead cleanup drop must be removed:\n{printed}");
    }

    // 2. Negative soundness control: `lin = make() -> bb1; may_panic() [unwind -> cleanup]; consume(Move(lin))`.
    // On `may_panic`'s unwind edge `lin` IS still live, so `DropState::Maybe` + `MissingContext`
    // MUST still return `Err(ElabError::DropWithMissingContext)`!
    {
        let mut b = BodyBuilder::new_in(a);
        let _ret = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let lin = b.new_local(LocalDecl { ty: PTy(2), kind: LocalKind::Binding(PatId(0)), mutbl: Mutbl::Not });
        let tmp = b.new_local(LocalDecl { ty: PTy(0), kind: LocalKind::Temp(ExprId(0), Role::Value), mutbl: Mutbl::Mut });
        let lin_p = b.local_place(lin);
        let tmp_p = b.local_place(tmp);
        let c_make = b.callee(Callee::FnItem { key: f_make, args: List::EMPTY });
        let c_panic = b.callee(Callee::FnItem { key: f_may_panic, args: List::EMPTY });
        let c_consume = b.callee(Callee::FnItem { key: f_consume, args: List::EMPTY });

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        let bb3 = b.new_block(BlockKind::Normal);
        let bb_clean = b.new_block(BlockKind::Cleanup);
        let bb_res = b.new_block(BlockKind::Cleanup);

        b.start(bb0);
        b.push(StmtKind::StorageLive(lin), Span::default());
        let no_args = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: c_make, args: no_args, dest: Some(lin_p), target: Some(bb1), unwind: Unwind::Continue },
            Span::default(),
        );

        b.start(bb1);
        let no_args2 = b.operands(&[]);
        b.terminate(
            StmtKind::Call { callee: c_panic, args: no_args2, dest: Some(tmp_p), target: Some(bb2), unwind: Unwind::Cleanup(bb_clean) },
            Span::default(),
        );

        b.start(bb2);
        let mv = b.operands(&[Operand::Move(lin_p)]);
        b.terminate(
            StmtKind::Call { callee: c_consume, args: mv, dest: Some(tmp_p), target: Some(bb3), unwind: Unwind::Continue },
            Span::default(),
        );

        b.start(bb3);
        b.push(StmtKind::StorageDead(lin), Span::default());
        b.terminate(StmtKind::Return, Span::default());

        b.start(bb_clean);
        let clean_drop = b.terminate(StmtKind::Drop { place: lin_p, target: bb_res, unwind: Unwind::Terminate }, Span::default());

        b.start(bb_res);
        b.terminate(StmtKind::Resume, Span::default());

        let input = b.finish().expect("build live cleanup body");
        let v = verify(&input).expect("verify input");
        let at = [(clean_drop, DropState::Maybe)];
        let plans = [(clean_drop, DropWithPlan::MissingContext { required_ty: PTy(7) })];
        let facts = DropWithFacts { at: &at, plans: &plans, no_drop: &[0, 1, 2, 7] };
        assert_eq!(
            elaborate_planted(v, &facts, a, Plant::None).err(),
            Some(ElabError::DropWithMissingContext { stmt: clean_drop, place: lin_p, required_ty: PTy(7) }),
            "soundness control: live DropWith on unwind MUST still fail with DropWithMissingContext",
        );
    }
}
