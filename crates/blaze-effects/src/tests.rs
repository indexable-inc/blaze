//! The summary and its checks on bodies in blaze-body's text form, with facts by type handle.
//! Each case names the line whose removal (or the table row whose change) flips it.
//!
//! Types: t0 `()`, t1 `u32`, t2 `&Cell<u32>`, t3 `Cell<u32>`, t4 `*const Cell<u32>`,
//! t5 `*mut u32`, t6 `&mut Cell<u32>`, t7 a closure capturing a `&Cell<u32>`, t8 `&t7`,
//! t9 a closure capturing nothing, t10 `&t9`, t11 `&u32`, t12 `&AtomicU32`, t13 `AtomicU32`.
//!
//! Items: k10 `Cell::set` as its body is after inlining `UnsafeCell::get` (the shared pointer
//! made mutable: the one primitive); k20 a `static X: AtomicU32`; k21 a `static Y: u32`; k40 a
//! memo's `get_or_compute<#[blaze::pure] F>`; k50 `__rust_alloc`.

use core::convert::Infallible;

use blaze_body::body::{ItemKey, Mutbl, PTy};
use blaze_body::{Callee, parse, verify};
use blaze_own::Alloc;
use blaze_ty::effect_ty::{EffectError, EffectSet};

use crate::check::{Declared, Judged, check_bound_args, check_declared, chain, judge};
use crate::facts::{Answer, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use crate::scan::{Cause, Op, ScanError, scan};
use crate::solve::{Known, Solver, Source};

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

const fn r(mutbl: Mutbl, to: u32) -> Shape {
    Shape::Ref { mutbl, pointee: PTy(to) }
}

const SHAPES: [Shape; 14] = [
    Shape::Scalar,
    Shape::Scalar,
    r(Mutbl::Not, 3),
    Shape::Other,
    Shape::Ptr { mutbl: Mutbl::Not, pointee: PTy(3) },
    Shape::Ptr { mutbl: Mutbl::Mut, pointee: PTy(1) },
    r(Mutbl::Mut, 3),
    Shape::Other,
    r(Mutbl::Not, 7),
    Shape::Other,
    r(Mutbl::Not, 9),
    r(Mutbl::Not, 1),
    r(Mutbl::Not, 13),
    Shape::Other,
];

/// `Cell::set(&self, v)`: `*UnsafeCell::get(&self.value) = v`, `get` being
/// `self as *const UnsafeCell<T> as *const T as *mut T`. Removing the `cast` line makes it pure.
const CELL_SET: &str = "\
local _0: t0 return
local _1: t2 arg 0
local _2: t1 arg 1
local _3: t4 temp e0 value
local _4: t5 temp e1 value
bb0:
  _3 = raw const _1.* @0..4
  _4 = cast ptr_to_ptr(copy _3) as t5 @5..9
  _4.* = copy _2 @10..14
  return
";

/// `fn bump(c: &Cell<u32>) { c.set(1) }`.
const BUMP: &str = "\
local _0: t0 return
local _1: t2 arg 0
const c0 = scalar 0x1: t1
bb0:
  call fn k10<0,0>(copy _1, const c0) -> _0 then bb1 unwind continue @0..12
bb1:
  return
";

/// `fn outer(c: &Cell<u32>) { bump(c) }`: two levels above the primitive.
const OUTER: &str = "\
local _0: t0 return
local _1: t2 arg 0
bb0:
  call fn k11<0,0>(copy _1) -> _0 then bb1 unwind continue @0..8
bb1:
  return
";

/// `fn on_mine(c: &mut Cell<u32>) { (&*c).set(1) }`: the cell is the caller's to hand over
/// exclusively, so mutating it is no `state` (the root's judgement by the `&mut` parameter).
const ON_MINE: &str = "\
local _0: t0 return
local _1: t6 arg 0
local _2: t2 temp e0 borrow
const c0 = scalar 0x1: t1
origin 'o0
bb0:
  _2 = borrow shared _1.* L0 'o0 @0..3
  call fn k10<0,0>(copy _2, const c0) -> _0 then bb1 unwind continue @4..16
bb1:
  return
";

/// `fn local() { let c = Cell::new(0); c.set(1) }`: a cell of its own.
const LOCAL_CELL: &str = "\
local _0: t0 return
local _1: t3 temp e0 value
local _2: t2 temp e1 borrow
const c0 = scalar 0x1: t1
origin 'o0
bb0:
  _2 = borrow shared _1 L0 'o0 @0..3
  call fn k10<0,0>(copy _2, const c0) -> _0 then bb1 unwind continue @4..16
bb1:
  return
";

/// `fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }`.
const ADD: &str = "\
local _0: t1 return
local _1: t1 arg 0
local _2: t1 arg 1
bb0:
  _0 = add(copy _1, copy _2) @0..5
  return
";

/// `fn read() -> u32 { X.load(Relaxed) }` with `X: AtomicU32` (k20), the load not even
/// reached: taking the address of an interior-mutable static is `state`.
const READ_ATOMIC: &str = "\
local _0: t1 return
local _1: t12 temp e0 value
const c0 = static k20: t12
bb0:
  _1 = const c0 @0..1
  return
";

/// `fn read() -> u32 { Y }` with `Y: u32` (k21): a frozen static, no `state`.
const READ_FROZEN: &str = "\
local _0: t1 return
local _1: t11 temp e0 value
const c0 = static k21: t11
bb0:
  _1 = const c0 @0..1
  _0 = copy _1.* @2..3
  return
";

/// `fn make() { __rust_alloc(8, 8) }`.
const MAKE: &str = "\
local _0: t0 return
const c0 = scalar 0x8: t1
bb0:
  call fn k50<0,0>(const c0, const c0) -> _0 then bb1 unwind continue @0..9
bb1:
  return
";

/// `fn f() { g() }`, k18.
const F: &str = "\
local _0: t0 return
bb0:
  call fn k19<0,0>() -> _0 then bb1 unwind continue @0..3
bb1:
  return
";

/// `fn g() { f() }`, k19.
const G: &str = "\
local _0: t0 return
bb0:
  call fn k18<0,0>() -> _0 then bb1 unwind continue @0..3
bb1:
  return
";

/// `fn f2() { g2() }`, k1a.
const F2: &str = "\
local _0: t0 return
bb0:
  call fn k1b<0,0>() -> _0 then bb1 unwind continue @0..4
bb1:
  return
";

/// `fn g2() { X; f2() }`, k1b: one of the pair reads the atomic. Removing the `const c0` row
/// line (`_1 = const c0`) makes both pure again.
const G2: &str = "\
local _0: t0 return
local _1: t12 temp e0 value
const c0 = static k20: t12
bb0:
  _1 = const c0 @0..1
  call fn k1a<0,0>() -> _0 then bb1 unwind continue @2..6
bb1:
  return
";

/// The closure `|| c.set(1)` (k30), its environment `&{closure}` holding the `&Cell<u32>`.
/// Removing the `call` line makes it pure.
const CAPTURING: &str = "\
local _0: t0 return
local _1: t8 arg 0
local _2: t2 temp e0 value
const c0 = scalar 0x1: t1
bb0:
  _2 = copy _1.*.0:t2 @0..1
  call fn k10<0,0>(copy _2, const c0) -> _0 then bb1 unwind continue @2..10
bb1:
  return
";

/// The closure `|| 7` (k31).
const NO_CAPTURE: &str = "\
local _0: t1 return
local _1: t10 arg 0
const c0 = scalar 0x7: t1
bb0:
  _0 = const c0 @0..1
  return
";

/// `fn use_memo(c: &Cell<u32>) { MEMO.get_or_compute(|| c.set(1)) }` (k32).
const PASS_CAPTURING: &str = "\
local _0: t0 return
local _1: t2 arg 0
local _2: t7 temp e0 value
bb0:
  _2 = closure t7 (copy _1) @0..9
  call fn k40<0,0>(move _2) -> _0 then bb1 unwind continue @10..30
bb1:
  return
";

/// `fn use_memo() { MEMO.get_or_compute(|| 7) }` (k33).
const PASS_NO_CAPTURE: &str = "\
local _0: t0 return
local _1: t9 temp e0 value
bb0:
  _1 = closure t9 () @0..4
  call fn k40<0,0>(move _1) -> _0 then bb1 unwind continue @5..25
bb1:
  return
";

/// The world: bodies by key, statics, rows of foreign functions, bounds of parameters, and the
/// closure types' bodies.
struct World {
    bodies: &'static [(u128, &'static str)],
    /// Keys whose body is known to exist but whose record is not made yet: asked, they are a need.
    pending: &'static [u128],
}

/// `fn gpu_leaf() { gpu_barrier() }`: device + convergent intrinsic leaf.
const GPU_LEAF: &str = "\
local _0: t0 return
bb0:
  call fn k60<0,0>() -> _0 then bb1 unwind continue @0..13
bb1:
  return
";

/// `fn gpu_caller() { gpu_leaf() }`: convergent propagates up the call graph.
const GPU_CALLER: &str = "\
local _0: t0 return
bb0:
  call fn k61<0,0>() -> _0 then bb1 unwind continue @0..10
bb1:
  return
";

/// `fn gpu_alloc_bad() { gpu_leaf(); __rust_alloc() }`: device body calling host alloc.
const GPU_ALLOC_BAD: &str = "\
local _0: t0 return
bb0:
  call fn k61<0,0>() -> _0 then bb1 unwind continue @0..10
bb1:
  call fn k50<0,0>() -> _0 then bb2 unwind continue @12..24
bb2:
  return
";

const BODIES: &[(u128, &str)] = &[
    (0x10, CELL_SET),
    (0x11, BUMP),
    (0x12, OUTER),
    (0x13, LOCAL_CELL),
    (0x14, ADD),
    (0x15, READ_ATOMIC),
    (0x16, READ_FROZEN),
    (0x17, MAKE),
    (0x18, F),
    (0x19, G),
    (0x1a, F2),
    (0x1b, G2),
    (0x30, CAPTURING),
    (0x31, NO_CAPTURE),
    (0x32, PASS_CAPTURING),
    (0x33, PASS_NO_CAPTURE),
    (0x34, ON_MINE),
    (0x61, GPU_LEAF),
    (0x62, GPU_CALLER),
    (0x63, GPU_ALLOC_BAD),
];

const WORLD: World = World { bodies: BODIES, pending: &[] };

impl EffectFacts for World {
    type Inst = u128;
    type Need = u128;
    type Error = Infallible;

    fn shape(&self, ty: PTy) -> Result<Answer<Shape, u128>, Infallible> {
        match SHAPES.get(usize::try_from(ty.0).unwrap_or(usize::MAX)) {
            Some(s) => Ok(Answer::Have(*s)),
            None => panic!("no shape for t{}", ty.0),
        }
    }

    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, u128>, Infallible> {
        Ok(Answer::Have(match key.0 {
            0x20 => StaticKind::Interior,
            0x21 => StaticKind::Frozen,
            k => panic!("no static k{k:x}"),
        }))
    }

    fn callee(&self, callee: Callee) -> Result<Answer<Target<u128>, u128>, Infallible> {
        let key = match callee {
            Callee::FnItem { key, .. } | Callee::Method { key, .. } => key.0,
            Callee::Intrinsic { .. } => return Ok(Answer::Have(Target::Row { row: EffectSet::PURE, from: RowFrom::Intrinsic })),
            Callee::Value(_) => panic!("a value callee is asked through `callable`"),
        };
        Ok(Answer::Have(match key {
            0x40 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Trusted },
            0x50 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Foreign },
            0x60 => Target::Row {
                row: crate::facts::intrinsic_effect_row("gpu_barrier").expect("gpu_barrier row"),
                from: RowFrom::Intrinsic,
            },
            k if self.bodies.iter().any(|(b, _)| *b == k) || self.pending.contains(&k) => Target::Body(k),
            _ => Target::Unseen(Unseen::Foreign),
        }))
    }

    fn callable(&self, ty: PTy) -> Result<Answer<Target<u128>, u128>, Infallible> {
        Ok(Answer::Have(match ty.0 {
            7 => Target::Body(0x30),
            9 => Target::Body(0x31),
            _ => Target::Unseen(Unseen::FnPtr),
        }))
    }

    fn drop_glue(&self, _ty: PTy) -> Result<Answer<Option<Target<u128>>, u128>, Infallible> {
        Ok(Answer::Have(None))
    }

    fn bound(&self, callee: Callee, arg: u32) -> Result<Answer<Option<EffectSet>, u128>, Infallible> {
        Ok(Answer::Have(match (callee, arg) {
            (Callee::FnItem { key, .. }, 0) if key.0 == 0x40 => Some(EffectSet::PURE_BOUND),
            _ => None,
        }))
    }
}

/// Scans each body the solver asks for, out of the world's texts.
struct Src<'w> {
    world: &'w World,
}

impl<'w> Source<'static> for Src<'w> {
    type Inst = u128;
    type Need = u128;
    type Error = ScanError<Infallible>;

    fn ask(&mut self, inst: u128) -> Result<Answer<Known<'static, u128>, u128>, ScanError<Infallible>> {
        if self.world.pending.contains(&inst) {
            return Ok(Answer::Need(inst));
        }
        let Some((_, text)) = self.world.bodies.iter().find(|(k, _)| *k == inst) else {
            panic!("no body k{inst:x}");
        };
        let a = alloc();
        let body = parse(text, a).unwrap_or_else(|e| panic!("{e:?} in:\n{text}"));
        let v = verify(&body).unwrap_or_else(|e| panic!("refused: {e:?}:\n{text}"));
        Ok(match scan(v, self.world, a)? {
            Answer::Have(s) => Answer::Have(Known::Scan(s)),
            Answer::Need(n) => Answer::Need(n),
        })
    }
}

fn solved(world: &World, roots: &[u128]) -> Solver<'static, u128> {
    let mut solver = Solver::new(alloc());
    let mut src = Src { world };
    for &root in roots {
        match solver.solve(root, &mut src) {
            Ok(Answer::Have(())) => {}
            Ok(Answer::Need(n)) => panic!("needs k{n:x}"),
            Err(e) => panic!("{e:?}"),
        }
    }
    solver
}

fn judged(root: u128) -> Judged<u128> {
    let solver = solved(&WORLD, &[root]);
    match solver.summary(root) {
        Some(s) => judge(s),
        None => panic!("k{root:x} not settled"),
    }
}

fn pure(root: u128) -> Result<(), crate::check::Violation<u128>> {
    check_declared(&judged(root), Declared::Bound(EffectSet::PURE_BOUND))
}

/// The bodies a refusal's chain walks for `word` (index into `EffectSet::WORDS`).
fn chain_bodies(root: u128, word: usize) -> std::vec::Vec<u128> {
    let solver = solved(&WORLD, &[root]);
    let Some(s) = solver.summary(root) else { panic!("not settled") };
    let j = judge(s);
    let Some(first) = j.witness[word] else { panic!("k{root:x} has no word {word}") };
    let steps = chain(root, first, word, |i| solver.summary(i), alloc());
    steps.iter().map(|s| s.body).collect()
}

const STATE: usize = 4;

// ---- accepted ----

#[test]
fn a_pure_fn_is_pure() {
    // Flips: give ADD a `call fn k10` on a shared cell (as BUMP has).
    assert_eq!(judged(0x14).row, EffectSet::PURE);
    assert_eq!(pure(0x14), Ok(()));
}

#[test]
fn an_allocating_fn_declared_expect_alloc() {
    // Flips: removing MAKE's `call fn k50` line makes `expect(alloc)` stale.
    let j = judged(0x17);
    assert_eq!(j.row, EffectSet::ALLOC);
    assert_eq!(check_declared(&j, Declared::Exact(EffectSet::ALLOC)), Ok(()));
    // The rejected control: the same body declared `expect()`.
    let v = check_declared(&j, Declared::Exact(EffectSet::PURE)).unwrap_err();
    assert_eq!(v.error, EffectError::UndeclaredEffects { missing: EffectSet::ALLOC });
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Row(RowFrom::Foreign)));
    // And a word declared that no site has is stale.
    let stale = check_declared(&j, Declared::Exact(EffectSet::ALLOC.union(EffectSet::PANIC))).unwrap_err();
    assert_eq!(stale.error, EffectError::UnfulfilledEffects { extra: EffectSet::PANIC });
}

#[test]
fn own_cell_and_exclusive_cell_are_not_state() {
    // Flips: LOCAL_CELL's `_2 = borrow shared _1` borrowing a parameter instead; ON_MINE's
    // parameter typed t2 (`&Cell`) instead of t6 (`&mut Cell`).
    assert_eq!(pure(0x13), Ok(()));
    assert_eq!(pure(0x34), Ok(()));
}

#[test]
fn a_frozen_static_is_not_state() {
    // Flips: k21's row in `static_kind` set to `Interior`.
    assert_eq!(pure(0x16), Ok(()));
}

#[test]
fn a_no_capture_closure_passes_a_pure_bound() {
    // Flips: PASS_NO_CAPTURE passing a t7 closure (CAPTURING's body) instead.
    let solver = solved(&WORLD, &[0x31, 0x33]);
    let Some(caller) = solver.summary(0x33) else { panic!("not settled") };
    assert_eq!(caller.row, EffectSet::ALLOC);
    let scan = scan_of(0x33);
    let bad = check_bound_args(&scan, |i| solver.summary(i), alloc()).unwrap_or_else(|i| panic!("k{i:x} unsolved"));
    assert!(bad.is_empty());
}

// ---- rejected ----

#[test]
fn a_pure_fn_writing_a_cell() {
    // Flips: removing CELL_SET's `cast ptr_to_ptr` line (BUMP is then pure).
    let v = pure(0x11).unwrap_err();
    assert_eq!(v.word, EffectSet::STATE);
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
    assert_eq!(chain_bodies(0x11, STATE), [0x11, 0x10]);
}

#[test]
fn a_pure_fn_writing_a_cell_two_levels_down() {
    // Flips: the same line; the chain names both levels and ends at the primitive.
    assert!(pure(0x12).is_err());
    assert_eq!(chain_bodies(0x12, STATE), [0x12, 0x11, 0x10]);
    let solver = solved(&WORLD, &[0x12]);
    let Some(leaf) = solver.summary(0x10) else { panic!("not settled") };
    let Some(via) = leaf.via.first() else { panic!("k10 has no via") };
    assert_eq!(via.witness.cause, Cause::Op(Op::SharedToMut));
}

#[test]
fn a_pure_fn_reading_a_static_atomic() {
    // Flips: k20's row in `static_kind` set to `Frozen`.
    let v = pure(0x15).unwrap_err();
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Op(Op::InteriorStatic(ItemKey(0x20)))));
}

#[test]
fn a_closure_capturing_a_cell_fails_a_pure_bound() {
    // Flips: removing CAPTURING's `call fn k10` line.
    let solver = solved(&WORLD, &[0x30, 0x32]);
    let scan = scan_of(0x32);
    let bad = check_bound_args(&scan, |i| solver.summary(i), alloc()).unwrap_or_else(|i| panic!("k{i:x} unsolved"));
    assert_eq!(bad.len(), 1);
    assert_eq!(bad[0].extra, EffectSet::STATE);
    assert_eq!(bad[0].arg.value, Target::Body(0x30));
    assert_eq!(bad[0].witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
}

#[test]
fn mutual_recursion_one_impure_rejects_both() {
    // The pure pair: recursion is `diverge`, which `pure` allows.
    for k in [0x18, 0x19] {
        let j = judged(k);
        assert_eq!(j.row, EffectSet::DIVERGE, "k{k:x}");
        assert_eq!(check_declared(&j, Declared::Bound(EffectSet::PURE_BOUND)), Ok(()));
    }
    // Flips: removing G2's `_1 = const c0` line: both pure again.
    for k in [0x1a, 0x1b] {
        let v = pure(k).unwrap_err();
        assert_eq!(v.word, EffectSet::STATE, "k{k:x}");
    }
    assert_eq!(chain_bodies(0x1a, STATE), [0x1a, 0x1b]);
}

// ---- needs ----

#[test]
fn a_missing_callee_is_a_need_then_resumes() {
    // OUTER calls BUMP; while BUMP's record is not made the solve says so, never "pure".
    let waiting = World { bodies: BODIES, pending: &[0x11] };
    let mut solver = Solver::new(alloc());
    let got = solver.solve(0x12, &mut Src { world: &waiting });
    assert!(matches!(got, Ok(Answer::Need(0x11))));
    assert!(solver.summary(0x12).is_none());
    // Made: the same solver resumes on top of what it kept.
    let got = solver.solve(0x12, &mut Src { world: &WORLD });
    assert!(matches!(got, Ok(Answer::Have(()))));
    let Some(s) = solver.summary(0x12) else { panic!("not settled") };
    assert!(judge(s).row.contains(EffectSet::STATE));
}

#[test]
fn convergent_propagates_up_call_graph_and_device_forbids_host_alloc() {
    // Leaf and caller both acquire DEVICE | CONVERGENT from `gpu_barrier`.
    let dev_conv = EffectSet::DEVICE.union(EffectSet::CONVERGENT);
    let j_leaf = judged(0x61);
    assert_eq!(j_leaf.row, dev_conv);
    assert_eq!(check_declared(&j_leaf, Declared::Exact(dev_conv)), Ok(()));

    let j_caller = judged(0x62);
    assert_eq!(j_caller.row, dev_conv);
    assert_eq!(check_declared(&j_caller, Declared::Exact(dev_conv)), Ok(()));
    // Caller declaring only `expect(device)` fails because `convergent` propagated up.
    let missing_conv = check_declared(&j_caller, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
    assert_eq!(missing_conv.word, EffectSet::CONVERGENT);
    assert_eq!(chain_bodies(0x62, 7), [0x62, 0x61]);

    // A device body calling host `alloc` is refused even if someone forged a bound allowing
    // `ALL_HOST_AND_DEVICE`.
    let j_bad = judged(0x63);
    assert!(j_bad.row.contains(EffectSet::DEVICE));
    assert!(j_bad.row.contains(EffectSet::ALLOC));
    let v_exact = check_declared(&j_bad, Declared::Exact(dev_conv.union(EffectSet::ALLOC))).unwrap_err();
    assert_eq!(v_exact.word, EffectSet::ALLOC);
    let v_bound = check_declared(&j_bad, Declared::Bound(EffectSet::ALL_HOST_AND_DEVICE)).unwrap_err();
    assert_eq!(v_bound.word, EffectSet::ALLOC);
}

#[test]
fn host_unseen_and_bound_marks_do_not_inject_device_effect() {
    // Host bound marks (`noalloc`, `nopanic`, `nonblocking`) start from `HOST_ALL`, never `DEVICE`.
    let noalloc_nopanic = Declared::from_marks(false, true, true, false).expect("bound");
    assert_eq!(
        noalloc_nopanic,
        Declared::Bound(EffectSet::HOST_ALL.difference(EffectSet::ALLOC).difference(EffectSet::PANIC))
    );
    let Declared::Bound(b) = noalloc_nopanic else { unreachable!() };
    assert!(!b.contains(EffectSet::DEVICE));
    assert!(!b.contains(EffectSet::CONVERGENT));

    // A body calling an unseen foreign function acquires `HOST_ALL` (NOT `DEVICE`), so a host
    // function declaring `nonblocking` fails ONLY on `block`, never on spurious `device_violations`.
    const CALL_UNSEEN: &str = "\
local _0: t0 return
bb0:
  call fn k99<0,0>() -> _0 then bb1 unwind continue @0..8
bb1:
  return
";
    let w = World { bodies: &[(0x70, CALL_UNSEEN)], pending: &[] };
    let mut solver = Solver::new(alloc());
    assert!(matches!(solver.solve(0x70, &mut Src { world: &w }), Ok(Answer::Have(()))));
    let j = judge(solver.summary(0x70).expect("settled"));
    assert_eq!(j.row, EffectSet::HOST_ALL);
    assert!(!j.row.contains(EffectSet::DEVICE));

    // Host `nonblocking` bound: only `block` is missing (NOT `alloc`/`suspend`).
    let nonblocking = Declared::from_marks(false, false, false, true).expect("nonblocking");
    let v_host = check_declared(&j, nonblocking).unwrap_err();
    assert_eq!(v_host.error, EffectError::UndeclaredEffects { missing: EffectSet::BLOCK });

    // Calling a trusted `noalloc`+`nopanic` host function (`bound = HOST_ALL - {ALLOC, PANIC}`)
    // from another `noalloc`+`nopanic` host function passes cleanly.
    let trusted_host: Judged<u128> = Judged { row: b, witness: [None; crate::EFFECT_BITS] };
    assert_eq!(check_declared(&trusted_host, noalloc_nopanic), Ok(()));

    // Device code calling an unseen host function is STILL refused by `device_violations`.
    let v_dev = check_declared(&j, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
    assert_eq!(v_dev.error, EffectError::UndeclaredEffects { missing: EffectSet::DEVICE_FORBIDDEN });
}

/// The bound arguments of `inst`'s scan.
fn scan_of(inst: u128) -> std::vec::Vec<crate::scan::BoundArg<u128>> {
    let mut src = Src { world: &WORLD };
    match src.ask(inst) {
        Ok(Answer::Have(Known::Scan(s))) => s.bound_args.iter().copied().collect(),
        _ => panic!("k{inst:x} did not scan"),
    }
}

#[test]
fn foreign_and_core_arch_effect_tables_are_honest() {
    use crate::{EffectSet, core_arch_intrinsic_effect_row, foreign_effect_row};

    // Pure C memory/string primitives.
    assert_eq!(foreign_effect_row("memcmp"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("memcpy"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("strlen"), Some(EffectSet::PURE));

    // Non-blocking, non-allocating OS queries have STATE only (no ALLOC/PANIC/BLOCK).
    for sym in [
        "pthread_self",
        "pthread_threadid_np",
        "pthread_get_stackaddr_np",
        "pthread_get_stacksize_np",
        "pthread_getattr_np",
        "pthread_attr_getstack",
        "pthread_attr_destroy",
        "clock_gettime",
        "mach_absolute_time",
        "mach_timebase_info",
        "getpid",
        "__error",
        "__errno_location",
    ] {
        let row = foreign_effect_row(sym).expect("known non-blocking OS query");
        assert_eq!(row, EffectSet::STATE, "{sym}");
        assert!(!row.contains(EffectSet::ALLOC), "{sym}");
        assert!(!row.contains(EffectSet::PANIC), "{sym}");
        assert!(!row.contains(EffectSet::BLOCK), "{sym}");
    }

    // Blocking syscalls honestly include BLOCK (and never falsely claim nonblocking).
    for sym in ["read", "write", "openat", "close", "poll", "kevent", "nanosleep", "waitpid", "pthread_mutex_lock"] {
        let row = foreign_effect_row(sym).expect("known blocking syscall");
        assert!(row.contains(EffectSet::BLOCK), "{sym} must include BLOCK");
        assert!(row.contains(EffectSet::STATE), "{sym} must include STATE");
        assert!(!row.contains(EffectSet::ALLOC), "{sym} does not allocate");
        assert!(!row.contains(EffectSet::PANIC), "{sym} does not panic");
    }

    // Allocating C calls honestly include ALLOC.
    for sym in ["malloc", "calloc", "realloc", "free", "setenv", "realpath", "dlopen", "posix_spawnattr_init"] {
        let row = foreign_effect_row(sym).expect("known allocating C call");
        assert!(row.contains(EffectSet::ALLOC), "{sym} must include ALLOC");
    }

    // Unknown or arbitrary-callback foreign symbols stay None (Unseen::Foreign).
    assert_eq!(foreign_effect_row("pthread_create"), None);
    assert_eq!(foreign_effect_row("dl_iterate_phdr"), None);
    assert_eq!(foreign_effect_row("some_unknown_c_symbol"), None);

    // Pure core_arch CRC32 / LLVM intrinsics.
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cd"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cb"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("crc32_64_64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.aarch64.crc32cx"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.x86.sse42.crc32.64.64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("__isb"), Some(EffectSet::STATE));
    assert_eq!(core_arch_intrinsic_effect_row("unknown_llvm_intrinsic"), None);
}
