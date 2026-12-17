//! The differential test (certificates.md, "The differential test"): for each goal the solver
//! answers `yes` over blaze-solve's test world, a hand-built derivation of it checks; each
//! planted wrong derivation is refused with the error that names its row; truncated or flipped
//! bytes are a typed error or a refusal, never a panic; and the questions half: an impl that
//! could match moves a question, an unrelated one moves none and the derivation still checks.
//!
//! A case's first goal is the root, the solver's; the rest are the derivation's step goals, in
//! the order the fixture's rows name them (each `=> yes` as well, so the solver agrees on every
//! step).

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;
use blaze_solve::assembly::{Clause, EnvId, Goal};
use blaze_solve::eval::{Answer, Solver};
use blaze_solve::facts::{Read, Stopping};
use blaze_solve::term::{Def, Pred, Ty, TyKind, TypingMode, UintTy};
use blaze_solve::testing::parse::{CaseA, CheckA, DeclA, parse_file};
use blaze_solve::testing::run::PRELUDE;
use blaze_solve::testing::tys::TestTys;
use blaze_solve::testing::world::{Arena, Scope, World, def_of};
use blaze_solve::tys::Tys;
use blaze_solve::witness::{Emit, NoDerivation};

use crate::check::{CheckError, Checker};
use crate::derivation::{Builder, Builtin, By, FormatError, StepId, View};
use crate::guarded::{Guarded, guard};
use crate::questions::Questions;
use crate::{Today, today};

pub(crate) fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// One case's world, arena, solver and environment.
pub(crate) struct Fx<E = NoDerivation> {
    pub(crate) world: World,
    pub(crate) case: CaseA,
    pub(crate) tys: TestTys,
    vars: BTreeMap<String, Ty>,
    pub(crate) solver: Solver<'static, E>,
    pub(crate) env: EnvId,
}

/// The world of `text` (one case) on the prelude, `extra` declarations added to the case's.
pub(crate) fn fixture(text: &str, extra: &str) -> Fx {
    fixture_with(text, extra, NoDerivation)
}

/// [`fixture`] with a solver recording into `emit` (emit_tests.rs).
pub(crate) fn fixture_with<E: Emit>(text: &str, extra: &str, emit: E) -> Fx<E> {
    let prelude = parse_file(PRELUDE).unwrap_or_else(|e| panic!("the prelude: {e}"));
    let f = parse_file(text).unwrap_or_else(|e| panic!("the fixture: {e}"));
    let x = parse_file(extra).unwrap_or_else(|e| panic!("the extra decls: {e}"));
    let [case] = f.cases.as_slice() else { panic!("{} cases, want one", f.cases.len()) };
    let alloc = alloc();
    let world = with alloc = alloc {
        let mut decls = guard(CapVec::<(u32, &DeclA)>::new(), alloc);
        decls.get_mut().extend_from_iter(prelude.decls.iter().map(|(l, d)| (*l, d)));
        decls.get_mut().extend_from_iter(f.decls.iter().map(|(l, d)| (*l, d)));
        decls.get_mut().extend_from_iter(case.decls.iter().map(|(l, d)| (*l, d)));
        // Last, so every declaration before keeps its place.
        decls.get_mut().extend_from_iter(x.decls.iter().map(|(l, d)| (*l, d)));
        World::build(decls.as_slice()).unwrap_or_else(|e| panic!("the world: {e}"))
    };
    let mut tys = TestTys::new();
    let mut vars = Default::default();
    let mut solver = Solver::with_emit_in(alloc, emit);
    let sc = Scope { params: &case.params, bound: &[] };
    let mut cl: Vec<Clause> = Vec::new();
    {
        let mut a = Arena { tys: &mut tys, vars: &mut vars };
        for p in &case.env {
            world.names.pred(&mut a, sc, case.line, p, &mut cl).unwrap_or_else(|e| panic!("the env: {e}"));
        }
        with alloc = alloc {
            let sized = guard(CapVec::from_elem(false, case.params.len()), alloc);
            world.names.case_sized(&mut a, case.line, sized.as_slice(), &mut cl).unwrap_or_else(|e| panic!("the env: {e}"));
        }
    }
    let mut reads = blaze_own::Vec::new_in(alloc);
    let env = solver.env(&mut tys, &world, &cl, &mut reads).unwrap_or_else(|s| panic!("the env: {s:?}"));
    Fx { world, case: case.clone(), tys, vars: vars.into_iter().collect(), solver, env }
}

impl<E: Emit> Fx<E> {
    /// Goal line `i` of the case, in the arena.
    pub(crate) fn goal(&mut self, i: usize) -> Pred {
        let g = &self.case.goals[i];
        let CheckA::Goal(p) = &g.check else { panic!("line {}: not a goal", g.line) };
        let sc = Scope { params: &self.case.params, bound: &[] };
        let mut cl: Vec<Clause> = Vec::new();
        // Arena fixes its own map type. Move the bindings across that boundary without cloning keys.
        let mut vars = core::mem::take(&mut self.vars).into_iter().collect();
        let mut a = Arena { tys: &mut self.tys, vars: &mut vars };
        self.world.names.pred(&mut a, sc, g.line, p, &mut cl).unwrap_or_else(|e| panic!("line {}: {e}", g.line));
        self.vars = vars.into_iter().collect();
        let [c] = cl.as_slice() else { panic!("line {}: a goal is one predicate", g.line) };
        assert_eq!(c.bound, 0, "line {}: the fixtures' goals are not higher-ranked", g.line);
        c.pred
    }

    pub(crate) fn solve(&mut self, i: usize) -> Answer {
        let pred = self.goal(i);
        let goal = Goal { env: self.env, pred, bound: 0 };
        let snap = self.tys.snapshot();
        let answer = self.solver
            .evaluate_from_quiet(&mut self.tys, &mut Stopping(&self.world), TypingMode::Analysis, goal)
            .unwrap_or_else(|s| panic!("goal {i}: the solver stopped: {s:?}"));
        self.tys.rollback_to(snap);
        answer
    }

    /// Only question tests need the solver's exported read log.
    pub(crate) fn solve_with_reads(&mut self, i: usize) -> (Answer, Guarded<'static, CapVec<Read>>) {
        let pred = self.goal(i);
        let alloc = alloc();
        let mut reads = blaze_own::Vec::new_in(alloc);
        let snap = self.tys.snapshot();
        let a = self
            .solver
            .evaluate(&mut self.tys, &self.world, TypingMode::Analysis, Goal { env: self.env, pred, bound: 0 }, &mut reads)
            .unwrap_or_else(|s| panic!("goal {i}: the solver stopped: {s:?}"));
        self.tys.rollback_to(snap);
        let log = with alloc = alloc { guard(CapVec::from_slice(reads.as_slice()), alloc) };
        (a, log)
    }

    /// Every goal of the case answers `yes` (the solver agrees with each step).
    pub(crate) fn all_yes(&mut self) {
        for i in 0..self.case.goals.len() {
            let a = self.solve(i);
            assert_eq!(a, Answer::Yes, "goal {i} (line {})", self.case.goals[i].line);
        }
    }

    pub(crate) fn check(&mut self, bytes: &[u8]) -> Result<crate::Cost, CheckError> {
        let view = View::read(bytes).unwrap_or_else(|e| panic!("{e}"));
        let mut checker = Checker::new_in(alloc());
        let env = self.solver.env_clauses(self.env);
        checker.check(view, &mut self.tys, &self.world, env).map(|c| c.cost())
    }

    /// The index of the environment clause of `trait_`'s trait (the first).
    fn env_index(&self, name: &str) -> u32 {
        let d = def_of("trait", name);
        let i = self
            .solver
            .env_clauses(self.env)
            .iter()
            .position(|c| matches!(c.pred, Pred::Trait { trait_, .. } if trait_ == d))
            .unwrap_or_else(|| panic!("no env clause of {name}"));
        u32::try_from(i).unwrap_or_else(|_| panic!("env index {i}"))
    }

    fn uint(&mut self, u: UintTy) -> Ty {
        self.tys.mk(TyKind::Uint(u)).unwrap_or_else(|e| panic!("{e:?}"))
    }
}

pub(crate) fn imp(label: &str) -> Def {
    def_of("impl", label)
}

/// A derivation's bytes from `rows` (goal index, by, nested rows) and back-edges closed after.
pub(crate) fn bytes<E: Emit>(fx: &mut Fx<E>, rows: &[(usize, Row)], closes: &[(u32, u32)]) -> Guarded<'static, CapVec<u8>> {
    let alloc = alloc();
    let mut b = Builder::new_in(alloc);
    for (g, row) in rows {
        let goal = fx.goal(*g);
        let id = match row {
            Row::By(by, nested) => with alloc = alloc {
                let mut children = guard(CapVec::with_capacity(nested.len()), alloc);
                children.get_mut().extend_from_iter(nested.iter().copied().map(StepId));
                let mut args = guard(CapVec::with_capacity(by.args.len()), alloc);
                args.get_mut().extend_from_iter(by.args.iter().map(|&u| fx.uint(u)));
                let by = match by.kind {
                    K::Impl(l) => By::Impl { impl_: imp(l), args: args.as_slice() },
                    K::Normalize(l) => By::Normalize { impl_: imp(l), args: args.as_slice() },
                    K::Env(c) => By::Env { clause: c },
                    K::Builtin(r) => By::Builtin(r),
                    K::Auto => By::Auto,
                    K::Object(i) => By::Object { bound: i },
                };
                b.push(&fx.tys, goal, by, children.as_slice())
            },
            Row::Back => b.back_edge(&fx.tys, goal),
        };
        id.unwrap_or_else(|e| panic!("{e}"));
    }
    for &(s, t) in closes {
        b.close_cycle(StepId(s), StepId(t)).unwrap_or_else(|e| panic!("{e}"));
    }
    let mut out = guard(CapVec::new(), alloc);
    with alloc = alloc {
        b.finish(out.get_mut()).unwrap_or_else(|e| panic!("{e}"));
    }
    out
}

#[derive(Clone, Copy)]
pub(crate) enum K {
    Impl(&'static str),
    Normalize(&'static str),
    Env(u32),
    Builtin(Builtin),
    Auto,
    Object(u32),
}

#[derive(Clone, Copy)]
pub(crate) struct ByA {
    kind: K,
    args: &'static [UintTy],
}

#[derive(Clone, Copy)]
pub(crate) enum Row {
    By(ByA, &'static [u32]),
    Back,
}

pub(crate) const fn by(kind: K, args: &'static [UintTy], nested: &'static [u32]) -> Row {
    Row::By(ByA { kind, args }, nested)
}

pub(crate) const SIZED: K = K::Builtin(Builtin::Sized);

pub(crate) const CHAIN: &str = "
case chain = cert three-deep impl chain
trait A
trait B
trait C
struct W<T>(T)
impl@ia<T: B> A for W<T>
impl@ib<T: C> B for T
impl@ic C for u32
goal W<u32>: A => yes
goal u32: Sized => yes
goal u32: C => yes
goal u32: B => yes
";

/// Rows 0 `u32: Sized`, 1 `u32: C`, 2 `u32: B`, 3 `W<u32>: A` (the root, last).
pub(crate) fn chain_rows(ia_args: &'static [UintTy], ia_nested: &'static [u32]) -> [(usize, Row); 4] {
    [
        (1, by(SIZED, &[], &[])),
        (2, by(K::Impl("ic"), &[], &[])),
        (3, by(K::Impl("ib"), &[UintTy::U32], &[0, 1])),
        (0, by(K::Impl("ia"), ia_args, ia_nested)),
    ]
}

#[test]
fn chain_checks_and_costs_a_line() {
    let mut fx = fixture(CHAIN, "");
    fx.all_yes();
    let mut solver = Solver::new_in(alloc());
    // The root alone in a fresh solver, to confirm the solver agrees.
    let mut reads = blaze_own::Vec::new_in(alloc());
    let env = solver.env(&mut fx.tys, &fx.world, fx.solver.env_clauses(fx.env), &mut reads).unwrap_or_else(|s| panic!("{s:?}"));
    let root = fx.goal(0);
    let a = solver
        .evaluate_from_quiet(&mut fx.tys, &mut Stopping(&fx.world), TypingMode::Analysis, Goal { env, pred: root, bound: 0 })
        .unwrap_or_else(|s| panic!("{s:?}"));
    assert_eq!(a, Answer::Yes);
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U32], &[0, 2]), &[]);
    let cost = fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(cost.rows, 4);
    assert_eq!(cost.headers, 3, "one header per impl step");
}

#[test]
fn chain_bytes_are_deterministic() {
    let mut fx1 = fixture(CHAIN, "");
    let mut fx2 = fixture(CHAIN, "");
    // A second arena whose handles differ: a term made first shifts every later one.
    fx2.uint(UintTy::U128);
    let rows = chain_rows(&[UintTy::U32], &[0, 2]);
    assert_eq!(bytes(&mut fx1, &rows, &[]).as_slice(), bytes(&mut fx2, &rows, &[]).as_slice());
}

#[test]
fn control_wrong_impl_argument() {
    let mut fx = fixture(CHAIN, "");
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U8], &[0, 2]), &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::HeaderMismatch { step: StepId(3), impl_: imp("ia") }));
}

#[test]
fn control_nested_for_wrong_clause() {
    let mut fx = fixture(CHAIN, "");
    // `T: Sized` comes first in `ia`'s clauses; row 2 proves `u32: B`.
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U32], &[2, 0]), &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedMismatch { step: StepId(3), clause: 0 }));
}

#[test]
fn control_missing_nested_step() {
    let mut fx = fixture(CHAIN, "");
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U32], &[0]), &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(3), want: 2, have: 1 }));
}

#[test]
fn truncated_and_flipped_bytes_never_panic() {
    let mut fx = fixture(CHAIN, "");
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U32], &[0, 2]), &[]);
    for n in 0..b.len() {
        assert!(View::read(&b.as_slice()[..n]).is_err(), "a prefix of {n} of {} bytes read as a derivation", b.len());
    }
    assert!(matches!(View::read(&[]), Err(FormatError::Short { have: 0 })));
    let view = View::read(b.as_slice()).expect("valid chain");
    for id in [StepId(view.rows()), StepId(u32::MAX)] {
        assert_eq!(view.goal(id).len(), 0);
        assert_eq!(view.nested_len(id), 0);
        assert_eq!(view.nested(id).next(), None);
        assert!(matches!(view.step(id), crate::Step::Coinductive { target: StepId(u32::MAX) }));
    }
    // Every byte flipped: a format error, a refusal or (a flip the check cannot see, as in a
    // reserved bit of a def key it then finds missing) a check result; never a panic.
    let mut m = b;
    let mut refusals = 0usize;
    for i in 0..m.len() {
        m.get_mut()[i] ^= 0xff;
        if let Ok(view) = View::read(m.as_slice()) {
            let mut tys = TestTys::new();
            let mut checker = Checker::new_in(alloc());
            match checker.check(view, &mut tys, &fx.world, fx.solver.env_clauses(fx.env)) {
                Ok(checked) => assert_eq!(checked.cost().rows, u64::from(view.rows())),
                Err(_) => refusals += 1,
            }
        }
        m.get_mut()[i] ^= 0xff;
    }
    assert!(refusals > 0, "no structurally valid mutation was refused");
}

const ENV: &str = "
case env = cert env clause
trait Foo
params T
env T: Foo
goal T: Foo => yes
";

#[test]
fn env_clause_checks() {
    let mut fx = fixture(ENV, "");
    fx.all_yes();
    let i = fx.env_index("Foo");
    let b = bytes(&mut fx, &[(0, by(K::Env(i), &[], &[]))], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn control_env_clause_not_the_goal() {
    let mut fx = fixture(ENV, "");
    let i = fx.env_index("Sized");
    let b = bytes(&mut fx, &[(0, by(K::Env(i), &[], &[]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::EnvMismatch { step: StepId(0), index: i }));
}

#[test]
fn env_checks_the_entire_function_signature() {
    use blaze_solve::term::{Abi, FnPtrHeader, Safety};
    use blaze_solve::tys::FnBinder;

    let mut fx = fixture(
        "
case pointer = cert function signature under a tuple
trait Callable
goal (?F,): Callable => yes
",
        "",
    );
    let a = fx.uint(UintTy::U8);
    let b = fx.uint(UintTy::U32);
    let io = fx.tys.mk_list(&[a, b]).expect("signature");
    let other_input = fx.tys.mk_list(&[b, b]).expect("input");
    let other_output = fx.tys.mk_list(&[a, a]).expect("output");
    let nullary = fx.tys.mk_list(&[b]).expect("nullary");
    let header = FnPtrHeader { abi: Abi::C, safety: Safety::Unsafe, c_variadic: false };
    let binder = FnBinder { bound_vars: 2, effects: Some(0) };
    let ptr = fx.tys.mk_fn_ptr(io, header, binder).expect("environment pointer");
    fx.vars.insert(String::from("F"), ptr);
    let env = [Clause { pred: fx.goal(0), bound: 0 }];
    for (args, h, slots, matches) in [
        (io, header, binder, true),
        (other_input, header, binder, false),
        (other_output, header, binder, false),
        (nullary, header, binder, false),
        (io, FnPtrHeader { abi: Abi::Rust, ..header }, binder, false),
        (io, FnPtrHeader { safety: Safety::Safe, ..header }, binder, false),
        (io, FnPtrHeader { c_variadic: true, ..header }, binder, false),
        (io, header, FnBinder { bound_vars: 1, ..binder }, false),
        (io, header, FnBinder { effects: None, ..binder }, false),
        (io, header, FnBinder { effects: Some(1), ..binder }, false),
    ] {
        let f = fx.tys.mk_fn_ptr(args, h, slots).expect("goal pointer");
        fx.vars.insert(String::from("F"), f);
        let bytes = bytes(&mut fx, &[(0, by(K::Env(0), &[], &[]))], &[]);
        let view = View::read(bytes.as_slice()).expect("pointer derivation");
        let mut checker = Checker::new_in(alloc());
        let result = checker.check(view, &mut fx.tys, &fx.world, &env).map(|_| ());
        let expected = if matches { Ok(()) } else { Err(CheckError::EnvMismatch { step: StepId(0), index: 0 }) };
        assert_eq!(result, expected, "{args:?} {h:?} {slots:?}");
    }
}

#[test]
fn function_pointer_needs_an_output_even_without_inputs() {
    use blaze_solve::error::{Malformed, SolveError};
    use blaze_solve::term::{FnPtrHeader, List};
    use crate::derivation::BuildError;

    let mut fx = fixture(
        "
case output = cert malformed function pointer
goal ?F: Sized => yes
",
        "",
    );
    let f = fx.tys.mk(TyKind::FnPtr(List::EMPTY, FnPtrHeader::RUST)).expect("malformed pointer");
    fx.vars.insert(String::from("F"), f);
    let goal = fx.goal(0);
    let mut builder = Builder::new_in(alloc());
    assert!(matches!(
        builder.push(&fx.tys, goal, By::Builtin(Builtin::Sized), &[]),
        Err(BuildError::Canon(SolveError::Malformed(Malformed::Canonical { .. })))
    ));
}

#[test]
fn function_pointer_checks_slot_scope_and_io_sorts() {
    use blaze_solve::error::SolveError;
    use blaze_solve::term::{FnPtrHeader, Mutbl};
    use blaze_solve::tys::FnBinder;

    let mut fx = fixture(
        "
case slots = cert bound regions must fit their signature
goal ?F: Sized => yes
",
        "",
    );
    let ty = fx.uint(UintTy::U8);
    let region = fx.tys.mk(TyKind::ReBound(0, 1)).expect("second slot");
    let reference = fx.tys.mk(TyKind::Ref(region, ty, Mutbl::Not)).expect("reference");
    let escaping = fx.tys.mk(TyKind::ReBound(1, 0)).expect("escaping region");
    let escaping_ref = fx.tys.mk(TyKind::Ref(escaping, ty, Mutbl::Not)).expect("escaping reference");
    let escaping_ty = fx.tys.mk_slot(true, 1, 0, false).expect("escaping type");
    let konst = fx.tys.mk_slot(true, 0, 0, true).expect("const slot");
    // Slot 1 belongs to the outer signature. The inner signature declares only slot 0.
    let outer = fx.tys.mk(TyKind::ReBound(1, 1)).expect("outer slot");
    let borrowed = fx.tys.mk(TyKind::Ref(outer, ty, Mutbl::Not)).expect("outer reference");
    let inner_io = fx.tys.mk_list(&[borrowed, ty]).expect("inner signature");
    let inner_binder = FnBinder { bound_vars: 1, effects: None };
    let nested = fx.tys.mk_fn_ptr(inner_io, FnPtrHeader::RUST, inner_binder).expect("nested pointer");
    // Under an existential row, depth 1 names that row even when the outer
    // function declares no slots. The object's own lifetime is outside the row.
    let lifetime = fx.tys.mk(TyKind::ReStatic).expect("object lifetime");
    let slots = fx.tys.mk_list(&[nested]).expect("principal arguments");
    let principal = fx.tys.mk(TyKind::ExTrait(Def(1), slots)).expect("principal");
    let binding = fx.tys.mk(TyKind::ExProj(Def(2), slots, nested)).expect("projection");
    let rows = fx.tys.mk_list(&[principal, binding]).expect("existential rows");
    let object = fx.tys.mk(TyKind::Dynamic(rows, lifetime)).expect("object");
    let ptr = fx.tys.mk(TyKind::RawPtr(object, Mutbl::Not)).expect("object pointer");
    for (input, output, bound_vars, valid) in [
        (reference, ty, 2, true),
        (reference, ty, 1, false),
        (escaping_ref, ty, 1, false),
        (escaping_ty, ty, 1, false),
        (nested, ty, 2, true),
        (nested, ty, 1, false),
        (ptr, ty, 0, true),
        (konst, ty, 1, false),
        (region, ty, 2, false),
        (ty, region, 2, false),
    ] {
        let io = fx.tys.mk_list(&[input, output]).expect("signature");
        let binder = FnBinder { bound_vars, effects: None };
        let f = fx.tys.mk_fn_ptr(io, FnPtrHeader::RUST, binder).expect("pointer");
        fx.vars.insert(String::from("F"), f);
        let b = bytes(&mut fx, &[(0, by(SIZED, &[], &[]))], &[]);
        if valid {
            fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        } else {
            assert!(matches!(fx.check(b.as_slice()), Err(CheckError::Solve { step: StepId(0), error: SolveError::Malformed(..) })));
        }
    }
}

#[test]
fn coinductive_send_for_recursive_type() {
    let mut fx = fixture(
        "
case node = cert coinductive auto cycle
struct Node(Box<Node>)
goal Node: Send => yes
goal Box<Node>: Send => yes
",
        "",
    );
    fx.all_yes();
    // 0 the back-edge to 2, 1 `Box<Node>: Send` by its field, 2 `Node: Send` by its field.
    let rows = [(0, Row::Back), (1, by(K::Auto, &[], &[0])), (0, by(K::Auto, &[], &[1]))];
    let b = bytes(&mut fx, &rows, &[(0, 2)]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn auto_reference_requires_the_right_pointee_trait() {
    let mut fx = fixture(
        "
case refs = cert shared Send needs Sync
struct Local
impl !Send for Local
env Cell<u8>: Send
goal Cell<u8>: Send => yes
goal &'static Cell<u8>: Send => no
goal &'static mut Cell<u8>: Send => yes
goal Local: Sync => yes
goal &'static Local: Send => yes
goal &'static mut Local: Send => no
goal &'static Local: Sync => yes
",
        "",
    );
    // Use a valid Send proof even in the forgery, so only the parent can fail.
    let cell = (0, by(K::Env(fx.env_index("Send")), &[], &[]));
    let local = (3, by(K::Auto, &[], &[]));
    for (goal, child, answer) in [
        (1, cell, Answer::No),
        (2, cell, Answer::Yes),
        (4, local, Answer::Yes),
        (5, local, Answer::No),
        (6, local, Answer::Yes),
    ] {
        assert_eq!(fx.solve(goal), answer);
        let b = bytes(&mut fx, &[child, (goal, by(K::Auto, &[], &[0]))], &[]);
        if answer == Answer::Yes {
            fx.check(b.as_slice()).unwrap_or_else(|e| panic!("goal {goal}: {e}"));
        } else {
            assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedMismatch { step: StepId(1), clause: 0 }));
        }
    }
}

#[test]
fn auto_raw_pointer_never_inherits_send_or_sync() {
    let mut fx = fixture(
        "
case raw = cert raw pointer exclusions
goal u8: Send => yes
goal *const u8: Send => no
goal u8: Sync => yes
goal *mut u8: Sync => no
",
        "",
    );
    for goal in [1, 3] {
        assert_eq!(fx.solve(goal), Answer::No);
        let b = bytes(&mut fx, &[(goal - 1, by(K::Auto, &[], &[])), (goal, by(K::Auto, &[], &[0]))], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(1) }));
    }
}

#[test]
fn auto_unpin_pointers_have_no_children_but_phantom_owns_its_argument() {
    let mut fx = fixture(
        "
case pin = cert pointer and PhantomData Unpin
struct Pinned
impl !Unpin for Pinned
goal u8: Unpin => yes
goal *const Pinned: Unpin => yes
goal *mut Pinned: Unpin => yes
goal &'static Pinned: Unpin => yes
goal &'static mut Pinned: Unpin => yes
goal Pinned: Unpin => no
goal PhantomData<Pinned>: Unpin => no
goal PhantomData<u8>: Unpin => yes
",
        "",
    );
    let leaf = by(K::Auto, &[], &[]);
    let parent = by(K::Auto, &[], &[0]);
    for goal in 1..=4 {
        let b = bytes(&mut fx, &[(goal, leaf)], &[]);
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("goal {goal}: {e}"));
        let b = bytes(&mut fx, &[(0, leaf), (goal, parent)], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(1), want: 0, have: 1 }));
    }
    let b = bytes(&mut fx, &[(5, leaf), (6, parent)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(0) }));
    let b = bytes(&mut fx, &[(6, leaf)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(0), want: 1, have: 0 }));
    let b = bytes(&mut fx, &[(0, leaf), (6, parent)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedMismatch { step: StepId(1), clause: 0 }));
    let b = bytes(&mut fx, &[(0, leaf), (7, parent)], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn auto_rejects_malformed_trait_and_phantom_arity() {
    let mut fx = fixture(
        "
case arity = cert never discard extra arguments
goal u8: Send<u16> => no
goal PhantomData: Send => no
goal PhantomData<u8, u16>: Send => no
goal u8: Send => yes
",
        "",
    );
    let leaf = by(K::Auto, &[], &[]);
    for goal in [0, 1] {
        let b = bytes(&mut fx, &[(goal, leaf)], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(0) }));
    }
    let b = bytes(&mut fx, &[(3, leaf), (2, by(K::Auto, &[], &[0]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(1) }));
}

#[test]
fn auto_checks_impl_competition_without_recorded_questions() {
    let mut fx = fixture(
        "
case competition = cert ambient impls preempt structural proofs
auto trait Blanket
struct Local
scoped_impl impl@scoped Send for Local
impl<T: Clone> Blanket for T
opaque Named: Send = u8
goal u8: Send => yes
goal Rc<u8>: Send => no
goal Cell<u8>: Send => yes
goal Local: Blanket => no
goal Local: Send => yes
goal opaque#Named: Send => yes
",
        "",
    );
    let leaf = by(K::Auto, &[], &[]);
    // Even true goals need their explicit impl (Cell) or declared bound (Named).
    for goal in [1, 2, 5] {
        let b = bytes(&mut fx, &[(0, leaf), (goal, by(K::Auto, &[], &[0]))], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(1) }));
    }
    assert_eq!(fx.solve(3), Answer::No);
    let b = bytes(&mut fx, &[(3, leaf)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NotAuto { step: StepId(0) }));
    assert_eq!(fx.solve(4), Answer::Yes);
    let b = bytes(&mut fx, &[(4, leaf)], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let b = bytes(&mut fx, &[(4, by(K::Impl("scoped"), &[], &[]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::HeaderMismatch { step: StepId(0), impl_: imp("scoped") }));
}

// Override facts the fixture language cannot express.
mod restricted {
    use super::{Def, Ty, World, def_of, imp};
    use blaze_solve::facts::{
        AdtDef, AdtFlags, AssocDef, ConstHolds, Facts, Fetch, FnSigDef, ImplHeader, ImplSet, OpaqueDef, Seal, TraitDef,
    };
    use blaze_solve::term::{Lang, Shape};

    pub(super) struct Restricted<'w>(pub(super) &'w World);
    impl Facts for Restricted<'_> {
        fn adt(&self, s: Seal, d: Def) -> Fetch<AdtDef<'_>> {
            let mut adt = self.0.adt(s, d)?;
            if d == def_of("adt", "Fixed") {
                adt.flags.0 |= AdtFlags::IMMOVABLE;
                adt.digest ^= u64::from(AdtFlags::IMMOVABLE);
            }
            Ok(adt)
        }
        fn lang(&self, s: Seal, l: Lang) -> Fetch<Option<Def>> {
            if l == Lang::Sync { Ok(None) } else { self.0.lang(s, l) }
        }
        fn trait_def(&self, s: Seal, t: Def) -> Fetch<TraitDef<'_>> { self.0.trait_def(s, t) }
        fn impls(&self, s: Seal, t: Def, shape: Shape) -> Fetch<ImplSet<'_>> { self.0.impls(s, t, shape) }
        fn impl_header(&self, s: Seal, i: Def) -> Fetch<ImplHeader<'_>> {
            let mut h = self.0.impl_header(s, i)?;
            if i == imp("ranked") {
                h.where_clause_bounds = &[1];
                h.digest ^= 1;
            }
            Ok(h)
        }
        fn fn_sig(&self, s: Seal, d: Def) -> Fetch<FnSigDef<'_>> { self.0.fn_sig(s, d) }
        fn assoc(&self, s: Seal, d: Def) -> Fetch<AssocDef> { self.0.assoc(s, d) }
        fn opaque(&self, s: Seal, d: Def) -> Fetch<OpaqueDef<'_>> { self.0.opaque(s, d) }
        fn is_local(&self, s: Seal, d: Def) -> Fetch<bool> { self.0.is_local(s, d) }
        fn const_holds(&self, s: Seal, d: Def, args: &[Ty]) -> Fetch<ConstHolds> { self.0.const_holds(s, d, args) }
        fn specializes(&self, s: Seal, a: Def, b: Def) -> Fetch<bool> { self.0.specializes(s, a, b) }
    }
}

use restricted::Restricted;

#[test]
fn auto_respects_immovable_and_missing_sync_facts() {
    let mut fx = fixture(
        "
case restricted = cert additional facts
struct Fixed
goal Fixed: Unpin => yes
goal Fixed: Send => yes
goal &'static Fixed: Send => yes
",
        "",
    );
    let mut checker = Checker::new_in(alloc());
    let leaf = by(K::Auto, &[], &[]);
    let b = bytes(&mut fx, &[(0, leaf)], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let result = checker.check(view, &mut fx.tys, &Restricted(&fx.world), &[]);
    assert!(matches!(result, Err(CheckError::NotAuto { step: StepId(0) })));
    // Fixed stays Send. Its shared reference cannot reuse that proof when Sync is unknown.
    let b = bytes(&mut fx, &[(1, leaf), (2, by(K::Auto, &[], &[0]))], &[]);
    let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let result = checker.check(view, &mut fx.tys, &Restricted(&fx.world), &[]);
    assert!(matches!(result, Err(CheckError::NotAuto { step: StepId(1) })));
}

#[test]
fn control_inductive_cycle() {
    let mut fx = fixture(
        "
case ind = cert inductive cycle
trait Ind
impl@loop Ind for u32 where u32: Ind
goal u32: Ind => no
",
        "",
    );
    let rows = [(0, Row::Back), (0, by(K::Impl("loop"), &[], &[0]))];
    let b = bytes(&mut fx, &rows, &[(0, 1)]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::InductiveCycle { step: StepId(0) }));
}

#[test]
fn projection_by_impl_value() {
    let mut fx = fixture(
        "
case proj = cert projection
trait Get { type Out; }
struct W<T>(T)
impl@ig<T> Get for W<T> { type Out = T; }
goal <W<u32> as Get>::Out == u32 => yes
goal u32: Sized => yes
",
        "",
    );
    fx.all_yes();
    let rows = [(1, by(SIZED, &[], &[])), (0, by(K::Normalize("ig"), &[UintTy::U32], &[0]))];
    let b = bytes(&mut fx, &rows, &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn projection_rejects_scoped_impl() {
    let mut fx = fixture(
        "
case scoped = cert scoped projection
trait Get { type Out; }
scoped_impl impl@ig Get for u32 { type Out = u32; }
goal <u32 as Get>::Out == u32 => no
",
        "",
    );
    let b = bytes(&mut fx, &[(0, by(K::Normalize("ig"), &[], &[]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::HeaderMismatch { step: StepId(0), impl_: imp("ig") }));
}

#[test]
fn impl_and_projection_reject_higher_ranked_where_clauses() {
    let mut fx = fixture(
        "
case binders = cert impl where clauses
trait Get { type Out; }
impl@ranked<T> Get for T { type Out = T; }
goal <u32 as Get>::Out == u32 => yes
goal u32: Get => yes
goal u32: Sized => yes
",
        "",
    );
    let mut checker = Checker::new_in(alloc());
    for (goal, rule) in [(0, K::Normalize("ranked")), (1, K::Impl("ranked"))] {
        let rows = [(2, by(SIZED, &[], &[])), (goal, by(rule, &[UintTy::U32], &[0]))];
        let b = bytes(&mut fx, &rows, &[]);
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        let result = checker.check(view, &mut fx.tys, &Restricted(&fx.world), &[]);
        assert!(matches!(result, Err(CheckError::HigherRanked { step: StepId(1) })));
    }
}

#[test]
fn closure_clone_rejects_opaque_capture_witness() {
    let mut fx = fixture(
        "
case sentinel = cert opaque closure captures
foreign Witness
impl@wc Clone for Witness
goal ?C: Clone => no
goal Witness: Clone => yes
goal closure#0<fn, fn((u8,)) -> u8, ()>: Clone => yes
",
        "",
    );
    // The fixture syntax wraps captures in a tuple. Install the raw sentinel instead.
    let Pred::Trait { args, .. } = fx.goal(2) else { panic!("expected trait") };
    let TyKind::Closure(_, parts) = fx.tys.kind(fx.tys.list_get(args, 0)) else { panic!("expected closure") };
    let def = def_of("foreign", "Witness");
    let env = fx.tys.mk(TyKind::Foreign(def)).unwrap_or_else(|e| panic!("{e:?}"));
    let parts = [fx.tys.list_get(parts, 0), fx.tys.list_get(parts, 1), env];
    let args = fx.tys.mk_list(&parts).unwrap_or_else(|e| panic!("{e:?}"));
    let closure = fx.tys.mk(TyKind::Closure(def, args)).unwrap_or_else(|e| panic!("{e:?}"));
    fx.vars.insert(String::from("C"), closure);
    let rule = Builtin::CopyClone;
    let rows = [(1, by(K::Impl("wc"), &[], &[])), (0, by(K::Builtin(rule), &[], &[0]))];
    let b = bytes(&mut fx, &rows, &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::Builtin { step: StepId(1), rule }));
}

#[test]
fn builtin_structural_rules() {
    // Clone of a tuple: one nested step per element, the shared `K: Clone` row once.
    let mut fx = fixture(
        "
case clone = cert builtin copy clone
struct K
impl@kc Clone for K
goal (K, K): Clone => yes
goal K: Clone => yes
",
        "",
    );
    fx.all_yes();
    let rows = [(1, by(K::Impl("kc"), &[], &[])), (0, by(K::Builtin(Builtin::CopyClone), &[], &[0, 0]))];
    let b = bytes(&mut fx, &rows, &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));

    // Sized through a tuple's last element and a struct's last field.
    let mut fx = fixture(
        "
case sized = cert builtin sized
struct W<T>(T)
goal (u32, W<u32>): Sized => yes
goal W<u32>: Sized => yes
goal u32: Sized => yes
",
        "",
    );
    fx.all_yes();
    let rows = [(2, by(SIZED, &[], &[])), (1, by(SIZED, &[], &[0])), (0, by(SIZED, &[], &[1]))];
    let b = bytes(&mut fx, &rows, &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn object_bounds() {
    let mut fx = fixture(
        "
case object = cert object bound
goal dyn Debug + Send: Send => yes
goal dyn Debug: Debug => yes
",
        "",
    );
    fx.all_yes();
    // The `+ Send` element's index in the `dyn`'s list.
    let g = fx.goal(0);
    let Pred::Trait { args, .. } = g else { panic!("not a trait goal") };
    let TyKind::Dynamic(preds, _) = fx.tys.kind(fx.tys.list_get(args, 0)) else { panic!("not a dyn") };
    let send = (0..preds.len)
        .find(|&i| matches!(fx.tys.kind(fx.tys.list_get(preds, i)), TyKind::ExAuto(d) if d == def_of("trait", "Send")))
        .unwrap_or_else(|| panic!("no + Send"));
    let b = bytes(&mut fx, &[(0, by(K::Object(send), &[], &[]))], &[]);
    // Query, both existential headers, and principal expansion even for Send.
    assert_eq!(fx.check(b.as_slice()).expect("auto bound").headers, 4);
    let b = bytes(&mut fx, &[(1, by(K::Object(0), &[], &[]))], &[]);
    assert_eq!(fx.check(b.as_slice()).expect("principal").headers, 3);
    // The principal is not the auto trait's bound.
    if send != 0 {
        let b = bytes(&mut fx, &[(0, by(K::Object(0), &[], &[]))], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(0), index: 0 }));
    }
}

#[test]
fn object_inherits_only_the_complete_lifetime_prefix() {
    use blaze_solve::term::{AliasKind, Rigid};

    let mut fx = fixture(
        "
case lifetimes = cert object and associated value share the same lifetime witness
goal u8: Sized => yes
goal ?X: Iterator => yes
goal ?X: Iterator<?A, ?B> => yes
goal ?X: Iterator<?B> => no
goal ?X: Iterator<?B, ?A> => no
goal <?X as Iterator>::Item == u8 => yes
goal ?P == u8 => yes
goal <?X as Iterator>::Item == u32 => no
",
        "",
    );
    // Equal ordinals in distinct scopes must remain distinct during replay.
    let first = fx.tys.mk_region_param(Some(Def(1)), 0).expect("first");
    let second = fx.tys.mk_region_param(Some(Def(2)), 0).expect("second");
    let outer = fx.tys.mk(TyKind::ReStatic).expect("outer");
    fx.vars.insert(String::from("A"), first);
    fx.vars.insert(String::from("B"), second);
    let term = fx.uint(UintTy::U8);
    let slots = fx.tys.mk_list(&[first, second]).expect("slots");
    let reversed = fx.tys.mk_list(&[second, first]).expect("reversed");
    let extra = fx.tys.mk_list(&[first, second, outer]).expect("extra");
    let partial = fx.tys.mk_list(&[first]).expect("partial");
    let principal = fx.tys.mk(TyKind::ExTrait(def_of("trait", "Iterator"), slots)).expect("principal");
    let sized = (0, by(SIZED, &[], &[]));
    let parent = by(K::Object(0), &[], &[0]);
    let project = by(K::Object(1), &[], &[1]);
    let item = def_of("assoc", "Iterator::Item");
    for bindings in [reversed, extra, partial, slots] {
        let projection = fx.tys.mk(TyKind::ExProj(item, bindings, term)).expect("binding");
        let bounds = fx.tys.mk_list(&[principal, projection]).expect("bounds");
        let obj = fx.tys.mk(TyKind::Dynamic(bounds, outer)).expect("object");
        fx.vars.insert(String::from("X"), obj);
        for goal in 1..=4 {
            let valid = goal <= 2 && slots == bindings;
            assert_eq!(fx.solve(goal), if valid { Answer::Yes } else { Answer::No });
            let b = bytes(&mut fx, &[sized, (goal, parent)], &[]);
            let expected = if goal > 2 {
                Err(CheckError::ObjectBound { step: StepId(1), index: 0 })
            } else if slots != bindings {
                Err(CheckError::ObjectProjections { step: StepId(1) })
            } else {
                Ok(())
            };
            assert_eq!(fx.check(b.as_slice()).map(|_| ()), expected, "goal {goal}, bindings {bindings:?}");
        }
    }
    // The fixture parser trims projection arguments to the declared type arity.
    // Install the explicit lifetime arguments on the last (matching) object.
    let args = fx.tys.mk_list(&[fx.vars["X"], first, second]).expect("explicit arguments");
    let alias = fx.tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args)).expect("explicit projection");
    fx.vars.insert(String::from("P"), alias);
    for (goal, witness) in [(5, 1), (6, 2)] {
        assert_eq!(fx.solve(goal), Answer::Yes);
        let b = bytes(&mut fx, &[sized, (witness, parent), (goal, project)], &[]);
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("goal {goal}: {e}"));
    }
    assert_eq!(fx.solve(7), Answer::No);
    let b = bytes(&mut fx, &[sized, (1, parent), (7, project)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectProjections { step: StepId(2) }));
    let b = bytes(&mut fx, &[(5, by(K::Object(1), &[], &[]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(0), want: 1, have: 0 }));
}

#[test]
fn object_rejects_malformed_principals_and_competing_bindings() {
    use blaze_solve::term::Certainty;

    let mut fx = fixture(
        "
case arity = cert self-consistent but ill-formed object bounds
trait Takes<T>
goal dyn Takes: Takes => yes
goal dyn Takes<u8, u32>: Takes<u8, u32> => yes
goal dyn Takes<u8>: Takes => no
goal dyn Takes<u8>: Takes<u8, u32> => no
goal dyn Takes<u8>: Takes<u8> => yes
goal dyn Iterator<Item = u8, Item = u32>: Iterator => maybe
goal <dyn Iterator<Item = u8, Item = u32> as Iterator>::Item == u8 => maybe
",
        "",
    );
    let principal = by(K::Object(0), &[], &[]);
    // Object assembly compares the two argument lists. Replay also checks the
    // declared arity, so even two identically malformed lists fail here.
    for goal in 0..4 {
        assert_eq!(fx.solve(goal), if goal < 2 { Answer::Yes } else { Answer::No });
        let b = bytes(&mut fx, &[(goal, principal)], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(0), index: 0 }), "goal {goal}");
    }
    assert_eq!(fx.solve(4), Answer::Yes);
    let b = bytes(&mut fx, &[(4, principal)], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    for (goal, rule) in [(5, principal), (6, by(K::Object(1), &[], &[]))] {
        assert_eq!(fx.solve(goal), Answer::Maybe(Certainty::Ambiguous));
        let b = bytes(&mut fx, &[(goal, rule)], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectProjections { step: StepId(0) }));
    }
}

#[test]
fn object_projection_merges_only_equivalent_results() {
    use blaze_solve::term::Certainty;

    // No implicit Sized obligation, so the parent needs no projection
    // substitution. This isolates the merge of NormalizesTo candidates.
    let mut fx = fixture(
        "
case merge = cert object projection candidates
trait Loose { type Item: ?Sized; }
goal dyn Loose<Item = u8, Item = u8>: Loose => yes
goal <dyn Loose<Item = u8, Item = u8> as Loose>::Item == u8 => yes
goal dyn Loose<Item = u8, Item = u32>: Loose => yes
goal <dyn Loose<Item = u8, Item = u32> as Loose>::Item == u8 => maybe
goal dyn Loose<Item = &u8, Item = &'static u8>: Loose => yes
goal <dyn Loose<Item = &u8, Item = &'static u8> as Loose>::Item == &u8 => maybe
goal dyn Loose<Item = &'static u8, Item = &'static u8>: Loose => yes
goal <dyn Loose<Item = &'static u8, Item = &'static u8> as Loose>::Item == &u8 => yes
",
        "",
    );
    let parent = by(K::Object(0), &[], &[]);
    let project = by(K::Object(1), &[], &[0]);
    for goal in [0, 2, 4, 6] {
        assert_eq!(fx.solve(goal), Answer::Yes, "parent {goal}");
        let equivalent = goal == 0 || goal == 6;
        let answer = if equivalent { Answer::Yes } else { Answer::Maybe(Certainty::Ambiguous) };
        assert_eq!(fx.solve(goal + 1), answer, "projection {}", goal + 1);
        let b = bytes(&mut fx, &[(goal, parent), (goal + 1, project)], &[]);
        let expected = if equivalent { Ok(()) } else { Err(CheckError::ObjectProjections { step: StepId(1) }) };
        assert_eq!(fx.check(b.as_slice()).map(|_| ()), expected, "projection {}", goal + 1);
    }
}

#[test]
fn object_nested_witness_agreement_is_independent_of_supertrait_order() {
    // An erased query matches each path. An erased obligation cannot establish
    // that the static and named obligations agree, even when visited first.
    for paths in [
        "trait Paths<A, B, C>: Needs<A> + Needs<B> + Needs<C>",
        "trait Paths<A, B, C>: Needs<B> + Needs<A> + Needs<C>",
        "trait Paths<A, B, C>: Needs<C> + Needs<B> + Needs<A>",
    ] {
        let mut fx = fixture(
            "
case triples = cert supertrait witnesses in different orders
trait Plain<T>
trait Needs<T>: Plain<T>
goal dyn Paths<&u8, &'static u8, &'a u8>: Plain<&u8> => yes
goal dyn Paths<&u8, &'static u8, &'a u8>: Needs<&u8> => yes
goal dyn Paths<&'static u8, &'static u8, &'static u8>: Plain<&u8> => yes
goal dyn Paths<&'static u8, &'static u8, &'static u8>: Needs<&u8> => yes
",
            paths,
        );
        fx.all_yes();
        let plain = by(K::Object(0), &[], &[]);
        let needs = by(K::Object(0), &[], &[0]);
        let b = bytes(&mut fx, &[(0, plain), (1, needs)], &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(1), index: 0 }), "{paths}");
        let b = bytes(&mut fx, &[(2, plain), (3, needs)], &[]);
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{paths}: {e}"));
    }
}

#[test]
fn object_supertrait_paths_must_agree_on_nested_goals() {
    let mut fx = fixture(
        "
case paths = cert erased query matches two different assumptions
trait Plain<T>
trait Needs<T>: Plain<T>
trait Paths<A, B>: Needs<A> + Needs<B>
goal dyn Paths<&'static u8, &'a u8>: Plain<&u8> => yes
goal dyn Paths<&'static u8, &'a u8>: Needs<&u8> => yes
",
        "",
    );
    // Both Plain paths have empty responses. For Needs the solver can prove
    // either path, but the certificate would have to pick a lifetime for Plain.
    fx.all_yes();
    let b = bytes(&mut fx, &[(0, by(K::Object(0), &[], &[]))], &[]);
    fx.check(b.as_slice()).expect("equivalent paths");
    let b = bytes(&mut fx, &[(0, by(K::Object(0), &[], &[])), (1, by(K::Object(0), &[], &[0]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(1), index: 0 }));
}

#[test]
fn object_projection_requires_a_type_even_when_both_terms_match() {
    use blaze_solve::term::ValTy;

    let mut fx = fixture(
        "
case sort = cert object associated type
trait Loose { type Item: ?Sized; }
goal dyn Loose<Item = ?X>: Loose => yes
goal <dyn Loose<Item = ?X> as Loose>::Item == ?X => no
",
        "",
    );
    for kind in [TyKind::ReStatic, TyKind::ConstValue(ValTy::Bool, 1)] {
        let value = fx.tys.mk(kind).expect("non-type");
        fx.vars.insert(String::from("X"), value);
        assert_eq!(fx.solve(0), Answer::Yes);
        assert_eq!(fx.solve(1), Answer::No);
        let rows = [(0, by(K::Object(0), &[], &[])), (1, by(K::Object(1), &[], &[0]))];
        let b = bytes(&mut fx, &rows, &[]);
        assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectProjections { step: StepId(1) }));
    }
}

#[test]
fn object_unary_lang_item_rejects_an_extra_lifetime() {
    use blaze_solve::error::{SolveError, Stop};

    let mut fx = fixture(
        "
case unary = cert unary Debug query
goal dyn Debug<?R>: Debug => yes
",
        "",
    );
    let region = fx.tys.mk(TyKind::ReStatic).expect("lifetime");
    fx.vars.insert(String::from("R"), region);
    // The principal can supply an implicit lifetime. Adding it to the query
    // gives Debug two arguments and stops assembly before object matching.
    assert_eq!(fx.solve(0), Answer::Yes);
    let mut pred = fx.goal(0);
    let Pred::Trait { args, .. } = &mut pred else { panic!("expected Debug") };
    let object = fx.tys.list_get(*args, 0);
    *args = fx.tys.mk_list(&[object, region]).expect("extra lifetime");
    let goal = Goal { env: fx.env, pred, bound: 0 };
    assert!(matches!(
        fx.solver.evaluate_from_quiet(&mut fx.tys, &mut Stopping(&fx.world), TypingMode::Analysis, goal),
        Err(Stop::Error(SolveError::Malformed(..)))
    ));
    let mut builder = Builder::new_in(alloc());
    builder.push(&fx.tys, pred, By::Object { bound: 0 }, &[]).expect("object step");
    let mut b = guard(CapVec::new(), alloc());
    with alloc = alloc() { builder.finish(b.get_mut()).expect("object derivation") };
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(0), index: 0 }));
}

#[test]
fn object_replays_instantiated_supertraits_and_item_bounds_in_order() {
    let mut fx = fixture(
        "
case supers = cert principal implies a generic supertrait
trait Base<T>
trait Derived: Base<u8> { type Out: Send; }
goal dyn Derived<Out = u32>: Derived => yes
goal dyn Derived<Out = u32>: Base<u8> => yes
goal dyn Derived<Out = u32>: Base<u16> => no
goal u32: Sized => yes
goal u32: Send => yes
goal u8: Send => yes
",
        "",
    );
    let base = by(K::Object(0), &[], &[]);
    let sized = (3, by(SIZED, &[], &[]));
    let send = by(K::Auto, &[], &[]);
    let root = (0, by(K::Object(0), &[], &[0, 1, 2]));
    for goal in [0, 1, 3, 4, 5] {
        assert_eq!(fx.solve(goal), Answer::Yes, "goal {goal}");
    }
    let b = bytes(&mut fx, &[(1, base), sized, (4, send), root], &[]);
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(fx.solve(2), Answer::No);
    let b = bytes(&mut fx, &[(2, base)], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::ObjectBound { step: StepId(0), index: 0 }));
    let b = bytes(&mut fx, &[(1, base), sized, (5, send), root], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedMismatch { step: StepId(3), clause: 2 }));
    let b = bytes(&mut fx, &[sized, (4, send), (0, by(K::Object(0), &[], &[0, 1]))], &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(2), want: 3, have: 2 }));
}

const Q: &str = "
case q = cert questions
trait Q
trait R
struct W<T>(T)
impl@q1 Q for W<u32>
goal W<u32>: Q => yes
";

/// The root's certificate in world `Q`: its bytes and its questions.
fn q_certificate() -> (Guarded<'static, CapVec<u8>>, Questions<'static>) {
    let mut fx = fixture(Q, "");
    let (a, solve_reads) = fx.solve_with_reads(0);
    assert_eq!(a, Answer::Yes);
    let b = bytes(&mut fx, &[(0, by(K::Impl("q1"), &[], &[]))], &[]);
    let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let mut checker = Checker::new_in(alloc());
    let checked = checker.check(view, &mut fx.tys, &fx.world, fx.solver.env_clauses(fx.env)).unwrap_or_else(|e| panic!("{e}"));
    let qs = with alloc = alloc() {
        Questions::from_solve(solve_reads.as_slice(), &checked).unwrap_or_else(|e| panic!("{e}"))
    };
    assert!(!qs.reads().is_empty(), "a solve rests on at least its impl bucket");
    assert!(qs.stands(&fx.world).unwrap_or_else(|e| panic!("{e}")), "the questions stand in the world they were read in");
    (b, qs)
}

#[test]
fn recorded_questions_collapse_duplicates_and_reject_conflicts() {
    let question = blaze_solve::facts::Question::IsLocal(Def(0));
    let read = Read { question, digest: 1 };
    with alloc = alloc() {
        let qs = Questions::from_reads([read, read]).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(qs.reads(), &[read]);
        let conflict = Read { question, digest: 2 };
        assert!(matches!(
            Questions::from_reads([conflict, read]),
            Err(crate::StandError::Conflict { question: q, a: 1, b: 2 }) if q == question
        ));
    }
}

#[test]
fn an_impl_that_could_match_moves_a_question() {
    let (_, qs) = q_certificate();
    let fx = fixture(Q, "impl@q2<T: R> Q for W<T>");
    assert!(!qs.stands(&fx.world).unwrap_or_else(|e| panic!("{e}")));
}

#[test]
fn an_unrelated_impl_moves_none_and_still_checks() {
    let (b, qs) = q_certificate();
    let mut fx = fixture(Q, "impl@r1 R for u8");
    assert!(qs.stands(&fx.world).unwrap_or_else(|e| panic!("{e}")));
    // In a fresh arena, by the rule a consumer applies.
    let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let mut checker = Checker::new_in(alloc());
    let mut tys = TestTys::new();
    let t = today(&mut checker, &qs, view, &mut tys, &fx.world, fx.solver.env_clauses(fx.env)).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(matches!(t, Today::Valid(_)), "{t:?}");
    // And the solver, run today, agrees.
    let a = fx.solve(0);
    assert_eq!(a, Answer::Yes);
}
