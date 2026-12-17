//! The emitter's tests (emit.rs): a recording solver's derivation of each fixture's root is
//! accepted by the checker, equals the hand-built derivation where tests.rs has one (so the
//! planted controls there are mutations of the emitted bytes), is refused when the facts it
//! rests on move, stays accepted when an unrelated impl is added, is the same bytes whatever
//! order the impls are declared in and in another arena, and the recording solver answers as
//! the plain one. A rule the certificate cannot express is a typed `NotCertifiable`.
//!
//! What a moved fact does is V1's property (runtime.md row V1, certificates.md "The
//! invariant"): a where-clause edit is one linear check that refuses the old derivation; a new
//! impl that could match is the questions' half (tests.rs), not the derivation's.

use blaze_own::cap::Vec as CapVec;
use blaze_solve::assembly::Rule;
use blaze_solve::builtin;
use blaze_solve::eval::Answer;
use blaze_solve::facts::{Question, Stopping};
use blaze_solve::term::{Lang, Mutbl, Polarity, Pred, Shape, TyKind, TypingMode, UintTy};
use blaze_solve::testing::world::def_of;
use blaze_solve::tys::Tys;
use blaze_solve::witness::Derivations;

use crate::check::{CheckError, Checker};
use crate::derivation::{Builtin, StepId, View};
use crate::emit::{Emitter, NotCertifiable};
use crate::guarded::{Guarded, guard};
use crate::questions::Questions;
use crate::tests::{CHAIN, Fx, K, Row, SIZED, alloc, by, bytes, chain_rows, fixture, fixture_with, imp};

fn recording() -> Derivations<'static> {
    Derivations::new_in(alloc())
}

/// Record a goal with terms the fixture grammar cannot spell.
fn record(fx: &mut Fx<Derivations<'static>>, pred: Pred) -> Answer {
    let goal = blaze_solve::assembly::Goal { env: fx.env, pred, bound: 0 };
    let snap = fx.tys.snapshot();
    let answer = fx.solver.evaluate_from_quiet(&mut fx.tys, &mut Stopping(&fx.world), TypingMode::Analysis, goal).expect("solve");
    fx.tys.rollback_to(snap);
    answer
}

/// Goal `i` of `fx` solved (`yes`), then its certificate.
fn certify(fx: &mut Fx<Derivations<'static>>, em: &mut Emitter<'static>, i: usize) -> Result<Guarded<'static, CapVec<u8>>, NotCertifiable> {
    let a = fx.solve(i);
    assert_eq!(a, Answer::Yes, "goal {i} (line {})", fx.case.goals[i].line);
    let pred = fx.goal(i);
    emit_pred(fx, em, pred)
}

fn emit_pred(
    fx: &mut Fx<Derivations<'static>>,
    em: &mut Emitter<'static>,
    pred: Pred,
) -> Result<Guarded<'static, CapVec<u8>>, NotCertifiable> {
    let mut out = guard(CapVec::new(), alloc());
    let (buf, output_alloc) = out.parts_mut();
    with alloc = output_alloc {
        em.emit(&mut fx.solver, &mut fx.tys, &fx.world, TypingMode::Analysis, fx.env, pred, buf)?;
    }
    Ok(out)
}

/// The root's certificate in a fresh recording fixture of `text` (and `extra`).
fn root_certificate(text: &str, extra: &str) -> (Fx<Derivations<'static>>, Guarded<'static, CapVec<u8>>) {
    let mut fx = fixture_with(text, extra, recording());
    let mut em = Emitter::new_in(alloc());
    let b = certify(&mut fx, &mut em, 0).unwrap_or_else(|e| panic!("not certifiable: {e:?}"));
    (fx, b)
}

const CHAIN_MOVED: &str = "
case chain = cert three-deep impl chain, ia's where-clause changed
trait A
trait B
trait C
struct W<T>(T)
impl@ia<T: C> A for W<T>
impl@ib<T: C> B for T
impl@ic C for u32
goal W<u32>: A => yes
";

const CHAIN_REORDERED: &str = "
case chain = cert three-deep impl chain, the impls in another order
trait A
trait B
trait C
struct W<T>(T)
impl@ic C for u32
impl@ib<T: C> B for T
impl@ia<T: B> A for W<T>
goal W<u32>: A => yes
";

const PARAM_ENV: &str = "
case penv = cert a param-env bound under an impl
trait Foo
struct W<T>(T)
impl@wf<T: Foo> Foo for W<T>
params T
env T: Foo
goal W<T>: Foo => yes
";

const NESTED_IMPLS: &str = "
case vec = cert Vec<T>: Clone nesting through two impls
goal Vec<Option<String>>: Clone => yes
";

const TUPLE: &str = "
case clone = cert builtin copy clone of a tuple
struct K
impl@kc Clone for K
goal (K, K): Clone => yes
goal K: Clone => yes
";

const SIZED_TUPLE: &str = "
case sized = cert builtin sized through a tuple and a struct
struct W<T>(T)
goal (u32, W<u32>): Sized => yes
";

const AUTO: &str = "
case auto = cert auto trait through a struct's fields
struct P(u32, String)
goal P: Send => yes
";

const BORROWS: &str = "
case borrows = cert shared Send requires Sync, mutable Send requires Send
struct Local
impl !Send for Local
goal &'static Local: Send => yes
goal Local: Sync => yes
goal &'static Local: Sync => yes
goal &'static mut Cell<u8>: Send => yes
";

const HANDLES: &str = "
case handles = cert Unpin without a pointee obligation
struct Pinned
impl !Unpin for Pinned
goal *const Pinned: Unpin => yes
goal *mut Pinned: Unpin => yes
goal &'static Pinned: Unpin => yes
goal &'static mut Pinned: Unpin => yes
goal _: Unpin => yes
";

const PHANTOM: &str = "
case phantom = cert PhantomData owns its argument
goal PhantomData<u8>: Unpin => yes
goal u8: Unpin => yes
goal PhantomData<u8>: Send => yes
goal u8: Send => yes
";

const OPAQUE: &str = "
case hidden = cert auto trait through an opaque hidden type
opaque Hidden: Clone = u8
goal opaque#Hidden: Send => yes
goal u8: Send => yes
";

const NODE: &str = "
case node = cert coinductive auto cycle
struct Node(Box<Node>)
goal Node: Send => yes
goal Box<Node>: Send => yes
";

const PROJECTION: &str = "
case proj = cert projection
trait Get { type Out; }
struct W<T>(T)
impl@ig<T> Get for W<T> { type Out = T; }
goal <W<u32> as Get>::Out == u32 => yes
goal u32: Sized => yes
";

const OBJECT: &str = "
case object = cert object bound
trait Super
trait Sub: Super
goal dyn Debug + Send: Send => yes
goal dyn Debug: Debug => yes
goal dyn Sub: Super => yes
";

const CLOSURE: &str = "
case closure = cert closure Fn goal
goal closure#0<fn, fn((u8,)) -> u8, ()>: Fn<(u8,)> => yes
";

/// Every fixture whose root is certifiable.
const CERTIFIABLE: &[&str] = &[
    CHAIN, CHAIN_REORDERED, PARAM_ENV, NESTED_IMPLS, TUPLE, SIZED_TUPLE, AUTO, NODE, PROJECTION, OBJECT,
    BORROWS, HANDLES, PHANTOM, OPAQUE,
];

#[test]
fn auto_constituents_match_the_recorded_choices() {
    for (text, root, child) in [(BORROWS, 0, 1), (BORROWS, 2, 1), (PHANTOM, 0, 1), (PHANTOM, 2, 3), (OPAQUE, 0, 1)] {
        let mut fx = fixture_with(text, "", recording());
        let mut em = Emitter::new_in(alloc());
        let b = certify(&mut fx, &mut em, root).unwrap_or_else(|e| panic!("{e:?}"));
        let rows = [(child, by(K::Auto, &[], &[])), (root, by(K::Auto, &[], &[0]))];
        assert_eq!(b.as_slice(), bytes(&mut fx, &rows, &[]).as_slice());
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    }
    // Cell<u8> is Send by an explicit impl, but !Sync.
    let mut fx = fixture_with(BORROWS, "", recording());
    let mut em = Emitter::new_in(alloc());
    let b = certify(&mut fx, &mut em, 3).unwrap_or_else(|e| panic!("{e:?}"));
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn unpin_handles_are_auto_leaves_and_error_stays_builtin() {
    let mut fx = fixture_with(HANDLES, "", recording());
    let mut em = Emitter::new_in(alloc());
    for i in 0..fx.case.goals.len() {
        let b = certify(&mut fx, &mut em, i).unwrap_or_else(|e| panic!("{e:?}"));
        let rule = if i == 4 { K::Builtin(Builtin::Error) } else { K::Auto };
        assert_eq!(b.as_slice(), bytes(&mut fx, &[(i, by(rule, &[], &[]))], &[]).as_slice());
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn out_reference_and_extended_coroutine_use_their_send_constituent() {
    // The fixture grammar cannot spell OutRef or Coroutine. The interior is Send
    // but neither Sync nor Unpin, and neither other coroutine argument is Send.
    let mut fx = fixture_with(
        "
case interior = cert out references and coroutine interiors
struct Interior
impl !Sync for Interior
impl !Unpin for Interior
goal Interior: Send => yes
",
        "",
        recording(),
    );
    let Pred::Trait { args, .. } = fx.goal(0) else { panic!("expected Interior: Send") };
    let t = fx.tys.list_get(args, 0);
    let region = fx.tys.mk(TyKind::ReStatic).expect("region");
    let out = fx.tys.mk(TyKind::OutRef(region, t)).expect("out reference");
    let ptr = fx.tys.mk(TyKind::RawPtr(t, Mutbl::Not)).expect("pointer");
    let args = fx.tys.mk_list(&[ptr, t, ptr]).expect("coroutine arguments");
    let coroutine = fx.tys.mk(TyKind::Coroutine(def_of("coroutine", "Future"), args)).expect("coroutine");
    let mut em = Emitter::new_in(alloc());
    for (ty, name, children) in [(out, "Send", 1), (out, "Unpin", 0), (coroutine, "Send", 1)] {
        let args = fx.tys.mk_list(&[ty]).expect("self");
        let pred = Pred::Trait { trait_: def_of("trait", name), args, polarity: Polarity::Positive };
        assert_eq!(record(&mut fx, pred), Answer::Yes);
        let b = emit_pred(&mut fx, &mut em, pred).unwrap_or_else(|e| panic!("{e:?}"));
        let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(view.rows(), children + 1);
        assert_eq!(view.nested_len(StepId(children)), children);
        assert!(matches!(view.step(StepId(children)), crate::Step::Auto));
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn auto_choice_questions_survive_rechecking() {
    let hidden = def_of("opaque", "Hidden");
    for (text, question) in [
        (BORROWS, Question::Lang(Lang::Sync)),
        (HANDLES, Question::Impls(def_of("trait", "Unpin"), Shape::Ptr(Mutbl::Not))),
        (OPAQUE, Question::Opaque(hidden)),
        (OPAQUE, Question::OpaqueHidden(hidden)),
    ] {
        let (_, b) = root_certificate(text, "");
        let mut fx = fixture(text, "");
        let (answer, reads) = fx.solve_with_reads(0);
        assert_eq!(answer, Answer::Yes);
        let view = View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        let mut checker = Checker::new_in(alloc());
        let checked = checker.check(view, &mut fx.tys, &fx.world, fx.solver.env_clauses(fx.env)).unwrap_or_else(|e| panic!("{e}"));
        let qs = with alloc = alloc() {
            Questions::from_solve(reads.as_slice(), &checked).unwrap_or_else(|e| panic!("{e}"))
        };
        assert!(checked.reads().iter().any(|r| r.question == question), "{question:?}");
        assert!(qs.reads().iter().any(|r| r.question == question), "{question:?}");
        assert!(qs.stands(&fx.world).unwrap_or_else(|e| panic!("{e}")));
    }
}

#[test]
fn every_fixture_root_is_accepted() {
    for text in CERTIFIABLE {
        let (mut fx, b) = root_certificate(text, "");
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{}: {e}", fx.case.name));
    }
    // The principal and its supertrait both use the first predicate.
    let mut fx = fixture_with(OBJECT, "", recording());
    let mut em = Emitter::new_in(alloc());
    for i in [1, 2] {
        let b = certify(&mut fx, &mut em, i).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(b.as_slice(), bytes(&mut fx, &[(i, by(K::Object(0), &[], &[]))], &[]).as_slice());
        fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn object_emission_uses_the_complete_lifetime_prefix_and_the_selected_binding() {
    use blaze_solve::term::{AliasKind, Rigid};

    let mut fx = fixture_with(OBJECT, "", recording());
    let mut em = Emitter::new_in(alloc());
    let trait_ = def_of("trait", "Iterator");
    let item = def_of("assoc", "Iterator::Item");
    let a = fx.tys.mk(TyKind::ReParam(0)).expect("first lifetime");
    let b = fx.tys.mk(TyKind::ReParam(1)).expect("second lifetime");
    let outer = fx.tys.mk(TyKind::ReStatic).expect("outer lifetime");
    let slots = fx.tys.mk_list(&[a, b]).expect("lifetime prefix");
    let term = fx.tys.mk(TyKind::Char).expect("item");
    let wrong = fx.tys.mk(TyKind::Bool).expect("different item");
    let principal = fx.tys.mk(TyKind::ExTrait(trait_, slots)).expect("principal");
    let binding = fx.tys.mk(TyKind::ExProj(item, slots, term)).expect("binding");
    let bounds = fx.tys.mk_list(&[principal, binding]).expect("bounds");
    let obj = fx.tys.mk(TyKind::Dynamic(bounds, outer)).expect("object");
    for args in [fx.tys.mk_list(&[obj]).expect("implicit"), fx.tys.mk_list(&[obj, a, b]).expect("explicit")] {
        let alias = fx.tys.mk(TyKind::Alias(Rigid::No, AliasKind::Projection, item, args)).expect("alias");
        let implemented = Pred::Trait { trait_, args, polarity: Polarity::Positive };
        for (pred, index) in [(implemented, 0), (Pred::Projection { alias, term }, 1)] {
            assert_eq!(record(&mut fx, pred), Answer::Yes);
            let bytes = emit_pred(&mut fx, &mut em, pred).expect("emit object");
            let view = View::read(bytes.as_slice()).expect("object bytes");
            assert!(matches!(view.step(StepId(view.rows() - 1)), crate::Step::Object { bound } if bound == index));
            fx.check(bytes.as_slice()).expect("check object");
        }
        // The recorded NormalizesTo choice is keyed by the alias and a fresh variable.
        // The requested result must still agree with the binding.
        let forged = Pred::Projection { alias, term: wrong };
        assert!(matches!(
            emit_pred(&mut fx, &mut em, forged),
            Err(NotCertifiable::Refused(CheckError::ObjectProjections { step: StepId(0) }))
        ));
    }
    let args = fx.tys.mk_list(&[obj, b]).expect("partial prefix");
    let partial = Pred::Trait { trait_, args, polarity: Polarity::Positive };
    assert_eq!(record(&mut fx, partial), Answer::No);
    assert!(matches!(emit_pred(&mut fx, &mut em, partial), Err(NotCertifiable::NoChoice { .. })));
}

#[test]
fn fn_ptr_emission_preserves_header_binder_and_effects_and_requires_an_output() {
    use blaze_solve::canon::Decode;
    use blaze_solve::error::{Malformed, SolveError, Stop};
    use blaze_solve::term::{Abi, FnPtrHeader, List, Safety};
    use blaze_solve::tys::FnBinder;

    let mut fx = fixture_with(OBJECT, "", recording());
    let mut em = Emitter::new_in(alloc());
    let trait_ = def_of("trait", "FnPtr");
    let header = FnPtrHeader { abi: Abi::C, safety: Safety::Unsafe, c_variadic: true };
    let binder = FnBinder { bound_vars: 2, effects: Some(0) };
    let region = fx.tys.mk(TyKind::ReBound(0, 0)).expect("bound lifetime");
    let output = fx.tys.mk(TyKind::Bool).expect("output");
    let input = fx.tys.mk(TyKind::Ref(region, output, Mutbl::Not)).expect("input");
    let io = fx.tys.mk_list(&[input, output]).expect("signature");
    let ptr = fx.tys.mk_fn_ptr(io, header, binder).expect("pointer");
    let args = fx.tys.mk_list(&[ptr]).expect("self");
    let pred = Pred::Trait { trait_, args, polarity: Polarity::Positive };
    assert_eq!(record(&mut fx, pred), Answer::Yes);
    let bytes = emit_pred(&mut fx, &mut em, pred).expect("emit pointer");
    fx.check(bytes.as_slice()).expect("check pointer");
    let view = View::read(bytes.as_slice()).expect("pointer bytes");
    let mut words = guard(CapVec::new(), alloc());
    let (buf, word_alloc) = words.parts_mut();
    with alloc = word_alloc {
        view.goal(StepId(0)).copy_into(buf);
    }
    let decoded = Decode::new_in(alloc()).run(&mut fx.tys, words.as_slice()).expect("decode pointer");
    assert_eq!(decoded, Some(pred));

    // FnPtr selection only inspects the outer kind. The signature still has to
    // bind the lifetime of its argument before it can become a certificate.
    let unbound = fx.tys.mk(TyKind::FnPtr(io, header)).expect("missing binder");
    let args = fx.tys.mk_list(&[unbound]).expect("unbound self");
    let pred = Pred::Trait { trait_, args, polarity: Polarity::Positive };
    assert_eq!(record(&mut fx, pred), Answer::Yes);
    assert!(matches!(
        emit_pred(&mut fx, &mut em, pred),
        Err(NotCertifiable::Refused(CheckError::Solve { error: SolveError::Malformed(_), .. }))
    ));

    let malformed = fx.tys.mk(TyKind::FnPtr(List::EMPTY, header)).expect("missing output");
    let args = fx.tys.mk_list(&[malformed]).expect("malformed self");
    let pred = Pred::Trait { trait_, args, polarity: Polarity::Positive };
    assert!(matches!(
        emit_pred(&mut fx, &mut em, pred),
        Err(NotCertifiable::Stop(Stop::Error(SolveError::Malformed(Malformed::Canonical { .. }))))
    ));
}

#[test]
fn chain_is_the_hand_built_derivation() {
    let (mut fx, b) = root_certificate(CHAIN, "");
    let mut hand = fixture(CHAIN, "");
    assert_eq!(b.as_slice(), bytes(&mut hand, &chain_rows(&[UintTy::U32], &[0, 2]), &[]).as_slice());
    fx.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
#[cfg(panic = "unwind")]
#[should_panic(expected = "the allocator refused")]
fn output_allocation_failure_rolls_back_bindings() {
    use blaze_own::testing::FailAt;

    struct CheckRollback {
        fx: Fx<Derivations<'static>>,
        em: Emitter<'static>,
        fail: FailAt<blaze_own::Alloc<'static>>,
        before: u32,
    }

    impl Drop for CheckRollback {
        fn drop(&mut self) {
            assert_eq!(self.fail.seen(), 1);
            assert_eq!(self.fx.tys.bindings_len(), self.before);
            let bytes = certify(&mut self.fx, &mut self.em, 0).unwrap_or_else(|e| panic!("{e:?}"));
            self.fx.check(bytes.as_slice()).unwrap_or_else(|e| panic!("{e}"));
        }
    }

    let mut fx = fixture_with(CHAIN, "", recording());
    assert_eq!(fx.solve(0), Answer::Yes);
    let pred = fx.goal(0);
    let before = fx.tys.bindings_len();
    // Only the output allocator fails, after the generic impl headers have been matched.
    let mut check = CheckRollback { fx, em: Emitter::new_in(alloc()), fail: FailAt::at(alloc(), 0), before };
    let erased = blaze_own::Erased::new(&check.fail);
    let mut out = guard(CapVec::new(), erased.handle());
    let (buf, output_alloc) = out.parts_mut();
    let fx = &mut check.fx;
    with alloc = output_alloc {
        check.em.emit(&mut fx.solver, &mut fx.tys, &fx.world, TypingMode::Analysis, fx.env, pred, buf)
            .unwrap_or_else(|e| panic!("{e:?}"));
    }
}

#[test]
fn mutations_of_the_emitted_chain_are_refused() {
    let (mut fx, _) = root_certificate(CHAIN, "");
    // A wrong impl key at the root: `ib` is an impl of `B`.
    let mut rows = chain_rows(&[UintTy::U32], &[0, 2]);
    rows[3] = (0, by(K::Impl("ib"), &[UintTy::U32], &[0, 2]));
    let b = bytes(&mut fx, &rows, &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::HeaderMismatch { step: StepId(3), impl_: imp("ib") }));
    // A dropped sub-goal.
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U32], &[0]), &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::NestedCount { step: StepId(3), want: 2, have: 1 }));
    // A swapped substitution.
    let b = bytes(&mut fx, &chain_rows(&[UintTy::U8], &[0, 2]), &[]);
    assert_eq!(fx.check(b.as_slice()), Err(CheckError::HeaderMismatch { step: StepId(3), impl_: imp("ia") }));
}

#[test]
fn moved_where_clause_refuses_and_unrelated_impl_accepts() {
    let (_, b) = root_certificate(CHAIN, "");
    // `ia` now asks `T: C`: its second nested step proves `u32: B`.
    let mut moved = fixture(CHAIN_MOVED, "");
    assert_eq!(moved.check(b.as_slice()), Err(CheckError::NestedMismatch { step: StepId(3), clause: 1 }));
    // An impl of another trait added: the old derivation checks, and a new one is the same.
    let mut more = fixture(CHAIN, "impl@d16 Debug for u16");
    more.check(b.as_slice()).unwrap_or_else(|e| panic!("{e}"));
    let (_, b2) = root_certificate(CHAIN, "impl@d16 Debug for u16");
    assert_eq!(b.as_slice(), b2.as_slice());
}

#[test]
fn bytes_equal_across_declaration_order_and_arenas() {
    let (_, b) = root_certificate(CHAIN, "");
    let (_, reordered) = root_certificate(CHAIN_REORDERED, "");
    assert_eq!(b.as_slice(), reordered.as_slice());
    // A second arena whose handles differ: a term made first shifts every later one.
    let mut fx = fixture_with(CHAIN, "", recording());
    fx.tys.mk(TyKind::Uint(UintTy::U128)).unwrap_or_else(|e| panic!("{e:?}"));
    let mut em = Emitter::new_in(alloc());
    assert_eq!(certify(&mut fx, &mut em, 0).unwrap_or_else(|e| panic!("{e:?}")).as_slice(), b.as_slice());
}

#[test]
fn shared_rows_and_back_edges_are_the_hand_built_ones() {
    // `(K, K): Clone`: one `K: Clone` row named twice.
    let (_, b) = root_certificate(TUPLE, "");
    let mut hand = fixture(TUPLE, "");
    let rows = [(1, by(K::Impl("kc"), &[], &[])), (0, by(K::Builtin(Builtin::CopyClone), &[], &[0, 0]))];
    assert_eq!(b.as_slice(), bytes(&mut hand, &rows, &[]).as_slice());
    // `Node: Send`: a back-edge closed with the root.
    let (_, b) = root_certificate(NODE, "");
    let mut hand = fixture(NODE, "");
    let rows = [(0, Row::Back), (1, by(K::Auto, &[], &[0])), (0, by(K::Auto, &[], &[1]))];
    assert_eq!(b.as_slice(), bytes(&mut hand, &rows, &[(0, 2)]).as_slice());
    // `<W<u32> as Get>::Out == u32` by the impl's value.
    let (_, b) = root_certificate(PROJECTION, "");
    let mut hand = fixture(PROJECTION, "");
    let rows = [(1, by(SIZED, &[], &[])), (0, by(K::Normalize("ig"), &[UintTy::U32], &[0]))];
    assert_eq!(b.as_slice(), bytes(&mut hand, &rows, &[]).as_slice());
}

#[test]
fn closure_fn_goal_is_not_certifiable() {
    let mut fx = fixture_with(CLOSURE, "", recording());
    let mut em = Emitter::new_in(alloc());
    match certify(&mut fx, &mut em, 0) {
        Err(NotCertifiable::Unsupported { rule: Rule::Builtin(builtin::Rule::FnTrait(_)), .. }) => {}
        r => panic!("want unsupported FnTrait, got {r:?}"),
    }
    assert_eq!(em.count().not_certifiable[0], 1);
    assert_eq!(em.count().goals, 0);
}

#[test]
fn answers_equal_with_and_without_derivations() {
    for text in CERTIFIABLE.iter().chain([CLOSURE, CHAIN_MOVED].iter()) {
        let mut plain = fixture(text, "");
        let mut rec = fixture_with(text, "", recording());
        for i in 0..plain.case.goals.len() {
            let a = plain.solve(i);
            let b = rec.solve(i);
            assert_eq!(a, b, "{} goal {i}", plain.case.name);
        }
    }
}

#[test]
fn count_line() {
    let mut em = Emitter::new_in(alloc());
    let mut rows = 0u32;
    for text in CERTIFIABLE.iter().chain([CLOSURE].iter()) {
        let mut fx = fixture_with(text, "", recording());
        if let Ok(b) = certify(&mut fx, &mut em, 0) {
            rows += View::read(b.as_slice()).unwrap_or_else(|e| panic!("{e}")).rows();
        }
    }
    let c = em.count();
    assert_eq!(c.goals, u64::try_from(CERTIFIABLE.len()).expect("fixture count"));
    assert_eq!(c.not_certifiable.iter().sum::<u64>(), 1);
    assert_eq!(u64::from(rows), c.steps.iter().sum::<u64>());
}
