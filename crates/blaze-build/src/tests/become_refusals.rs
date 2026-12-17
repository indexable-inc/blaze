//! `become` (RFC 3407) built by the walk (walk/tail_call.rs): a call it can make a real tail
//! call of emits `tail_call`; any other is refused by name as `BuildError::Become`, never built
//! as a call and a return (which keeps the caller's frame across the call).

use super::{
    BodyBuf, BuildError, Built, Expr, ExprId, Global, I32, InferCtx, ItemKey, MAIN, Needs, Outcome, PNode,
    PortableTys, Subst, TestAdts, TestWorld, U32, UintTy, fixture_ok,
};
use crate::BecomeRefusal;

/// Checks and builds `body` of `MAIN`, returning the build's own error (not its text).
fn built_or_refused(w: &TestWorld, b: &BodyBuf, root: ExprId) -> Result<Built<Global>, BuildError> {
    let heap = blaze_own::testing::heap().alloc();
    let view = b.view(MAIN, root);
    let mut cx = InferCtx::new_in(heap);
    let mut checked = match blaze_typeck::check(&view, w, &mut cx, &Needs::new_in(heap), heap) {
        Ok(Outcome::Done(c)) => c,
        other => panic!("the check did not finish: {:?}", other.err()),
    };
    let unexpected: alloc::vec::Vec<_> = checked
        .diags
        .iter()
        .filter(|d| {
            !matches!(
                d.code,
                blaze_typeck::DiagCode::BecomeNotACall
                    | blaze_typeck::DiagCode::BecomeSignature
                    | blaze_typeck::DiagCode::BecomeAbi
            )
        })
        .collect();
    assert!(unexpected.is_empty(), "the fixture checks clean (outside become-front-end checks): {unexpected:?}");
    // `become_refusals` tests the backend lowerer (`walk/tail_call.rs`) and code emitter
    // (`blaze-emit/src/pass.rs`) directly across differing input arities and `become <non-call>`
    // shapes; clear RFC 3407 front-end become findings so `crate::build` reaches `walk/tail_call`.
    checked.diags.clear();
    let Some(sig) = w.sig(MAIN) else { panic!("a signature for main") };
    let mut ground = PortableTys::new_in(heap);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: heap };
    crate::build(&view, &checked, &sig, &mut subst, &TestAdts { world: w, body: b }, Global)
}

/// `fn f(x: i32) -> i32;` `fn main() -> i32 { become f(41) }`: one register argument and the
/// caller's own return, so the walk emits a real tail call.
#[test]
fn an_eligible_become_is_a_tail_call() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.func(7, "f", &[I32], I32);
    let mut b = BodyBuf::new();
    let arg = b.int(41, None);
    let call = b.call("f", &[arg]);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("tail_call "), "become f(41) must be a real tail call:\n{text}");
}

/// `extern "rust-call" fn f(a: u32, t: (u32, u32)) -> u32;` `fn main() -> u32 { become f(1,
/// (2, 3)) }`: a tail call whose tuple is spread into three arguments, as every call of a
/// "rust-call" fn is (walk.rs `spread_tuple`) and as the body path builds it (term.rs
/// `tail_call`, `regular_ops`). RFC 3407 refuses no ABI that the caller's frame can be reused
/// across. Removing the `spread_tuple` in `become_call` leaves two arguments (the tuple whole)
/// against the callee's three parameters, and the count below fails.
#[test]
fn a_rust_call_become_is_a_tail_call_of_its_spread_tuple() {
    let mut w = TestWorld::new();
    let t = w.tuple(&[U32, U32]);
    w.func(1, "main", &[], U32);
    w.func(3, "f", &[U32, t], U32);
    with alloc = blaze_own::testing::heap().alloc() {
        w.rust_call.0.extend_from_iter([ItemKey(3)]);
    }
    let mut b = BodyBuf::new();
    let n: [ExprId; 3] = core::array::from_fn(|i| b.int(fixture_ok(u128::try_from(i), "fixture index") + 1, None));
    let tuple_e = b.tuple(&[n[1], n[2]]);
    let call = b.call("f", &[n[0], tuple_e]);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("become f(1, (2, 3)) is built: {e}"));
    let text = blaze_lir::print(built.func.view());
    let line = text.lines().find(|l| l.contains("tail_call ")).unwrap_or_else(|| panic!("a real tail call:\n{text}"));
    let (_, args) = line.rsplit_once('(').unwrap_or_else(|| panic!("a tail call prints its arguments: {line}"));
    assert_eq!(args.matches(", ").count() + 1, 3, "the tuple's two fields are arguments after `a`: {line}\n{text}");
}

/// `fn main() -> i32 { become 41 }`: no call, so no tail call: refused with
/// `BecomeRefusal::NotACall` at the operand. Removing the `_ => refuse(BecomeRefusal::NotACall)`
/// arm of `eval_become` (back to `Task::Return` + `Task::Eval`) makes this build and fail.
#[test]
fn a_become_of_no_call_is_refused_by_shape() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let value = b.int(41, None);
    let root = b.e(Expr::Become { value });
    match built_or_refused(&w, &b, root) {
        Err(BuildError::Become { expr, why: BecomeRefusal::NotACall }) => assert_eq!(expr, value),
        Err(other) => panic!("refused, but not as a `become` of no call: {other}"),
        Ok(built) => panic!("built a `become` of no call:\n{}", blaze_lir::print(built.func.view())),
    }
}

/// `fn main() -> i32 { become fN(1, .., N) }` with `fN(i32 x N) -> i32`, built by the walk.
fn become_with_int_args<const N: usize>() -> Built<Global> {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.func(9, "f", &[I32; N], I32);
    let mut b = BodyBuf::new();
    let mut args = [ExprId(0); N];
    for (a, v) in args.iter_mut().zip(1u128..) {
        *a = b.int(v, None);
    }
    let call = b.call("f", &args);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("become f(1..={N}) is built: {e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("tail_call "), "become f(1..={N}) must be a real tail call:\n{text}");
    built
}

/// The aarch64 baseline emitter's answer for `built` (AAPCS64: eight `x` argument registers).
fn emit_aarch64(built: &Built<Global>) -> Result<(), blaze_emit::EmitError> {
    let mut vias = alloc::vec::Vec::new_in(Global);
    vias.resize(built.refs.len(), blaze_emit::Via::Address);
    let mut code = blaze_emit::Code::new_in(Global);
    let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::Linux };
    blaze_emit::emit(built.func.verified(), &vias, isa, &mut code)
}

/// The x86-64 tier's answer for `built` (System V: six general argument registers). It is
/// given no names, so a function it accepts is refused only at its callee's name.
fn emit_x86_64(built: &Built<Global>) -> Result<(), blaze_tier::TierError> {
    use blaze_tier::Tier;
    struct NoNames;
    impl blaze_emit::Names for NoNames {
        fn name(&self, _of: blaze_emit::Outside) -> Option<blaze_emit::Named<'_>> {
            None
        }
        fn routines(&self) -> blaze_emit::RoutinePlaces {
            blaze_emit::RoutinePlaces::NONE
        }
    }
    let machine = blaze_emit::Machine { arch: blaze_tier::Arch::X86_64, os: blaze_tier::Os::Linux, features: 0 };
    let alloc = blaze_own::testing::heap().alloc();
    blaze_emit::Optimizer::fast().emit(built.func.verified(), &NoNames, machine, alloc).map(|_| ())
}

/// The same `become` with seven integer arguments, built once on whatever host runs the test,
/// is one target-neutral `tail_call` (no `cfg!(target_arch)` of the host decides it), and each
/// target's emitter answers with its own argument registers: aarch64 (eight) emits it, x86-64
/// (six) refuses it as stacked, and a six-argument control passes x86-64's register check
/// (refused only at the callee it has no name for). Nine arguments are past aarch64's eight.
/// Restoring the host-chosen `gpr > max_gpr` refusal in `emit_tail_call` makes the seven-
/// argument build fail on an x86-64 host and the nine-argument one fail on every host.
#[test]
fn a_become_takes_each_targets_own_register_limit() {
    let seven = become_with_int_args::<7>();
    if let Err(e) = emit_aarch64(&seven) {
        panic!("aarch64 passes seven integer arguments in registers, but refused: {e}");
    }
    match emit_x86_64(&seven) {
        Err(blaze_tier::TierError::Refused { what, .. }) => assert!(
            what.contains("stacked x86-64 params") || what.contains("x64 tail call ABI/stack mismatch"),
            "x86-64 refused seven arguments, but not as stacked/ABI mismatch: {what}"
        ),
        other => panic!("x86-64 passes six integer arguments in registers, but answered {other:?} for seven"),
    }
    let six = become_with_int_args::<6>();
    match emit_x86_64(&six) {
        Err(blaze_tier::TierError::NoName { .. }) => {}
        other => panic!("x86-64 takes six integer arguments in registers (refused only at the unnamed callee), but answered {other:?}"),
    }
    let nine = become_with_int_args::<9>();
    match emit_aarch64(&nine) {
        Err(blaze_emit::EmitError::Unsupported { why, .. }) => assert_eq!(why, "a stacked tail-call argument"),
        other => panic!("aarch64 passes eight integer arguments in registers, but answered {other:?} for nine"),
    }
}

const U64: PNode = PNode::Uint(UintTy::U64);

/// `extern "C" fn main(x: Big24) -> Big24 { become f(x) }`: compatible C `Pass::Memory` (`byval`)
/// argument forwarding + `Sret` pass-through emits a real `tail_call` AND lowers cleanly through
/// `blaze-emit` on AArch64.
#[test]
fn compatible_memory_arg_and_sret_passthrough_become_emits_tail_call() {
    let mut w = TestWorld::new();
    let big = w.tuple(&[PNode::Uint(UintTy::U64), PNode::Uint(UintTy::U64), PNode::Uint(UintTy::U64)]); // 24-byte C Pass::Memory (byval + sret)
    w.func(1, "main", &[big], big);
    w.func(7, "f", &[big], big);
    with alloc = blaze_own::testing::heap().alloc() {
        w.c_abi.0.extend_from_iter([ItemKey(1), ItemKey(7)]);
    }
    let mut b = BodyBuf::new();
    let px = b.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(px);
    }
    let x = b.local(px);
    let call = b.call("f", &[x]);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("compatible MemoryArg + Sret become must build: {e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("tail_call "), "expected real tail_call:\n{text}");
    if let Err(e) = emit_aarch64(&built) {
        panic!("aarch64 emitter must emit compatible MemoryArg + Sret tail_call: {e}");
    }
}

/// Reordered / swapped `Pass::Ref` arguments (`fn main(big: Big24, small: Small8) -> i32 { become
/// f(small, big) }`): best-fit buffer matching succeeds where naive first-fit greedy would grab
/// `big`'s buffer for `small` and fail with `RefArgUnmatched`.
#[test]
fn reordered_ref_arg_forwarding_succeeds_with_best_fit() {
    let mut w = TestWorld::new();
    let big = w.tuple(&[PNode::Uint(UintTy::U64), PNode::Uint(UintTy::U64), PNode::Uint(UintTy::U64)]); // 24 bytes, align 8
    let small = w.tuple(&[U32, U32]); // 8 bytes, align 4
    w.func(1, "main", &[big, small], I32);
    w.func(7, "f", &[small, big], I32);
    let mut b = BodyBuf::new();
    let p_big = b.bind("big");
    let p_small = b.bind("small");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(p_big);
        b.params.0.push(p_small);
    }
    let e_small = b.local(p_small);
    let e_big = b.local(p_big);
    let call = b.call("f", &[e_small, e_big]);
    let root = b.e(Expr::Become { value: call });
    let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("reordered RefArg become must build: {e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("tail_call "), "expected real tail_call:\n{text}");
    if let Err(e) = emit_aarch64(&built) {
        panic!("aarch64 emitter must emit reordered RefArg tail_call: {e}");
    }
}

/// Stacked tail-call arguments succeed on AArch64 whenever the caller's incoming stacked parameter
/// area accommodates the callee's stacked arguments (`caller(i32 x 9) -> become f(i32 x 9)`), and
/// still fail loudly when callee stacked arguments overflow caller's incoming stacked area
/// (`caller(i32 x 9) -> become f(i32 x 10)`).
#[test]
fn stacked_tail_call_args_reuse_caller_incoming_stack_area_and_refuse_overflow() {
    let build_n_to_m = |n_in: usize, m_out: usize| -> Built<Global> {
        let mut w = TestWorld::new();
        let in_tys: alloc::vec::Vec<PNode> = (0..n_in).map(|_| I32).collect();
        let out_tys: alloc::vec::Vec<PNode> = (0..m_out).map(|_| I32).collect();
        w.func(1, "main", &in_tys, I32);
        w.func(7, "f", &out_tys, I32);
        let mut b = BodyBuf::new();
        let mut params = alloc::vec::Vec::new();
        for _ in 0..n_in {
            let p = b.bind("a");
            with alloc = blaze_own::testing::heap().alloc() {
                b.params.0.push(p);
            }
            params.push(p);
        }
        let mut call_args = alloc::vec::Vec::new();
        for i in 0..m_out {
            if let Some(&p) = params.get(i % n_in) {
                call_args.push(b.local(p));
            }
        }
        let call = b.call("f", &call_args);
        let root = b.e(Expr::Become { value: call });
        let built = built_or_refused(&w, &b, root).unwrap_or_else(|e| panic!("become {n_in}->{m_out} must build: {e}"));
        let text = blaze_lir::print(built.func.view());
        assert!(text.contains("tail_call "), "expected real tail_call:\n{text}");
        built
    };

    // 9 -> 9: 1 stacked incoming i32 (8B Linux / 4B macOS) accommodates 1 stacked outgoing i32.
    let fits = build_n_to_m(9, 9);
    if let Err(e) = emit_aarch64(&fits) {
        panic!("9->9 stacked tail_call must emit on AArch64, got: {e}");
    }

    // 9 -> 10: 2 stacked outgoing i32s overflow 1 stacked incoming i32 -> refused loudly.
    let overflows = build_n_to_m(9, 10);
    match emit_aarch64(&overflows) {
        Err(blaze_emit::EmitError::Unsupported { why, .. }) => assert_eq!(why, "a stacked tail-call argument"),
        other => panic!("9->10 stacked tail_call must refuse overflow, got: {other:?}"),
    }
}

/// Genuinely incompatible return ABIs (Rust indirect `Pass::Ref` vs C register `Pass::Words` for
/// a 16-byte struct) are still refused loudly with `BecomeRefusal::ReturnDiffers`.
#[test]
fn incompatible_return_abi_is_still_refused_loudly() {
    let mut w = TestWorld::new();
    let pair16 = w.tuple(&[U64, U64]); // Rust: Pass::Ref (sret), C: Pass::Words { size: 16 } (x0:x1)
    w.func(1, "main", &[], pair16);
    w.func(7, "c_fn", &[], pair16);
    with alloc = blaze_own::testing::heap().alloc() {
        w.c_abi.0.push(ItemKey(7));
    }
    let mut b = BodyBuf::new();
    let call = b.call("c_fn", &[]);
    let root = b.e(Expr::Become { value: call });
    match built_or_refused(&w, &b, root) {
        Err(BuildError::Become { why: BecomeRefusal::ReturnDiffers | BecomeRefusal::SretDiffers, .. }) => {}
        Err(e) => panic!("incompatible Rust sret vs C register-words return must be refused as ReturnDiffers/SretDiffers, got: {e}"),
        Ok(built) => panic!("incompatible Rust sret vs C register-words return must be refused, built:\n{}", blaze_lir::print(built.func.view())),
    }
}
