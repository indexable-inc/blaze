//! `StmtKind::TailCall` (`become`, RFC 3407) built by term.rs `tail_call`: a callee that can
//! reuse the caller's frame is a real `tail_call`; any other is refused by name as
//! `BuildError::Become`, never built as a call and a return.

use super::*;

/// `become k7(x)` with one `i64` argument and the caller's own `i64` result.
const ONE_ARG: &str = "\
local _0: t0 return
local _1: t0 arg 0
bb0:
  tail_call fn k7<0,0>(copy _1)
";

/// `become k7(x, x, x, x, x, x, x, x, x)`: nine `i64` arguments.
const NINE_ARGS: &str = "\
local _0: t0 return
local _1: t0 arg 0
bb0:
  tail_call fn k7<0,0>(copy _1, copy _1, copy _1, copy _1, copy _1, copy _1, copy _1, copy _1, copy _1)
";

#[test]
fn an_eligible_tail_call_is_a_tail_call() {
    let b = built(ONE_ARG, Panic::Abort).unwrap_or_else(|e| panic!("{e}"));
    let text = printed(&b);
    assert!(text.contains("tail_call "), "a one-register `become` must be a real tail call:\n{text}");}

/// Nine integer arguments are past aarch64's eight argument registers and x86-64's six, but
/// that is the target's emitter's refusal, made for the target it emits for (blaze-build
/// tests/become_refusals.rs `a_become_takes_each_targets_own_register_limit` emits one LIR for
/// both): the builder makes the same target-neutral `tail_call` on every host. Restoring the
/// host-chosen `gpr > max_gpr` refusal in `tail_call` makes this fail on every host.
#[test]
fn a_tail_call_is_built_the_same_whatever_the_host() {
    let b = built(NINE_ARGS, Panic::Abort).unwrap_or_else(|e| panic!("{e}"));
    let text = printed(&b);
    assert!(text.contains("tail_call "), "a nine-argument `become` must be a real tail call:\n{text}");
}
