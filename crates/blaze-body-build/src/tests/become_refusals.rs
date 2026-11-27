//! `StmtKind::TailCall` (`become`, RFC 3407) built by term.rs `tail_call`: a callee that can
//! reuse the caller's frame is a real `tail_call`; any other is refused by name as
//! `BuildError::Become`, never built as a call and a return.

use super::*;
use blaze_build::BecomeRefusal;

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

/// Nine integer arguments are more than either target passes in registers (8 on aarch64, 6
/// on x86_64): refused at row 0 with `BecomeRefusal::Registers` naming the count. Restoring the
/// old call + return path (or dropping the `gpr > max_gpr` refusal) makes this build.
#[test]
fn a_tail_call_past_the_argument_registers_is_refused() {
    match built(NINE_ARGS, Panic::Abort) {
        Err(BuildError::Become { stmt, why: BecomeRefusal::Registers { gpr: 9, fpr: 0 } }) => assert_eq!(stmt.0, 0),
        Err(other) => panic!("refused, but not by its argument registers: {other}"),
        Ok(b) => panic!("built a `become` past the argument registers:\n{}", printed(&b)),
    }
}
