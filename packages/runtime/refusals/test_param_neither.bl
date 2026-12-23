//! refused: blaze_sim::AnyIn<&Frame>
// A test's parameter after `cx` is a capability (`blaze_runtime::grant::Grant`) or a value drawn from
// the tape (`blaze_sim::AnyIn<&Frame>` and `Debug`) (D109). A type that is neither is refused
// as the crate compiles by `blaze_runtime::test::Param`'s message, which names both traits (with the
// feature `sim-draws` on or off: the substring above is in both messages).
#![feature(macro_attr)]
use blaze_runtime::Cx;

struct Ledger;

#[blaze_runtime::test]
fn keeps_what_it_committed(_cx: &Cx, ledger: Ledger) {
    let _ = ledger;
}
