// The twin: the same test names the one capability it uses.
#![feature(macro_attr)]
use blaze_runtime::{Cx, clock::Clock};

#[blaze_runtime::test]
fn sleeps(_cx: &Cx, clock: Clock) {
    let _ = clock;
}
