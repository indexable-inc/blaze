// The twin: the same `main` with a capability there.
#![feature(macro_attr)]

use blaze_runtime::{Cx, clock::Clock, out::Out};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, out: Out, count: Clock) {
    let _ = (out, count);
}
