//! refused: a `Many` of a kind that fills itself
// A clock takes no grant, so there is nothing to have many of (blaze_runtime::grant::compose `many_form`).
#![feature(macro_attr)]

use blaze_runtime::{Cx, clock::Clock, grant::Many};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, clocks: Many<Clock>) {
    let _ = clocks;
}
