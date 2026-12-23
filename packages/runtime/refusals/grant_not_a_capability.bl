//! refused: `main` cannot take a `u32`
// A parameter of `main` whose type is no capability (blaze_runtime::grant::Grant) is refused at that
// parameter: the error names the type and lists the kinds.
#![feature(macro_attr)]

use blaze_runtime::{Cx, out::Out};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, out: Out, count: u32) {
    let _ = (out, count);
}
