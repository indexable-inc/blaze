// The twin: many folders.
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
    grant::Many,
};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, inputs: Many<Dir<ReadOnly>>) {
    let _ = inputs;
}
