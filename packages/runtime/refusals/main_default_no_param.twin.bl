// The twin: the default names the parameter.
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
};

#[blaze_runtime::main(data = dir("."))]
pub fn main(_cx: &Cx, data: Dir<ReadOnly>) {
    let _ = data;
}
