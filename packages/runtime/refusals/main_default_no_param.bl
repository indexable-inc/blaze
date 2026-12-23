//! refused: runtime::main: a default names no parameter of `main`
// `cache` is no parameter of `main`, so its default is refused as the crate compiles
// (blaze_runtime::grant::defaults `Manifest::with_defaults`).
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
};

#[blaze_runtime::main(cache = dir("."))]
pub fn main(_cx: &Cx, data: Dir<ReadOnly>) {
    let _ = data;
}
