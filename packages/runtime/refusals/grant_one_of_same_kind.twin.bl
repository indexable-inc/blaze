// The twin: the repeated alternative gone.
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
    grant::OneOf,
    net::Net,
};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, store: OneOf<(Dir<ReadOnly>, Net)>) {
    let _ = store;
}
