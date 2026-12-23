// The twin: one `Maybe`.
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
    grant::Maybe,
};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, data: Maybe<Dir<ReadOnly>>) {
    let _ = data;
}
