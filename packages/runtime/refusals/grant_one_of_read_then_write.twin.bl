// The twin: write if granted, else read (accepted).
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly, ReadWrite},
    grant::OneOf,
};

#[blaze_runtime::main]
pub fn main(_cx: &Cx, store: OneOf<(Dir<ReadWrite>, Dir<ReadOnly>)>) {
    let _ = store;
}
