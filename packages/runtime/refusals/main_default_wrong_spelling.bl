//! refused: runtime::main: a default's spelling does not fit its parameter
// `data` is a folder, and `connect(..)` spells an endpoint (blaze_runtime::grant::defaults `Shape::fits`).
#![feature(macro_attr)]

use blaze_runtime::{
    Cx,
    fs::{Dir, ReadOnly},
};

#[blaze_runtime::main(data = connect("example.com:443"))]
pub fn main(_cx: &Cx, data: Dir<ReadOnly>) {
    let _ = data;
}
