//! refused: no method named `create` found
// A folder granted read only cannot be written: `create` is on `Dir<ReadWrite>` only, so a
// `main` that takes `data: Dir<ReadOnly>` (blaze_runtime::grant) cannot make a file in it.
use blaze_runtime::{Cx, fs::{Dir, ReadOnly}, path::Path};

pub fn run(cx: &Cx, data: Dir<ReadOnly>, at: &Path) {
    let _ = data.create(cx, at);
}
