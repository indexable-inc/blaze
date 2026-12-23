// The twin: the folders above, as `Fs::ancestors_in` makes them.
use blaze_mem::Frame;
use blaze_own::Vec;
use blaze_runtime::{Cx, fs::{Ancestor, AncestorError, Fs}};

pub fn run<'a>(cx: &Cx, fs: &Fs, frame: &'a Frame) -> Result<Vec<Ancestor, &'a Frame>, AncestorError> {
    fs.ancestors_in(cx, frame)
}
