// The twin: the folders above, as `Fs::ancestors_in` makes them.
use bstd::{Cx, fs::{Ancestor, AncestorError, Fs}, mem::Frame, vec::Vec};

pub fn run<'a>(cx: &Cx, fs: &Fs, frame: &'a Frame) -> Result<Vec<Ancestor, &'a Frame>, AncestorError> {
    fs.ancestors_in(cx, frame)
}
