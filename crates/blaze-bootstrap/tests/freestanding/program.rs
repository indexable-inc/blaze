#![feature(no_core)]
#![no_core]
#![no_main]

const LEN: usize = 3;

// Exercise the same built-in macro and associated limit as core's U64NotAllOnes
// even on runners without the toolchain shelf.
#[macro_export]
#[rustc_builtin_macro(pattern_type)]
macro_rules! pattern_type {
    ($($arg:tt)*) => {};
}

#[rustc_intrinsic]
pub fn size_of<T>() -> usize;

#[repr(transparent)]
struct Handle(pattern_type!(u64 is 0..u64::MAX));

enum MaybeHandle {
    Some(Handle),
    None,
}

// An as_ref-style match still type-checks a borrow of the absent variant.
// The layout has no address for that field when T is uninhabited.
enum Never {}
enum Value<T> { Present(T), Empty }

impl<T> Value<T> {
    fn as_ref(&self) -> Value<&T> {
        match *self {
            Value::Present(ref value) => Value::Present(value),
            Value::Empty => Value::Empty,
        }
    }
}

fn answer(x: i32) -> i32 {
    // Like std's Windows utf16! macro, a local array bound names a sibling constant.
    const MASKS: [i32; LEN] = [2];
    const LEN: usize = 1;
    let [mask] = MASKS;
    x | mask
}

#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    if size_of::<MaybeHandle>() != 8 {
        return 1;
    }
    let absent: Value<Never> = Value::Empty;
    if let Value::Present(_) = absent.as_ref() {
        return 2;
    }
    match Value::Present(40).as_ref() {
        Value::Present(n) => answer(*n),
        Value::Empty => 3,
    }
}
