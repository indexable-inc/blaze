#![feature(no_core)]
#![no_core]
#![no_main]

const LEN: usize = 3;

fn answer(x: i32) -> i32 {
    // Like std's Windows utf16! macro, a local array bound names a sibling constant.
    const MASKS: [i32; LEN] = [2];
    const LEN: usize = 1;
    let [mask] = MASKS;
    x | mask
}

#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    answer(40)
}
