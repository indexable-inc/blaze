#![feature(no_core)]
#![no_core]
#![no_main]

fn answer(x: i32) -> i32 {
    x | 2
}

#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    answer(40)
}
