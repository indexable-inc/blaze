#![no_main]

// The exit code proves the target layout reached the executable through the pinned sysroot.
#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    std::mem::size_of::<usize>() as i32
}
