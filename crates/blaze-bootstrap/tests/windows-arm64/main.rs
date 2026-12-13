#![no_main]

unsafe extern "C" {
    fn atexit(callback: extern "C" fn()) -> i32;
}

// Printing here exercises stdio, static TLS, and the CRT shutdown path together.
extern "C" fn goodbye() {
    println!("hello from Windows ARM64");
}

// The exit code also checks the target layout in the pinned sysroot.
#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    if unsafe { atexit(goodbye) } != 0 {
        return 1;
    }
    std::mem::size_of::<usize>() as i32
}
