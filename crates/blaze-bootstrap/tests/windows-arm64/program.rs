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
    // The Windows standard library queries layouts in constant expressions.
    const WORDS: &[u16] = &[1, 2, 3];
    const BYTES: usize = std::mem::size_of_val(WORDS);
    const ALIGN: usize = std::mem::align_of_val(WORDS);
    const TEXT: usize = std::mem::size_of_val("é");
    const WORD: usize = std::mem::size_of_val(&0u32);
    if BYTES != 6 || ALIGN != 2 || TEXT != 2 || WORD != 4 {
        return 2;
    }
    if unsafe { atexit(goodbye) } != 0 {
        return 1;
    }
    std::mem::size_of::<usize>() as i32
}
