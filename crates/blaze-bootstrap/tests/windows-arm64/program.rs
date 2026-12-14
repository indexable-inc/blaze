#![no_main]
#![feature(temporary_niche_types)]

unsafe extern "C" {
    fn atexit(callback: extern "C" fn()) -> i32;
}

// Printing here exercises stdio, static TLS, and the CRT shutdown path together.
extern "C" fn goodbye() {
    println!("hello from Windows ARM64");
}

// On Windows the CLI's served-process endpoint contains Infallible.
struct Endpoint {
    _never: core::convert::Infallible,
}

// Keep the operands live at runtime. Windows cannot load these compiler
// division, remainder and conversion helpers from kernel32.dll.
fn wide_arithmetic(arg: u128) -> bool {
    let d = arg << 89;
    let n = 42 * d + 1;
    let signed = -(n as i128);
    if n / d != 42 || n % d != 1 || signed / (d as i128) != -42 || signed % (d as i128) != -1 {
        return false;
    }
    // Just above halfway between adjacent floats. Double rounding loses the low bit.
    let single = (1u128 << 80) + (1 << 56) + arg;
    let double = (1u128 << 80) + (1 << 27) + arg;
    if (single as f32).to_bits() != 0x6780_0001 || (double as f64).to_bits() != 0x44f0_0000_0000_0001 {
        return false;
    }
    let neg = -(d as i128);
    let f = d as f32;
    let g = d as f64;
    f as u128 == d && g as u128 == d && neg as f32 == -f && neg as f64 == -g
        && (-f) as i128 == neg && (-g) as i128 == neg
}

// The exit code also checks the target layout in the pinned sysroot.
#[cfg(all(windows, target_arch = "aarch64", target_env = "msvc"))]
pub extern "C" fn main(argc: i32, argv: *const *const u8) -> i32 {
    // The Windows I/O driver reaches these pattern types through its handle types.
    // Their excluded upper bound gives Option its discriminant without a tag.
    use core::num::niche_types::{U32NotAllOnes, U64NotAllOnes};
    if std::mem::size_of::<Option<U64NotAllOnes>>() != 8 || std::mem::size_of::<Option<U32NotAllOnes>>() != 4 {
        return 3;
    }
    if argc < 1 || argv.is_null() || unsafe { (*argv).is_null() || !(*argv.add(argc as usize)).is_null() } {
        return 4;
    }
    if !inline_crt() {
        return 11;
    }
    if !wide_arithmetic(argc as u128) {
        return 9;
    }
    // std's MSVC bindings for hypot and hypotf use underscored UCRT names.
    let scale = argc as f32;
    if (3.0f32 * scale).hypot(4.0f32 * scale) != 5.0f32 * scale
        || (3.0 * scale as f64).hypot(4.0 * scale as f64) != 5.0 * scale as f64
    {
        return 10;
    }
    let mut endpoint: Option<Endpoint> = None;
    if endpoint.as_ref().is_some() || endpoint.as_mut().is_some() {
        return 7;
    }
    if argc != 1 {
        if argc != 4 {
            return 5;
        }
        // The PE entry converts Windows UTF-16 to null-terminated UTF-8 strings.
        unsafe {
            if std::ffi::CStr::from_ptr((*argv.add(1)).cast()).to_bytes() != "é x".as_bytes()
                || *(*argv.add(2)) != 0
                || std::ffi::CStr::from_ptr((*argv.add(3)).cast()).to_bytes() != "😀".as_bytes()
            {
                return 6;
            }
        }
    }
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

// The SDK implements these inline. Importing the names directly prevents
// the loader from starting the executable.
unsafe extern "C" {
    fn printf(fmt: *const u8, ...) -> i32;
    fn fprintf(stream: *mut u8, fmt: *const u8, ...) -> i32;
    fn snprintf(buf: *mut u8, len: usize, fmt: *const u8, ...) -> i32;
    fn vsnprintf(buf: *mut u8, len: usize, fmt: *const u8, args: *const u64) -> i32;
    fn __acrt_iob_func(stream: u32) -> *mut u8;
    fn ldexpf(f: f32, power: i32) -> f32;
    fn frexpf(f: f32, power: *mut i32) -> f32;
}

fn inline_crt() -> bool {
    let mut buffer = [0u8; 10];
    let mut power = 0;
    // SAFETY: all formats are terminated and match the argument types. Each
    // length fits the writable buffer. On Windows ARM64 a va_list is a pointer
    // to successive eight-byte argument slots, including promoted integers.
    unsafe {
        let written = snprintf(
            buffer.as_mut_ptr(), buffer.len(), b"%d%d%d%d%d%d%.1f\0".as_ptr(),
            1, 2, 3, 4, 5, 6, 7.5f64,
        );
        if written != 9 || buffer != *b"1234567.5\0" {
            return false;
        }
        let args = [12345u64];
        if vsnprintf(buffer.as_mut_ptr(), 4, b"%d\0".as_ptr(), args.as_ptr()) != 5
            || buffer[3] != 0 || buffer[4] != b'5'
        {
            return false;
        }
        let stream = __acrt_iob_func(1);
        !stream.is_null() && fprintf(stream, b"%s\0".as_ptr(), b"\0".as_ptr()) == 0
            && printf(b"%s\0".as_ptr(), b"\0".as_ptr()) == 0
            && frexpf(12.0f32, &mut power) == 0.75f32 && power == 4 && ldexpf(0.75f32, power) == 12.0f32
    }
}
