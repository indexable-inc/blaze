// The program around one macro crate. `ENTRIES` is written by host/macros.zig.
// A program has no compiler beside it, so it opens the library that is one. All else belongs there, in macro_parents.c:
// an edit here compiles the program of every macro crate again, and an edit there none.
#![feature(proc_macro_internals)]
#![allow(internal_features)]
extern crate proc_macro;
use proc_macro::bridge::client::Client;
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::os::unix::ffi::OsStringExt;

// `Client` holds one function pointer, as `Entry` in macro_host_main.zig says.
#[repr(C)]
struct Entry {
    client: Client,
    attribute: u8,
}
type Run = unsafe extern "C" fn(*const Entry, usize) -> c_int;
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(image: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

fn main() {
    let library = CString::new(std::env::var_os("BLAZE_MACRO_HOST").unwrap().into_vec()).unwrap();
    // RTLD_NOW. The library exports `Run` under this name, and ENTRIES lives as long as the program.
    let code = unsafe {
        let image = dlopen(library.as_ptr(), 2);
        let entry = if image.is_null() { image } else { dlsym(image, c"blaze_macro_run".as_ptr()) };
        if entry.is_null() {
            eprintln!("{}", CStr::from_ptr(dlerror()).to_string_lossy());
            std::process::exit(70);
        }
        std::mem::transmute::<*mut c_void, Run>(entry)(ENTRIES.as_ptr(), ENTRIES.len())
    };
    std::process::exit(code);
}
