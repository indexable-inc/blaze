// The program around one macro crate. `ENTRIES` is written by host/macros.zig.
// A program has no compiler beside it, so it opens the library that is one.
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
type Serve = unsafe extern "C" fn(*const Entry, usize, *const u8, usize) -> c_int;
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(image: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

fn main() {
    let library = std::env::var_os("BLAZE_MACRO_HOST").unwrap();
    // No other thread runs yet, and no macro shall see it.
    unsafe { std::env::remove_var("BLAZE_MACRO_HOST") };
    let library = CString::new(library.into_vec()).unwrap();
    let out = std::env::var_os("OUT_DIR").unwrap();
    let packet = std::fs::read(std::path::Path::new(&out).join("requests")).unwrap();
    // OUT_DIR held the packet. A macro shall see that of the crate that calls it, if any.
    unsafe {
        match std::env::var_os("BLAZE_MACRO_OUT") {
            Some(own) => std::env::set_var("OUT_DIR", own),
            None => std::env::remove_var("OUT_DIR"),
        }
        std::env::remove_var("BLAZE_MACRO_OUT");
    }
    // RTLD_NOW. The library exports `Serve` under this name, and both slices
    // live throughout the call.
    let code = unsafe {
        let image = dlopen(library.as_ptr(), 2);
        let entry = if image.is_null() { image } else { dlsym(image, c"blaze_macro_serve".as_ptr()) };
        if entry.is_null() {
            eprintln!("{}", CStr::from_ptr(dlerror()).to_string_lossy());
            std::process::exit(70);
        }
        std::mem::transmute::<*mut c_void, Serve>(entry)(ENTRIES.as_ptr(), ENTRIES.len(), packet.as_ptr(), packet.len())
    };
    std::process::exit(code);
}
