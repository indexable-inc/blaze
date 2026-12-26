// The program around one macro crate. `ENTRIES` is written by host/macros.zig.
// A program has no compiler beside it, so it opens the library that is one. All else belongs there, in macro_parents.c:
// an edit here compiles the program of every macro crate again, and an edit there none.
#![feature(proc_macro_internals)]
#![allow(internal_features)]
extern crate proc_macro;
use proc_macro::bridge::client::Client;
use std::ffi::{c_char, c_int, c_void};
#[cfg(unix)]
use std::ffi::{CStr, CString};
#[cfg(unix)]
use std::os::unix::ffi::OsStringExt;
#[cfg(windows)]
use std::os::windows::ffi::OsStrExt;

// `Client` holds one function pointer, as `Entry` in macro_host_main.zig says.
#[repr(C)]
struct Entry {
    client: Client,
    attribute: u8,
}
type Run = unsafe extern "C" fn(*const Entry, usize) -> c_int;
#[cfg(unix)]
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(image: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}
#[cfg(windows)]
#[link(name = "kernel32")]
unsafe extern "system" {
    fn LoadLibraryW(name: *const u16) -> *mut c_void;
    fn GetProcAddress(module: *mut c_void, name: *const c_char) -> *mut c_void;
    fn GetLastError() -> u32;
}

fn main() {
    #[cfg(unix)]
    let code = {
        let library = CString::new(std::env::var_os("BLAZE_MACRO_HOST").unwrap().into_vec()).unwrap();
        // RTLD_NOW. The library exports `Run` under this name, and ENTRIES lives as long as the program.
        unsafe {
            let image = dlopen(library.as_ptr(), 2);
            let entry = if image.is_null() { image } else { dlsym(image, c"blaze_macro_run".as_ptr()) };
            if entry.is_null() {
                eprintln!("{}", CStr::from_ptr(dlerror()).to_string_lossy());
                std::process::exit(70);
            }
            std::mem::transmute::<*mut c_void, Run>(entry)(ENTRIES.as_ptr(), ENTRIES.len())
        }
    };
    #[cfg(windows)]
    let code = {
        let mut wide: Vec<u16> = std::env::var_os("BLAZE_MACRO_HOST").unwrap().encode_wide().collect();
        wide.push(0);
        unsafe {
            let image = LoadLibraryW(wide.as_ptr());
            let entry = if image.is_null() { image } else { GetProcAddress(image, c"blaze_macro_run".as_ptr()) };
            if entry.is_null() {
                eprintln!("LoadLibraryW/GetProcAddress failed: {}", GetLastError());
                std::process::exit(70);
            }
            std::mem::transmute::<*mut c_void, Run>(entry)(ENTRIES.as_ptr(), ENTRIES.len())
        }
    };
    std::process::exit(code);
}
