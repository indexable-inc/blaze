#![feature(no_core, thread_local)]
#![no_core]
#![no_main]

#[thread_local]
static mut COUNT: u32 = 40;

#[repr(align(4096))]
struct Page(u32);

#[thread_local]
static mut FLAG: Page = Page(0);

// Neither the DLL nor the exported name can be inferred from the Rust identifier.
#[cfg_attr(windows, link(name = "bcryptprimitives", kind = "raw-dylib"))]
unsafe extern "system" {
    #[link_name = "ProcessPrng"]
    fn fill(buffer: *mut u8, len: usize) -> i32;
}

// Import libraries apply to the whole program, including declarations elsewhere.
#[link(name = "USER32")]
unsafe extern "system" {}

unsafe extern "system" {
    #[link_name = "GetSystemMetrics"]
    fn screen_metric(index: i32) -> i32;
    fn CreateThread(
        attrs: usize,
        stack: usize,
        start: extern "system" fn(usize) -> u32,
        arg: usize,
        flags: u32,
        id: usize,
    ) -> usize;
    fn WaitForSingleObject(handle: usize, timeout: u32) -> u32;
    fn GetExitCodeThread(handle: usize, code: *mut u32) -> i32;
    fn CloseHandle(handle: usize) -> i32;
}

fn first(bytes: *const u8) -> u32 {
    unsafe { *bytes as u32 }
}

extern "system" fn worker(_: usize) -> u32 {
    unsafe {
        // Each thread starts from the original template, including the zeroed slot.
        if (&raw const FLAG as usize) & 4095 != 0 {
            return 1;
        }
        let start = COUNT | FLAG.0;
        COUNT = 5;
        FLAG.0 = 1;
        start
    }
}

pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    unsafe {
        if (&raw const FLAG as usize) & 4095 != 0 {
            return 1;
        }
        // The odd-length inline literal also exercises PE unwind range alignment.
        COUNT = first(b"\x02ab" as *const u8);
        let mut byte = 0u8;
        // SM_CXSCREEN may be zero on a headless runner.
        if fill(&raw mut byte, 1) == 0 || screen_metric(0) < 0 {
            return 1;
        }
        let thread = CreateThread(0, 0, worker, 0, 0, 0);
        let mut result = 0;
        WaitForSingleObject(thread, 30000);
        GetExitCodeThread(thread, &raw mut result);
        CloseHandle(thread);
        // The worker returned 40. Its stores must leave our slots at 2 and 0.
        (result | COUNT | FLAG.0) as i32
    }
}
