//! Resident dispatcher for the pinned Windows ARM64 Rust panic ABI in
//! library/std/src/sys/personality/blaze_windows.rs. A lazy guest personality
//! can itself need the parent or allocate. Never enter it during SEH dispatch.

use core::ffi::c_void;

use blaze_sys::windows::diagnostics::EXCEPTION_RECORD;

use super::{Bind, Dlsym, RunModeError};

/// A leaf tail transfer. Windows supplies x0..x3. Supply the immutable guest
/// function pointer as the cookie in x4 and the pinned ntdll export in x5.
/// No mutable slot, lazy resolver, allocation or DLL lookup during dispatch.
pub(super) fn thunk(cookie: u64) -> Result<[u8; 40], RunModeError> {
    let unwind = Dlsym.address("ntdll.dll!RtlUnwindEx", c"ntdll.dll!RtlUnwindEx")
        .map_err(|_| RunModeError::NotBuilt { what: "ntdll.dll!RtlUnwindEx" })?;
    let mut code = [0u8; 40];
    code[0..4].copy_from_slice(&0x5800_0084u32.to_le_bytes()); // ldr x4, [pc, #16]
    code[4..8].copy_from_slice(&0x5800_00a5u32.to_le_bytes()); // ldr x5, [pc, #20]
    code[8..12].copy_from_slice(&0x5800_00d0u32.to_le_bytes()); // ldr x16, [pc, #24]
    code[12..16].copy_from_slice(&blaze_code::a64::BR_X16.to_le_bytes());
    code[16..24].copy_from_slice(&cookie.to_le_bytes());
    code[24..32].copy_from_slice(&unwind.to_le_bytes());
    code[32..40].copy_from_slice(&(dispatch as *const () as u64).to_le_bytes());
    Ok(code)
}

// Windows SDK ARM64 DISPATCHER_CONTEXT prefix through ControlPcIsUnwound.
#[repr(C)]
struct Dispatcher {
    control_pc: usize,
    image_base: usize,
    function_entry: *const c_void,
    establisher_frame: usize,
    target_pc: usize,
    context_record: *mut c_void,
    language_handler: *const c_void,
    handler_data: *const u32,
    history_table: *mut c_void,
    scope_index: u32,
    control_pc_is_unwound: u8,
}

type Unwind = unsafe extern "system" fn(
    *mut c_void, *mut c_void, *mut EXCEPTION_RECORD, *mut c_void, *mut c_void, *mut c_void,
);

const CONTINUE_SEARCH: i32 = 1;
const RUST_PANIC: u32 = 0xe042_4c5a;
const UNWIND_FLAGS: u32 = 0x66; // UNWINDING | EXIT_UNWIND | TARGET_UNWIND | COLLIDED_UNWIND

fn ours(code: u32, flags: u32, count: u32) -> bool {
    code == RUST_PANIC && flags & UNWIND_FLAGS == 0 && count == 2
}

// An explicit Continue permits Resume to pass through the cleanup frame.
// Missing coverage in a protected frame is a forbidden unwind.
fn landing(rows: &[[u32; 4]], pc: usize, base: usize, unwound: bool) -> Option<u32> {
    let pc = if unwound { pc.checked_sub(4)? } else { pc };
    let rva = pc.checked_sub(base)?;
    for &[start, len, target, action] in rows {
        if rva >= start as usize && rva - (start as usize) < len as usize {
            return match action {
                0 if target == 0 => Some(0),
                1..=3 if target != 0 => Some(target),
                _ => None,
            };
        }
    }
    None
}

/// SAFETY: entered by Windows through our tail thunk with live SEH records
/// and the exact ntdll function pointer resolved at thunk construction.
unsafe extern "system-unwind" fn dispatch(
    exception: *mut EXCEPTION_RECORD,
    frame: *mut c_void,
    _context: *mut c_void,
    dispatcher: *const Dispatcher,
    cookie: usize,
    unwind: Unwind,
) -> i32 {
    // SAFETY: only read the two exception arguments after checking the count.
    // Foreign exceptions and second-pass unwind callbacks continue searching.
    let flags = unsafe { (*exception).ExceptionFlags };
    let matches = unsafe {
        ours((*exception).ExceptionCode as u32, flags, (*exception).NumberParameters)
            && (*exception).ExceptionInformation[0] == cookie
    };
    if !matches {
        return CONTINUE_SEARCH;
    }
    // SAFETY: this is our two-word record. Only the guest catch code takes
    // ownership of the payload. The resident handler never dereferences it.
    let payload = unsafe { (*exception).ExceptionInformation[1] as *mut c_void };
    if payload.is_null() || flags & 1 == 0 {
        std::process::abort();
    }
    // SAFETY: the OS passed the pinned run-view HandlerData immediately
    // following the handler RVA. Arm64Handler writes a count and exactly
    // that many checked [start, length, landing, action] rows per fragment.
    let d = unsafe { &*dispatcher };
    let rows = unsafe {
        core::slice::from_raw_parts(d.handler_data.add(1).cast::<[u32; 4]>(), *d.handler_data as usize)
    };
    let target = match landing(rows, d.control_pc, d.image_base, d.control_pc_is_unwound != 0) {
        Some(0) => return CONTINUE_SEARCH,
        Some(rva) => d.image_base.wrapping_add(rva as usize),
        None => std::process::abort(),
    };
    // SAFETY: the landing RVA lies in the registered generation. Windows
    // restores that frame and passes payload in x0. Use its scratch context.
    unsafe {
        unwind(frame, target as *mut c_void, exception, payload, d.context_record, d.history_table);
    }
    std::process::abort()
}

#[cfg(test)]
#[test]
fn arm64_guest_dispatch_skips_unwind_and_preserves_resume() {
    assert!(!ours(0xe06d_7363, 1, 2));
    assert!(!ours(RUST_PANIC, 1, 1));
    for flag in [2, 4, 0x20, 0x40] {
        assert!(!ours(RUST_PANIC, 1 | flag, 2));
    }
    let rows = [[16, 4, 80, 1], [20, 4, 0, 0]];
    assert_eq!(landing(&rows, 4116, 4096, true), Some(80));
    assert_eq!(landing(&rows, 4116, 4096, false), Some(0));
    assert_eq!(landing(&rows, 4120, 4096, false), None);
}
