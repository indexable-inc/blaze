//! Blaze Windows ARM64 SEH. Windows unwinds to one landing pad at a time.
//! A cleanup's Resume raises the same payload from a Continue site, so search
//! passes through the frame that just ran the cleanup.

const RUST_PANIC: u32 = 0xe042_4c5a;
// UNWINDING | EXIT_UNWIND | TARGET_UNWIND | COLLIDED_UNWIND in winnt.h.
const UNWIND_FLAGS: u32 = 0x66;

fn dispatches(code: u32, flags: u32, count: u32) -> bool {
    code == RUST_PANIC && flags & UNWIND_FLAGS == 0 && count == 2
}

// Each entry is [start RVA, length, landing RVA, Action::code()]. A zero
// landing continues the search. A gap forbids unwinding (e.g. a second panic
// escaping a destructor in cleanup code). An unwound PC is a return address.
fn landing(rows: &[[u32; 4]], base: usize, pc: usize, unwound: bool) -> Option<u32> {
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

#[cfg(not(test))]
mod runtime {
    use core::ffi::c_void;

    use crate::sys::pal::c;

    // The V1 symbol name also identifies this dispatch ABI to the launcher.
    // A guest function pointer is its immutable entry thunk. The handler
    // compares that address as data and never calls into lazy guest code.
    #[rustc_std_internal_symbol]
    fn __blaze_seh_cookie_v1() -> usize {
        rust_eh_personality as *const () as usize
    }

    // Prefix of the Windows SDK's ARM64 DISPATCHER_CONTEXT through
    // ControlPcIsUnwound. All addresses are native pointers, unlike the RVAs
    // in the handler data. Windows owns both the structure and the context.
    #[repr(C)]
    struct DispatcherContext {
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

    #[link(name = "ntdll.dll", kind = "raw-dylib", modifiers = "+verbatim")]
    unsafe extern "system" {
        fn RtlUnwindEx(
            target_frame: *mut c_void,
            target_ip: *mut c_void,
            exception: *mut c::EXCEPTION_RECORD,
            return_value: *mut c_void,
            context: *mut c_void,
            history: *mut c_void,
        );
    }

    // The system-unwind ABI avoids attaching a recursive Terminate landing
    // pad to the personality itself. No heap ownership or panicking callbacks
    // are allowed while dispatching, including in the helper functions.
    #[lang = "eh_personality"]
    unsafe extern "system-unwind" fn rust_eh_personality(
        exception: *mut c::EXCEPTION_RECORD,
        frame: *mut c_void,
        _context: *mut c_void,
        dispatcher: *const DispatcherContext,
    ) -> c::EXCEPTION_DISPOSITION {
        // SAFETY: the OS supplies live records for the duration of dispatch.
        let flags = unsafe { (*exception).ExceptionFlags };
        // Do not read exception arguments until their count is known.
        let ours = unsafe {
            super::dispatches((*exception).ExceptionCode, flags, (*exception).NumberParameters)
                && (*exception).ExceptionInformation[0] == __blaze_seh_cookie_v1()
        };
        if !ours {
            // In particular, never initiate a second unwind on RtlUnwindEx's
            // callback. This is the handler disposition, not a filter result.
            return c::ExceptionContinueSearch;
        }
        // SAFETY: this is our two-argument exception. Only the catch code
        // dereferences the heap pointer supplied by the panic runtime.
        let payload = unsafe { (*exception).ExceptionInformation[1] as *mut c_void };
        if payload.is_null() || flags & 1 == 0 {
            core::intrinsics::abort_immediate();
        }
        // SAFETY: the handler is attached only to Blaze's verified .xdata.
        // Each fragment carries a u32 count followed by that many aligned
        // four-word rows, all within the mapped read-only image section.
        let dispatch = unsafe { &*dispatcher };
        let table = dispatch.handler_data;
        let rows = unsafe {
            core::slice::from_raw_parts(table.add(1).cast::<[u32; 4]>(), *table as usize)
        };
        let target = match super::landing(
            rows,
            dispatch.image_base,
            dispatch.control_pc,
            dispatch.control_pc_is_unwound != 0,
        ) {
            Some(0) => return c::ExceptionContinueSearch,
            Some(rva) => rva,
            None => core::intrinsics::abort_immediate(),
        };
        // SAFETY: the PE verifier checked the landing RVA in this function.
        // Target the establisher frame reported by SEH. RtlUnwindEx restores
        // its nonvolatiles and places the exception pointer in x0. Its scratch
        // context is the dispatcher's, not the original fault context.
        unsafe {
            RtlUnwindEx(
                frame,
                dispatch.image_base.wrapping_add(target as usize) as *mut c_void,
                exception,
                payload,
                dispatch.context_record,
                dispatch.history_table,
            );
        }
        core::intrinsics::abort_immediate()
    }
}

#[cfg(test)]
#[test]
fn seh_search_ignores_foreign_and_unwind_callbacks() {
    assert!(dispatches(RUST_PANIC, 1, 2));
    assert!(!dispatches(0xe06d_7363, 1, 2));
    assert!(!dispatches(RUST_PANIC, 1, 1));
    for flag in [2, 4, 0x20, 0x40] {
        assert!(!dispatches(RUST_PANIC, 1 | flag, 2));
    }
}

#[cfg(test)]
#[test]
fn seh_call_sites_distinguish_resume_from_cleanup_gaps() {
    let rows = [[16, 4, 100, 1], [20, 4, 104, 2], [24, 4, 108, 3], [32, 4, 0, 0]];
    assert_eq!(landing(&rows, 4096, 4116, true), Some(100));
    assert_eq!(landing(&rows, 4096, 4116, false), Some(104));
    assert_eq!(landing(&rows, 4096, 4124, true), Some(108));
    assert_eq!(landing(&rows, 4096, 4128, true), None);
    assert_eq!(landing(&rows, 4096, 4132, true), Some(0));
    assert_eq!(landing(&[], 4096, 4132, true), None);
    assert_eq!(landing(&rows, 4096, 0, true), None);
    assert_eq!(landing(&[[16, 4, 0, 1]], 4096, 4116, true), None);
}
