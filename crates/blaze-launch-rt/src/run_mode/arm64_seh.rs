//! Resident dispatcher for the pinned Windows ARM64 Rust panic ABI in
//! library/std/src/sys/personality/blaze_windows.rs. A lazy guest personality
//! can itself need the parent or allocate. Never enter it during SEH dispatch.

use core::ffi::c_void;

use blaze_sys::windows::diagnostics::EXCEPTION_RECORD;

use super::{Bind, Dlsym, Memory, RunModeError};

/// A raw test has no guest `lang_start`. Catch at the guest boundary using
/// the same immutable personality cookie as the test's own cleanup frames.
/// The launcher may be abort-only and must never consume the guest payload.
pub(super) fn test_entry(
    memory: &mut impl Memory,
    entry: blaze_run::SlotId,
    cookie: u64,
    unit: bool,
    alloc: blaze_own::Alloc<'_>,
) -> Result<u64, RunModeError> {
    use blaze_code::a64::{self, Reg};
    use blaze_code::unwind::{Action, Frame, Row};
    use blaze_tier::record::{Emitted, encoded, seal};
    use super::{At, CodeSymbol, RecordId, Step, prepare_placing, read_executable_record};

    // The test thunk sees argc/argv in x0/x1 for a report shim. A unit
    // entry ignores them. Keep every possible i32 distinct from the catch.
    let mut body = Emitted::new_in(alloc);
    let target = a64::mov_u64_fixed(Reg::new(16), memory.thunk(entry));
    for word in [
        a64::STP_FP_LR, a64::MOV_FP_SP,
        target[0], target[1], target[2], target[3],
        a64::BLR_X16,
        if unit { a64::movz_w(Reg::new(0), 0, 0) } else { 0x2a00_03e0 }, // mov w0, w0
        0x1400_0002, // b epilogue
        a64::movz(Reg::new(0), 1, 2), // catch: mov x0, #1 << 32
        a64::mov_sp(Reg::SP, Reg::FP), a64::LDP_FP_LR, a64::RET,
    ] {
        with alloc = alloc { body.code.extend_from_slice(&word.to_le_bytes()); }
    }
    let row = Row { start: 24, len: 4, landing: 36, action: Action::Catch };
    body.unwind_frame = Some(Frame::PLAIN);
    with alloc = alloc {
        body.unwind.push(row);
        body.pads.push(row.pad());
    }
    let sealed = seal(body).map_err(|_| RunModeError::NotBuilt { what: "Windows test entry record" })?;
    let bytes = encoded(&sealed, alloc);
    let record = RecordId(blaze_blake3::hash(bytes.as_slice()));
    let view = read_executable_record(bytes.as_slice(), memory.execution_arch())
        .map_err(|why| RunModeError::Decode { record, why })?;
    let unwind = view.unwind().map_err(|why| RunModeError::Unwind { record, why })?;
    let at = At { code: memory.reserve(view.code().len(), 16)?, relro: memory.reserve(0, 8)? };
    let name = CodeSymbol::of_name("blaze_windows_test_entry");
    let mut table = super::guard(blaze_own::cap::Vec::new(), alloc);
    let placing = prepare_placing(memory, entry, record, name, view, &unwind, at, view.code(), &[], Some(cookie), &mut table)?;
    if placing.arm64.is_none() {
        return Err(RunModeError::NotBuilt { what: "Windows test entry SEH table" });
    }
    // The wrapper has no slot of its own. Never store it over the test's
    // lazy entry word, which must continue to point to the guest body.
    memory.carry(Step::Copy, &placing)?;
    memory.carry(Step::Flush, &placing)?;
    memory.carry(Step::Register, &placing)?;
    Ok(at.code)
}

/// SAFETY: `address` is the registered wrapper returned by `test_entry`.
/// Its argc/argv are the process-lifetime arguments of this guest.
pub(super) unsafe fn call_test(
    address: u64, argc: core::ffi::c_int, argv: *const *const core::ffi::c_char,
) -> super::EntryExit {
    // SAFETY: only the wrapper above has this private tagged-result ABI.
    let entry: extern "C" fn(i32, *const *const core::ffi::c_char) -> u64 =
        unsafe { core::mem::transmute(address) };
    let value = entry(argc, argv);
    if value == 1 << 32 { super::EntryExit::Unwound } else { super::EntryExit::Returned(value as i32) }
}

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
