//! A placed function's unwind entry: its record's call frame information made a CIE and an
//! FDE at the function's address, and told to the system's unwinder.
//!
//! The bytes are `.eh_frame`'s, with every address absolute (`DW_EH_PE_absptr`): the
//! function, its length, its language-specific data area and its personality routine, which
//! is the routine's entry thunk, so it too is compiled when the unwinder first calls it. A
//! panic then unwinds through code the launcher placed as through linked code, a lazily
//! bound body and a replaced one alike: an entry is registered before a word names its body
//! and taken back only when the body is freed, which is after no thread can be in it.
//!
//! How the unwinder is told (`__register_frame`, `__deregister_frame`): Apple's libunwind
//! takes the address of one FDE; libgcc's and LLVM's on ELF take a run of entries that a
//! zero length ends. Both symbols are in the library the launcher is linked against
//! (libSystem; libgcc_s), and `tests::every_macos_symbol_resolves` looks them up.

use blaze_launch::record::Unwind;

// SAFETY: libSystem and libgcc_s expose both frame hooks with this C ABI.
unsafe extern "C" {
    fn __register_frame(entry: *const u8);
    fn __deregister_frame(entry: *const u8);
}

/// Clears `out` and writes the entry of a function at `start`, `len` bytes long
/// (`blaze_launch::frame::write_entry`, where the bytes are made and their layout is said). Gives
/// the FDE's offset in `out`.
pub fn entry(
    unwind: &Unwind<'_>,
    start: u64,
    len: u64,
    personality: Option<u64>,
    lsda: Option<u64>,
    out: &mut impl blaze_launch::sink::Bytes,
) -> Result<usize, blaze_launch::frame::FrameError> {
    blaze_launch::frame::write_entry(unwind, start, len, personality, lsda, out).map(|made| made.fde)
}

/// What [`register`] takes of an entry at `at` whose FDE is `fde` bytes in.
fn handle(at: usize, fde: usize) -> *const u8 {
    // Apple's libunwind is told of one FDE; the ELF unwinders of a run of entries.
    let base = core::ptr::with_exposed_provenance::<u8>(at);
    #[cfg(target_os = "macos")]
    {
        // The registration contract places the FDE inside this live allocation.
        base.wrapping_add(fde)
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = fde;
        base
    }
}

/// Tells the unwinder of the entry at address `at` ([`entry`]'s bytes, copied there), whose
/// FDE is `fde` bytes in.
///
/// # Safety
///
/// `at` is the address of the bytes [`entry`] wrote, in memory that stays as it is until
/// [`deregister`] is called for the same entry; the function it describes is placed at the
/// address the entry says.
// SAFETY: Supply a previously unregistered, aligned, readable entry with exposed
// provenance and the exact FDE offset. Its CFI, personality and LSDA must match
// the live code and remain valid through deregistration.
pub unsafe fn register(at: usize, fde: usize) {
    // SAFETY: the caller's contract: a whole, ended run of entries that outlives its
    // registration.
    unsafe { __register_frame(handle(at, fde)) }
}

/// Takes back what [`register`] told.
///
/// # Safety
///
/// `at` and `fde` are those of an entry [`register`] was called with, once, and no thread
/// is, or will be, in the function it describes.
// SAFETY: Use the original registration addresses exactly once, while still
// mapped and after all executions and stack walks have finished.
pub unsafe fn deregister(at: usize, fde: usize) {
    // SAFETY: the caller's contract: registered, and deregistered once.
    unsafe { __deregister_frame(handle(at, fde)) }
}

#[cfg(test)]
pub(crate) fn code_area() -> blaze_own::LinearGuard<crate::sys::Code, fn(crate::sys::Code)> {
    use crate::sys::Code;
    fn release(area: Code) {
        // SAFETY: all test calls have returned or unwound and the later-declared run guards
        // have deregistered the entries before this mapping is released.
        unsafe { area.release() };
    }
    let page = crate::sys::page().expect("page size");
    blaze_own::LinearGuard::new(Code::map(page).expect("a code area"), release)
}
