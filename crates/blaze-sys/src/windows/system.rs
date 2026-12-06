//! The loader and the machine: `Win32::System::LibraryLoader` (a module's base and its
//! exports), `Win32::System::SystemInformation` (the page size and allocation granularity) and
//! `Win32::System::ProcessStatus` (a process's modules), declared from the Win32 API reference
//! (libloaderapi.h, sysinfoapi.h, psapi.h) as windows-sys 0.61.2 has them.

use super::foundation::{FARPROC, FILETIME, HMODULE};
use super::{Bool, Handle, PCSTR, PCWSTR, WinError};

// ---- Win32::System::SystemInformation --------------------------------------------------------

/// `PROCESSOR_ARCHITECTURE` (winnt.h): `SYSTEM_INFO::wProcessorArchitecture`.
///
/// replaces windows_sys::Win32::System::SystemInformation::PROCESSOR_ARCHITECTURE
pub type PROCESSOR_ARCHITECTURE = u16;

/// `SYSTEM_INFO` (sysinfoapi.h): the machine as `GetSystemInfo` describes it.
///
/// replaces windows_sys::Win32::System::SystemInformation::SYSTEM_INFO
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SYSTEM_INFO {
    pub Anonymous: SYSTEM_INFO_0,
    pub dwPageSize: u32,
    pub lpMinimumApplicationAddress: *mut core::ffi::c_void,
    pub lpMaximumApplicationAddress: *mut core::ffi::c_void,
    pub dwActiveProcessorMask: usize,
    pub dwNumberOfProcessors: u32,
    pub dwProcessorType: u32,
    pub dwAllocationGranularity: u32,
    pub wProcessorLevel: u16,
    pub wProcessorRevision: u16,
}

impl Default for SYSTEM_INFO {
    fn default() -> Self {
        SYSTEM_INFO {
            Anonymous: SYSTEM_INFO_0::default(),
            dwPageSize: 0,
            lpMinimumApplicationAddress: core::ptr::null_mut(),
            lpMaximumApplicationAddress: core::ptr::null_mut(),
            dwActiveProcessorMask: 0,
            dwNumberOfProcessors: 0,
            dwProcessorType: 0,
            dwAllocationGranularity: 0,
            wProcessorLevel: 0,
            wProcessorRevision: 0,
        }
    }
}

/// `SYSTEM_INFO`'s unnamed union (sysinfoapi.h): the OEM ID, or the architecture.
///
/// replaces windows_sys::Win32::System::SystemInformation::SYSTEM_INFO_0
#[derive(Clone, Copy)]
#[repr(C)]
pub union SYSTEM_INFO_0 {
    pub dwOemId: u32,
    pub Anonymous: SYSTEM_INFO_0_0,
}

impl Default for SYSTEM_INFO_0 {
    fn default() -> Self {
        // `dwOemId` is as wide as the union, so all of it is 0.
        SYSTEM_INFO_0 { dwOemId: 0 }
    }
}

/// `SYSTEM_INFO`'s architecture half (sysinfoapi.h).
///
/// replaces windows_sys::Win32::System::SystemInformation::SYSTEM_INFO_0_0
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct SYSTEM_INFO_0_0 {
    pub wProcessorArchitecture: PROCESSOR_ARCHITECTURE,
    pub wReserved: u16,
}

// sysinfoapi.h, x86-64 and arm64 Windows (LLP64, 8-byte pointers and `DWORD_PTR`): identical.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const _: () = {
    use core::mem::offset_of;
    assert!(size_of::<SYSTEM_INFO_0_0>() == 4 && align_of::<SYSTEM_INFO_0_0>() == 2);
    assert!(size_of::<SYSTEM_INFO_0>() == 4 && align_of::<SYSTEM_INFO_0>() == 4);
    assert!(size_of::<SYSTEM_INFO>() == 48 && align_of::<SYSTEM_INFO>() == 8);
    assert!(offset_of!(SYSTEM_INFO, Anonymous) == 0);
    assert!(offset_of!(SYSTEM_INFO, dwPageSize) == 4);
    assert!(offset_of!(SYSTEM_INFO, lpMinimumApplicationAddress) == 8);
    assert!(offset_of!(SYSTEM_INFO, lpMaximumApplicationAddress) == 16);
    assert!(offset_of!(SYSTEM_INFO, dwActiveProcessorMask) == 24);
    assert!(offset_of!(SYSTEM_INFO, dwNumberOfProcessors) == 32);
    assert!(offset_of!(SYSTEM_INFO, dwProcessorType) == 36);
    assert!(offset_of!(SYSTEM_INFO, dwAllocationGranularity) == 40);
    assert!(offset_of!(SYSTEM_INFO, wProcessorLevel) == 44);
    assert!(offset_of!(SYSTEM_INFO, wProcessorRevision) == 46);
};

// ---- Functions -------------------------------------------------------------------------------

#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `GetSystemInfo` (sysinfoapi.h): fills `lpsysteminfo`; it cannot fail.
    ///
    /// replaces windows_sys::Win32::System::SystemInformation::GetSystemInfo
    pub fn GetSystemInfo(lpsysteminfo: *mut SYSTEM_INFO);

    /// `GetModuleHandleW` (libloaderapi.h): the base of a loaded module, the executable's for a
    /// null name; null when no such module is loaded. Takes no reference to it.
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::GetModuleHandleW
    pub fn GetModuleHandleW(lpmodulename: PCWSTR) -> HMODULE;

    /// `LoadLibraryW` (libloaderapi.h): maps a DLL module into the calling process and increments
    /// its reference count; returns null on failure (`GetLastError`).
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::LoadLibraryW
    pub fn LoadLibraryW(lplibfilename: PCWSTR) -> HMODULE;

    /// `FreeLibrary` (libloaderapi.h): decrements the reference count of a module loaded via
    /// `LoadLibraryW`, unmapping it when the count reaches zero.
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::FreeLibrary
    pub fn FreeLibrary(hlibmodule: HMODULE) -> Bool;

    /// `GetProcAddress` (libloaderapi.h): the export `lpprocname` of `hmodule`, forwarders
    /// followed; `None` when it exports no such name.
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::GetProcAddress
    pub fn GetProcAddress(hmodule: HMODULE, lpprocname: PCSTR) -> FARPROC;

    /// `K32EnumProcessModules` (psapi.h; psapi's `EnumProcessModules`, which kernel32 exports
    /// under this name): the process's modules in load order, the executable first, into `cb`
    /// bytes at `lphmodule`; the bytes all of them need into `lpcbneeded`.
    ///
    /// replaces windows_sys::Win32::System::ProcessStatus::K32EnumProcessModules (and the local
    /// declaration in library/blaze_inproc_rt/src/sys/windows.rs)
    pub fn K32EnumProcessModules(
        hprocess: Handle,
        lphmodule: *mut HMODULE,
        cb: u32,
        lpcbneeded: *mut u32,
    ) -> Bool;

    /// `QueryPerformanceCounter` (profileapi.h): high-resolution monotonic timestamp counter.
    /// replaces windows_sys::Win32::System::Performance::QueryPerformanceCounter
    pub fn QueryPerformanceCounter(lpperformancecount: *mut i64) -> Bool;

    /// `QueryPerformanceFrequency` (profileapi.h): ticks per second of `QueryPerformanceCounter`.
    /// replaces windows_sys::Win32::System::Performance::QueryPerformanceFrequency
    pub fn QueryPerformanceFrequency(lpfrequency: *mut i64) -> Bool;

    /// `GetSystemTimePreciseAsFileTime` (sysinfoapi.h): high-resolution UTC wall time in 100 ns ticks.
    /// replaces windows_sys::Win32::System::SystemInformation::GetSystemTimePreciseAsFileTime
    pub fn GetSystemTimePreciseAsFileTime(lpsystemtimeasfiletime: *mut FILETIME);

    /// `IsProcessorFeaturePresent` (processthreadsapi.h): nonzero if processor feature `PF_*` is supported.
    /// replaces windows_sys::Win32::System::Threading::IsProcessorFeaturePresent
    pub fn IsProcessorFeaturePresent(processorfeature: u32) -> Bool;

    /// `GetCommandLineW` (processenv.h): NUL-terminated UTF-16 command line of the current process.
    /// replaces windows_sys::Win32::System::Environment::GetCommandLineW
    pub fn GetCommandLineW() -> PCWSTR;

    /// `GetEnvironmentStringsW` (processenv.h): double-NUL-terminated UTF-16 environment block;
    /// release with [`FreeEnvironmentStringsW`].
    /// replaces windows_sys::Win32::System::Environment::GetEnvironmentStringsW
    pub fn GetEnvironmentStringsW() -> *mut u16;

    /// `FreeEnvironmentStringsW` (processenv.h): frees a block returned by [`GetEnvironmentStringsW`].
    /// replaces windows_sys::Win32::System::Environment::FreeEnvironmentStringsW
    pub fn FreeEnvironmentStringsW(penv: *mut u16) -> Bool;
}

/// `PF_ARM_V8_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8-A base instructions.
pub const PF_ARM_V8_INSTRUCTIONS_AVAILABLE: u32 = 29;
/// `PF_ARM_V8_CRYPTO_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8 AES/PMULL/SHA1/SHA256 crypto.
pub const PF_ARM_V8_CRYPTO_INSTRUCTIONS_AVAILABLE: u32 = 30;
/// `PF_ARM_V8_CRC32_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8 CRC32 instructions.
pub const PF_ARM_V8_CRC32_INSTRUCTIONS_AVAILABLE: u32 = 31;
/// `PF_ARM_V81_ATOMIC_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8.1 LSE atomics.
pub const PF_ARM_V81_ATOMIC_INSTRUCTIONS_AVAILABLE: u32 = 34;
/// `PF_ARM_SVE_INSTRUCTIONS_AVAILABLE` (winnt.h): ARM SVE instructions.
pub const PF_ARM_SVE_INSTRUCTIONS_AVAILABLE: u32 = 46;
/// `PF_ARM_SVE2_INSTRUCTIONS_AVAILABLE` (winnt.h): ARM SVE2 instructions.
pub const PF_ARM_SVE2_INSTRUCTIONS_AVAILABLE: u32 = 47;
/// `PF_ARM_SHA3_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8.2 SHA3 instructions.
pub const PF_ARM_SHA3_INSTRUCTIONS_AVAILABLE: u32 = 64;
/// `PF_ARM_SHA512_INSTRUCTIONS_AVAILABLE` (winnt.h): ARMv8.2 SHA512 instructions.
pub const PF_ARM_SHA512_INSTRUCTIONS_AVAILABLE: u32 = 65;

/// `IsProcessorFeaturePresent`: returns `true` when Windows reports feature `pf_code` present.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn is_processor_feature_present(pf_code: u32) -> bool {
    // SAFETY: `IsProcessorFeaturePresent` takes a plain feature index and reads kernel shared data.
    unsafe { IsProcessorFeaturePresent(pf_code) }.is_true()
}

// ---- Typed wrappers --------------------------------------------------------------------------

/// `GetSystemInfo`: the machine's page size, allocation granularity, processors.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_system_info() -> SYSTEM_INFO {
    let mut info = SYSTEM_INFO::default();
    // SAFETY: the call only writes the `SYSTEM_INFO` it is given, which is live for the call,
    // and keeps no pointer to it.
    unsafe { GetSystemInfo(&raw mut info) };
    info
}

/// `LoadLibraryW`: loads a DLL from a NUL-terminated UTF-16 path.
///
/// # Safety
///
/// Loading a native DLL executes its `DllMain` inside the calling process; callers must verify
/// the target file before calling.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn load_library_w(path_wide_nul: &[u16]) -> Result<HMODULE, WinError> {
    if !matches!(path_wide_nul.last(), Some(&0)) {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    // SAFETY: `path_wide_nul` is NUL-terminated and live for the duration of `LoadLibraryW`;
    // the caller guarantees the DLL image has been verified.
    let module = unsafe { LoadLibraryW(path_wide_nul.as_ptr()) };
    if module.is_null() {
        return Err(WinError::last());
    }
    Ok(module)
}

/// `FreeLibrary`: releases one reference to a loaded `HMODULE`.
///
/// # Safety
///
/// `module` must be a live handle returned by [`load_library_w`] with no remaining live references
/// or code pointers into the module once its reference count reaches zero.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn free_library(module: HMODULE) -> Result<(), WinError> {
    // SAFETY: guaranteed by caller.
    if unsafe { FreeLibrary(module) }.is_true() {
        Ok(())
    } else {
        Err(WinError::last())
    }
}

/// `QueryPerformanceCounter`: current monotonic counter ticks.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn query_performance_counter() -> Result<i64, WinError> {
    let mut ticks = 0i64;
    // SAFETY: `ticks` is a live `i64` written by `QueryPerformanceCounter`.
    unsafe { QueryPerformanceCounter(&raw mut ticks) }.ok()?;
    Ok(ticks)
}

/// `QueryPerformanceFrequency`: monotonic counter ticks per second (constant after boot).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn query_performance_frequency() -> Result<i64, WinError> {
    let mut freq = 0i64;
    // SAFETY: `freq` is a live `i64` written by `QueryPerformanceFrequency`.
    unsafe { QueryPerformanceFrequency(&raw mut freq) }.ok()?;
    Ok(freq)
}

/// Monotonic clock reading in nanoseconds derived from `QueryPerformanceCounter` /
/// `QueryPerformanceFrequency` using overflow-safe `u128` arithmetic.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn monotonic_nanos() -> Result<u64, WinError> {
    let ticks = query_performance_counter()?;
    let freq = query_performance_frequency()?;
    if ticks < 0 || freq <= 0 {
        return Err(WinError(super::foundation::ERROR_INVALID_FUNCTION));
    }
    let nanos = (ticks as u128).saturating_mul(1_000_000_000u128) / (freq as u128);
    Ok(nanos as u64)
}

/// `GetSystemTimePreciseAsFileTime`: high-precision UTC wall clock in 100 ns intervals since
/// 1601-01-01.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn system_time_precise() -> FILETIME {
    let mut ft = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    // SAFETY: `ft` is a live `FILETIME` written by `GetSystemTimePreciseAsFileTime`.
    unsafe { GetSystemTimePreciseAsFileTime(&raw mut ft) };
    ft
}

/// Resolves an exported symbol across the current process's loaded modules in load order
/// (`K32EnumProcessModules` + `GetProcAddress`), returning its address or `None`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn find_process_symbol(name: &core::ffi::CStr) -> Option<usize> {
    const { assert!(size_of::<usize>() >= size_of::<u32>(), "Windows targets are >= 32-bit"); }
    let mut modules: [HMODULE; 256] = [core::ptr::null_mut(); 256];
    let mut needed: u32 = 0;
    let [b0, b1, b2, b3, ..] = size_of_val(&modules).to_le_bytes();
    let buf_bytes = u32::from_le_bytes([b0, b1, b2, b3]);
    // SAFETY: `Handle::INVALID` is the current-process pseudo-handle; `modules` has `buf_bytes`
    // writable bytes and `needed` is a live output `u32`.
    let ok = unsafe {
        K32EnumProcessModules(Handle::INVALID, modules.as_mut_ptr(), buf_bytes, &raw mut needed)
    };
    if !ok.is_true() {
        return None;
    }
    let [n0, n1, n2, n3] = needed.to_le_bytes();
    let needed_usize = (usize::from(u16::from_le_bytes([n2, n3])) << 16)
        | usize::from(u16::from_le_bytes([n0, n1]));
    let count = (needed_usize / size_of::<HMODULE>()).min(modules.len());
    for &module in modules.iter().take(count) {
        // SAFETY: `module` is a live loaded `HMODULE` returned by `K32EnumProcessModules` and
        // `name` is a valid NUL-terminated C string.
        if let Some(proc_fn) = unsafe { GetProcAddress(module, name.as_ptr().cast::<u8>()) } {
            let ptr: *const () = proc_fn as *const ();
            return Some(ptr.addr());
        }
    }
    None
}
