//! The loader and the machine: `Win32::System::LibraryLoader` (a module's base and its
//! exports), `Win32::System::SystemInformation` (the page size and allocation granularity) and
//! `Win32::System::ProcessStatus` (a process's modules), declared from the Win32 API reference
//! (libloaderapi.h, sysinfoapi.h, psapi.h) as windows-sys 0.61.2 has them.

use core::mem::{align_of, size_of, size_of_val};

use super::foundation::{FARPROC, FILETIME, HMODULE};
use super::{Bool, Handle, PCSTR, PCWSTR, PWSTR, WinError};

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
    assert!(size_of::<SYSTEM_INFO_0_0>() == 4 && align_of::<SYSTEM_INFO_0_0>() == 2);
    assert!(size_of::<SYSTEM_INFO_0>() == 4 && align_of::<SYSTEM_INFO_0>() == 4);
    assert!(size_of::<SYSTEM_INFO>() == 48 && align_of::<SYSTEM_INFO>() == 8);
    assert!(core::mem::offset_of!(SYSTEM_INFO, Anonymous) == 0);
    assert!(core::mem::offset_of!(SYSTEM_INFO, dwPageSize) == 4);
    assert!(core::mem::offset_of!(SYSTEM_INFO, lpMinimumApplicationAddress) == 8);
    assert!(core::mem::offset_of!(SYSTEM_INFO, lpMaximumApplicationAddress) == 16);
    assert!(core::mem::offset_of!(SYSTEM_INFO, dwActiveProcessorMask) == 24);
    assert!(core::mem::offset_of!(SYSTEM_INFO, dwNumberOfProcessors) == 32);
    assert!(core::mem::offset_of!(SYSTEM_INFO, dwProcessorType) == 36);
    assert!(core::mem::offset_of!(SYSTEM_INFO, dwAllocationGranularity) == 40);
    assert!(core::mem::offset_of!(SYSTEM_INFO, wProcessorLevel) == 44);
    assert!(core::mem::offset_of!(SYSTEM_INFO, wProcessorRevision) == 46);
};

/// Restrict the library and dependency search to the Windows system directory.
/// replaces windows_sys::Win32::System::LibraryLoader::LOAD_LIBRARY_SEARCH_SYSTEM32
pub const LOAD_LIBRARY_SEARCH_SYSTEM32: u32 = 0x0000_0800;

// ---- Functions -------------------------------------------------------------------------------

// SAFETY: kernel32 system ABI with pointer-sized module handles, DWORD capacities,
// 64-bit LARGE_INTEGER counters and the checked SYSTEM_INFO layout above.
#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `GetSystemInfo` (sysinfoapi.h): fills `lpsysteminfo`; it cannot fail.
    ///
    /// replaces windows_sys::Win32::System::SystemInformation::GetSystemInfo
    pub fn GetSystemInfo(lpsysteminfo: *mut SYSTEM_INFO);

    /// System directory length excluding NUL, required capacity on truncation, or zero on failure.
    /// replaces windows_sys::Win32::System::SystemInformation::GetSystemDirectoryW
    pub fn GetSystemDirectoryW(lpbuffer: PWSTR, size: u32) -> u32;

    /// `GetModuleHandleW` (libloaderapi.h): the base of a loaded module, the executable's for a
    /// null name; null when no such module is loaded. Takes no reference to it.
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::GetModuleHandleW
    pub fn GetModuleHandleW(lpmodulename: PCWSTR) -> HMODULE;

    /// With GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, acquire a reference by image address.
    fn GetModuleHandleExW(flags: u32, address: PCWSTR, module: *mut HMODULE) -> Bool;

    /// `GetModuleFileNameW` (libloaderapi.h): retrieves the fully qualified path for the file
    /// that contains `hmodule` (null for the current process's executable) into `lpfilename`
    /// (`nsize` UTF-16 code units). Returns the length written excluding the terminating NUL,
    /// `0` on failure, or `nsize` (with `ERROR_INSUFFICIENT_BUFFER`) on truncation.
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::GetModuleFileNameW
    pub fn GetModuleFileNameW(hmodule: HMODULE, lpfilename: PWSTR, nsize: u32) -> u32;

    /// `LoadLibraryW` (libloaderapi.h): maps a DLL module into the calling process and increments
    /// its reference count; returns null on failure (`GetLastError`).
    ///
    /// replaces windows_sys::Win32::System::LibraryLoader::LoadLibraryW
    pub fn LoadLibraryW(lplibfilename: PCWSTR) -> HMODULE;

    /// Load a library with explicit search flags. The reserved file handle must be null.
    /// replaces windows_sys::Win32::System::LibraryLoader::LoadLibraryExW
    pub fn LoadLibraryExW(lplibfilename: PCWSTR, hfile: Handle, dwflags: u32) -> HMODULE;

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
    #[blaze::noalloc(trusted = "the counter read writes one timestamp into caller-provided storage")]
    #[blaze::nopanic(trusted = "the counter read reports failure through BOOL without callbacks")]
    pub fn QueryPerformanceCounter(lpperformancecount: *mut i64) -> Bool;

    /// `QueryPerformanceFrequency` (profileapi.h): ticks per second of `QueryPerformanceCounter`.
    /// replaces windows_sys::Win32::System::Performance::QueryPerformanceFrequency
    #[blaze::noalloc(trusted = "the fixed counter frequency is copied into caller-provided storage")]
    #[blaze::nopanic(trusted = "the frequency query reports failure through BOOL without callbacks")]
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
    unsafe { GetSystemInfo(core::ptr::addr_of_mut!(info)) };
    info
}

/// `LoadLibraryW`: loads a DLL from a NUL-terminated UTF-16 path.
///
/// # Safety
///
/// The caller must ensure that executing the resolved DLL and its dependencies is safe,
/// including their initialization and teardown in this process.
pub unsafe fn load_library_w(path_wide_nul: &[u16]) -> Result<HMODULE, WinError> {
    let Some((&0, path)) = path_wide_nul.split_last() else {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    };
    if path.is_empty() || path.contains(&0) {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    // SAFETY: the borrowed path has exactly one final NUL and the caller trusts all loaded code.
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
/// or code pointers into the module once its reference count reaches zero. At that point,
/// DLL detach routines, including `DllMain`, can run arbitrary code before the call returns.
pub unsafe fn free_library(module: HMODULE) -> Result<(), WinError> {
    // SAFETY: caller transfers a live loader reference and excludes use after final unload.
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
    unsafe { QueryPerformanceCounter(core::ptr::addr_of_mut!(ticks)) }.ok()?;
    Ok(ticks)
}

/// `QueryPerformanceFrequency`: monotonic counter ticks per second (constant after boot).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn query_performance_frequency() -> Result<i64, WinError> {
    let mut freq = 0i64;
    // SAFETY: `freq` is a live `i64` written by `QueryPerformanceFrequency`.
    unsafe { QueryPerformanceFrequency(core::ptr::addr_of_mut!(freq)) }.ok()?;
    Ok(freq)
}

/// Monotonic clock reading in nanoseconds derived from `QueryPerformanceCounter` /
/// `QueryPerformanceFrequency` using overflow-safe `u128` arithmetic.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn monotonic_nanos() -> Result<u64, WinError> {
    let ticks = query_performance_counter()?;
    let freq = query_performance_frequency()?;
    let invalid = WinError(super::foundation::ERROR_INVALID_FUNCTION);
    if ticks < 0 || freq < 0 {
        return Err(invalid);
    }
    let nanos = u128::from(u64::from_ne_bytes(ticks.to_ne_bytes()))
        .saturating_mul(1_000_000_000u128)
        .checked_div(u128::from(u64::from_ne_bytes(freq.to_ne_bytes())))
        .ok_or(WinError(super::foundation::ERROR_INVALID_FUNCTION))?;
    let Ok(nanos) = u64::try_from(nanos) else {
        return Err(WinError(super::foundation::ERROR_INVALID_FUNCTION));
    };
    Ok(nanos)
}

/// `GetSystemTimePreciseAsFileTime`: high-precision UTC wall clock in 100 ns intervals since
/// 1601-01-01.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn system_time_precise() -> FILETIME {
    let mut ft = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    // SAFETY: `ft` is a live `FILETIME` written by `GetSystemTimePreciseAsFileTime`.
    unsafe { GetSystemTimePreciseAsFileTime(core::ptr::addr_of_mut!(ft)) };
    ft
}

/// Resolves an exported symbol across the current process's loaded modules in load order
/// (`K32EnumProcessModules` + `GetProcAddress`), returning its address or `None`. The address
/// remains valid for the process lifetime, including for forwarded exports.
/// Releasing the temporary reference can run a module's detach callbacks.
pub fn find_process_symbol(name: &core::ffi::CStr) -> Option<usize> {
    const GET_MODULE_HANDLE_EX_FLAG_PIN: u32 = 1;
    const GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS: u32 = 4;
    let mut modules: [HMODULE; 256] = [core::ptr::null_mut(); 256];
    let mut needed: u32 = 0;
    let buf_bytes = super::clamp_usize_to_u32(size_of_val(&modules));
    // SAFETY: `Handle::INVALID` is the current-process pseudo-handle; `modules` has `buf_bytes`
    // writable bytes and `needed` is a live output `u32`.
    let ok = unsafe {
        K32EnumProcessModules(Handle::INVALID, modules.as_mut_ptr(), buf_bytes, core::ptr::addr_of_mut!(needed))
    };
    if !ok.is_true() {
        return None;
    }
    let count = super::u32_to_usize(needed).checked_div(size_of::<HMODULE>())?;
    for &module in modules.get(..count.min(modules.len()))? {
        if module.is_null() {
            continue;
        }
        let mut held = core::ptr::null_mut();
        // SAFETY: FROM_ADDRESS treats the snapshot value as an address, never a string.
        // The loader checks membership and writes a counted reference into our local on success.
        let acquired = unsafe {
            GetModuleHandleExW(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, module.cast(), core::ptr::addr_of_mut!(held))
        };
        if !acquired.is_true() {
            continue;
        }
        // SAFETY: the counted reference keeps the module live and CStr supplies a final NUL.
        let proc = unsafe { GetProcAddress(held, name.as_ptr().cast()) };
        let address = proc.and_then(|f| {
            let ptr = f as *const ();
            let mut pinned = core::ptr::null_mut();
            // SAFETY: FROM_ADDRESS uses the address of the resolved function. A forwarder
            // may point into another DLL, so pin that image while we still hold the exporter.
            let ok = unsafe {
                GetModuleHandleExW(
                    GET_MODULE_HANDLE_EX_FLAG_PIN | GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS,
                    ptr.cast(),
                    core::ptr::addr_of_mut!(pinned),
                )
            };
            ok.is_true().then(|| ptr.expose_provenance())
        });
        // SAFETY: release only the temporary reference, leaving the process pin intact.
        if !unsafe { FreeLibrary(held) }.is_true() {
            return None;
        }
        if address.is_some() {
            return address;
        }
    }
    None
}

/// `GetModuleHandleW(NULL)`: returns the current process executable's mapped PE image base
/// address (`HMODULE` is the mapped image base on Windows).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_module_base() -> Result<*const u8, WinError> {
    // SAFETY: passing a null module name asks kernel32 for the current process's main
    // executable image base (`libloaderapi.h`); takes no reference and cannot invalidate memory.
    let module = unsafe { GetModuleHandleW(core::ptr::null()) };
    if module.is_null() {
        return Err(WinError::last());
    }
    Ok(module.cast::<u8>().cast_const())
}

/// `GetModuleFileNameW(NULL, ...)`: writes the current executable's full UTF-16 path into `buf`
/// and returns the number of UTF-16 code units written (excluding the terminating NUL).
///
/// Returns `Err(WinError(ERROR_INSUFFICIENT_BUFFER))` if `buf` is empty or the path was truncated.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_exe_path_utf16(buf: &mut [u16]) -> Result<usize, WinError> {
    if buf.is_empty() {
        return Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER));
    }
    let cap = super::clamp_usize_to_u32(buf.len());
    // SAFETY: `buf` has `cap` writable `u16` code units; null `hmodule` names the current
    // process's executable (`libloaderapi.h`).
    let len = unsafe { GetModuleFileNameW(core::ptr::null_mut(), buf.as_mut_ptr(), cap) };
    if len == 0 {
        return Err(WinError::last());
    }
    if len >= cap {
        return Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER));
    }
    Ok(super::u32_to_usize(len))
}

/// Writes the current executable's full path as UTF-8 into `out` via `GetModuleFileNameW(NULL)`
/// with zero heap allocation, returning the number of UTF-8 bytes written.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_exe_path_utf8(out: &mut [u8]) -> Result<usize, WinError> {
    let mut wide = [0u16; 4096];
    let wide_len = current_exe_path_utf16(&mut wide)?;
    let Some(units) = wide.get(..wide_len) else {
        return Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER));
    };
    match crate::win_pure::utf16_to_utf8(units, out) {
        Ok(written) => Ok(written),
        Err(crate::win_pure::Utf16DecodeError::BufferTooSmall) => {
            Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER))
        }
        Err(crate::win_pure::Utf16DecodeError::InvalidSurrogate) => {
            Err(WinError(super::foundation::ERROR_INVALID_NAME))
        }
    }
}

/// Reads the running executable's deterministic PE build identity directly from the mapped
/// PE32/PE32+ image at `GetModuleHandleW(NULL)` without opening any file or allocating:
/// - Prefers the linker's 20-byte CodeView `RSDS` (16-byte GUID + 4-byte Age) entry when
///   present in `IMAGE_DEBUG_DIRECTORY`.
/// - Deterministically returns the 32-byte COFF + Optional + Section header identity for a valid
///   stripped PE carrying no `RSDS` entry.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_image_build_id() -> Option<crate::win_pure::PeBuildId> {
    use super::memory::{MEM_COMMIT, MEM_IMAGE, MEMORY_BASIC_INFORMATION, PAGE_READONLY, VirtualQueryEx};

    let Ok(base) = current_module_base() else {
        return None;
    };
    let mut region = MEMORY_BASIC_INFORMATION::default();
    let size = size_of::<MEMORY_BASIC_INFORMATION>();
    // SAFETY: query the current process at its image base with one full writable output record.
    let written = unsafe { VirtualQueryEx(Handle::INVALID, base.cast(), core::ptr::addr_of_mut!(region), size) };
    if written != size
        || region.BaseAddress.cast_const() != base.cast()
        || region.AllocationBase.cast_const() != base.cast()
        || region.Type != MEM_IMAGE
        || region.State != MEM_COMMIT
        || region.Protect != PAGE_READONLY
    {
        return None;
    }
    let headers_len = region.RegionSize.min(super::u32_to_usize(crate::win_pure::PE_MAX_HEADER_SIZE));
    // SAFETY: the process-lifetime executable starts at non-null base. This prefix lies in
    // one committed, read-only, loader-initialized region and is capped at 4 MiB.
    let headers = unsafe { core::slice::from_raw_parts(base, headers_len) };
    let info = crate::win_pure::parse_pe_header_info(headers)?;

    if info.debug_size == 0 {
        return Some(crate::win_pure::PeBuildId::HeaderIdentity(info.header_identity));
    }
    if info.debug_rva == 0 {
        return None;
    }
    if !info.is_readable_rva_range(headers, info.debug_rva, info.debug_size) {
        return None;
    }

    let debug_off = super::u32_to_usize(info.debug_rva);
    let debug_len = super::u32_to_usize(info.debug_size);
    // Section flags do not guarantee immutable, resident pages. Copy only each requested record.
    let read = |offset: usize, out: &mut [u8]| -> Option<()> {
        let mut copied = 0usize;
        // SAFETY: ReadProcessMemory validates the source address in this process. Both output
        // buffers are live, disjoint locals. No Rust reference is formed into the section.
        let ok = unsafe {
            super::diagnostics::ReadProcessMemory(
                Handle::INVALID,
                base.wrapping_add(offset).cast(),
                out.as_mut_ptr().cast(),
                out.len(),
                core::ptr::addr_of_mut!(copied),
            )
        };
        (ok.is_true() && copied == out.len()).then_some(())
    };
    let count = (debug_len / crate::win_pure::PE_DEBUG_DIRECTORY_SIZE)
        .min(crate::win_pure::PE_MAX_DEBUG_ENTRIES);
    for idx in 0..count {
        let mut record = [0u8; crate::win_pure::PE_DEBUG_DIRECTORY_SIZE];
        read(debug_off.checked_add(idx.checked_mul(record.len())?)?, &mut record)?;
        let entry = crate::win_pure::parse_pe_debug_entry(&record, 0)?;
        if entry.kind != crate::win_pure::IMAGE_DEBUG_TYPE_CODEVIEW {
            continue;
        }
        if entry.address_of_raw_data == 0 {
            continue;
        }
        if !info.is_readable_rva_range(headers, entry.address_of_raw_data, entry.size_of_data) {
            return None;
        }
        if super::u32_to_usize(entry.size_of_data) < crate::win_pure::PE_RSDS_PREFIX_SIZE {
            continue;
        }
        let cv_off = super::u32_to_usize(entry.address_of_raw_data);
        let mut cv_prefix = [0u8; crate::win_pure::PE_RSDS_PREFIX_SIZE];
        read(cv_off, &mut cv_prefix)?;
        if let Some(rsds) = crate::win_pure::parse_codeview_rsds(&cv_prefix) {
            return Some(crate::win_pure::PeBuildId::CodeViewRsds(rsds));
        }
    }
    Some(crate::win_pure::PeBuildId::HeaderIdentity(info.header_identity))
}

#[cfg(test)]
mod tests {
    use super::{current_exe_path_utf8, current_image_build_id, current_module_base};
    use crate::test_support::{ok, some};

    #[test]
    fn current_image_build_id_and_exe_path_live() {
        assert!(current_module_base().is_ok());

        let id = some(current_image_build_id());
        assert!(!id.as_bytes().is_empty());
        assert!(id.as_bytes().iter().any(|b| *b != 0));

        let mut path_buf = [0u8; 4096];
        let len = ok(current_exe_path_utf8(&mut path_buf));
        let path = ok(core::str::from_utf8(&path_buf[..len]));
        assert!(path.len() >= 4 && path[path.len() - 4..].eq_ignore_ascii_case(".exe"));
    }
}
