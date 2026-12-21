//! Keep the native last-error channel for OPEN_ALWAYS and access-denied retries.
use crate::sys::c;
use blaze_sys::windows::{Handle, foundation, fs};

/// The path is NUL terminated and the optional security record lives through the call.
pub(crate) unsafe fn open(
    path: *const u16,
    access: u32,
    share: u32,
    security: *const c::SECURITY_ATTRIBUTES,
    creation: u32,
    flags: u32,
) -> c::HANDLE {
    // SAFETY: both security records use the Win32 SECURITY_ATTRIBUTES layout.
    unsafe {
        fs::CreateFileW(path, access, share, security.cast(), creation, flags, Handle::NULL).raw()
    }
}

/// The caller owns the handle and has finished all pending operations.
pub(crate) unsafe fn close(handle: c::HANDLE) -> c::BOOL {
    // SAFETY: ownership is transferred by the caller.
    unsafe { foundation::CloseHandle(Handle::from_raw(handle)) }.0
}

pub(crate) fn sync(file: c::HANDLE) -> crate::io::Result<()> {
    fs::flush_file_buffers(Handle::from_raw(file))
        .map_err(|e| crate::io::Error::from_raw_os_error(e.0.cast_signed()))
}

pub(crate) fn truncate(file: c::HANDLE, size: u64) -> crate::io::Result<()> {
    fs::set_end_of_file(Handle::from_raw(file), size)
        .map_err(|e| crate::io::Error::from_raw_os_error(e.0.cast_signed()))
}

/// All paths below must be NUL terminated and live through the call.
pub(crate) unsafe fn mkdir(path: *const u16) -> c::BOOL {
    // SAFETY: the caller supplies the path and null requests default security.
    unsafe { fs::CreateDirectoryW(path, core::ptr::null()) }.0
}

/// The path must be NUL terminated.
pub(crate) unsafe fn unlink(path: *const u16) -> c::BOOL {
    // SAFETY: the caller supplies the live path.
    unsafe { fs::DeleteFileW(path) }.0
}

/// Both paths must be NUL terminated.
pub(crate) unsafe fn rename(old: *const u16, new: *const u16, flags: u32) -> c::BOOL {
    // SAFETY: the caller supplies both live paths.
    unsafe { fs::MoveFileExW(old, new, flags) }.0
}

pub(crate) use blaze_sys::windows::{
    Handle as NativeHandle,
    fs::{NtReadFile, NtWriteFile},
};

#[allow(unused_imports)] // Optional operations for Windows PAL consumers.
pub(crate) use blaze_sys::windows::{
    fs::{
        FILE_ID_BOTH_DIR_INFO, FileIdBothDirectoryInformation, NtQueryDirectoryFileEx,
        duplicate_extents,
    },
    io::{FSCTL_DUPLICATE_EXTENTS_TO_FILE, IORING_CREATE_FLAGS, IoRingApi},
    threading::{WaitOnAddress, WakeByAddressSingle},
};
