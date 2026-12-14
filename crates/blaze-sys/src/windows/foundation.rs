//! `Win32::Foundation` and `Win32::System::SystemServices`: handles' lifetime, the thread's last
//! error, the Win32 error codes the tree matches, `FILETIME`, wait results, and the few
//! system-services constants. `HANDLE`, `INVALID_HANDLE_VALUE` and `NTSTATUS` are the root's
//! ([`Handle`], [`Handle::INVALID`], [`NTSTATUS`]).

use core::ffi::c_void;
use core::mem::{align_of, size_of};

use super::{Bool, Handle, NTSTATUS, WinError};

/// `WIN32_ERROR`: a Win32 error code (winerror.h).
///
/// replaces windows_sys::Win32::Foundation::WIN32_ERROR
pub type WIN32_ERROR = u32;
/// `DUPLICATE_HANDLE_OPTIONS`: `DuplicateHandle`'s options.
///
/// replaces windows_sys::Win32::Foundation::DUPLICATE_HANDLE_OPTIONS
pub type DUPLICATE_HANDLE_OPTIONS = u32;
/// `GENERIC_ACCESS_RIGHTS`: the generic access bits of an access mask (winnt.h).
///
/// replaces windows_sys::Win32::Foundation::GENERIC_ACCESS_RIGHTS
pub type GENERIC_ACCESS_RIGHTS = u32;
/// `WAIT_EVENT`: what a `WaitFor*` call returns.
///
/// replaces windows_sys::Win32::Foundation::WAIT_EVENT
pub type WAIT_EVENT = u32;
/// `HLOCAL`: a local-heap block, what `LocalFree` frees (a pointer, not a kernel handle).
///
/// replaces windows_sys::Win32::Foundation::HLOCAL
pub type HLOCAL = *mut c_void;
/// `HMODULE`: a loaded module's base address, what `GetModuleHandleW` returns (a pointer, not
/// a kernel handle).
///
/// replaces windows_sys::Win32::Foundation::HMODULE
pub type HMODULE = *mut c_void;
/// `FARPROC`: an export's address as `GetProcAddress` returns it; `None` when the module does
/// not export the name.
///
/// replaces windows_sys::Win32::Foundation::FARPROC
pub type FARPROC = Option<unsafe extern "system" fn() -> isize>;

/// `DUPLICATE_CLOSE_SOURCE`: close the source handle, even on failure.
///
/// replaces windows_sys::Win32::Foundation::DUPLICATE_CLOSE_SOURCE
pub const DUPLICATE_CLOSE_SOURCE: DUPLICATE_HANDLE_OPTIONS = 1u32;
/// `DUPLICATE_SAME_ACCESS`: the duplicate has the source's access.
///
/// replaces windows_sys::Win32::Foundation::DUPLICATE_SAME_ACCESS
pub const DUPLICATE_SAME_ACCESS: DUPLICATE_HANDLE_OPTIONS = 2u32;
/// `HANDLE_FLAG_INHERIT` (`0x00000001`, handleapi.h): a child process inherits the handle when
/// `CreateProcessW` is called with `bInheritHandles = TRUE`.
///
/// replaces windows_sys::Win32::Foundation::HANDLE_FLAG_INHERIT
pub const HANDLE_FLAG_INHERIT: u32 = 1u32;

/// `GENERIC_READ`.
///
/// replaces windows_sys::Win32::Foundation::GENERIC_READ
pub const GENERIC_READ: GENERIC_ACCESS_RIGHTS = 2147483648u32;
/// `GENERIC_WRITE`.
///
/// replaces windows_sys::Win32::Foundation::GENERIC_WRITE
pub const GENERIC_WRITE: GENERIC_ACCESS_RIGHTS = 1073741824u32;

/// `ERROR_SUCCESS` (0).
///
/// replaces windows_sys::Win32::Foundation::ERROR_SUCCESS
pub const ERROR_SUCCESS: WIN32_ERROR = 0u32;
/// `ERROR_INVALID_FUNCTION` (1).
///
/// replaces windows_sys::Win32::Foundation::ERROR_INVALID_FUNCTION
pub const ERROR_INVALID_FUNCTION: WIN32_ERROR = 1u32;
/// `ERROR_FILE_NOT_FOUND` (2).
///
/// replaces windows_sys::Win32::Foundation::ERROR_FILE_NOT_FOUND
pub const ERROR_FILE_NOT_FOUND: WIN32_ERROR = 2u32;
/// `ERROR_PATH_NOT_FOUND` (3).
///
/// replaces windows_sys::Win32::Foundation::ERROR_PATH_NOT_FOUND
pub const ERROR_PATH_NOT_FOUND: WIN32_ERROR = 3u32;
/// `ERROR_TOO_MANY_OPEN_FILES` (4).
///
/// replaces windows_sys::Win32::Foundation::ERROR_TOO_MANY_OPEN_FILES
pub const ERROR_TOO_MANY_OPEN_FILES: WIN32_ERROR = 4u32;
/// `ERROR_ACCESS_DENIED` (5).
///
/// replaces windows_sys::Win32::Foundation::ERROR_ACCESS_DENIED
pub const ERROR_ACCESS_DENIED: WIN32_ERROR = 5u32;
/// `ERROR_INVALID_HANDLE` (6).
///
/// replaces windows_sys::Win32::Foundation::ERROR_INVALID_HANDLE
pub const ERROR_INVALID_HANDLE: WIN32_ERROR = 6u32;
/// `ERROR_NOT_ENOUGH_MEMORY` (8).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NOT_ENOUGH_MEMORY
pub const ERROR_NOT_ENOUGH_MEMORY: WIN32_ERROR = 8u32;
/// `ERROR_INVALID_DATA` (13).
pub const ERROR_INVALID_DATA: WIN32_ERROR = 13u32;
/// `ERROR_OUTOFMEMORY` (14).
///
/// replaces windows_sys::Win32::Foundation::ERROR_OUTOFMEMORY
pub const ERROR_OUTOFMEMORY: WIN32_ERROR = 14u32;
/// `ERROR_NOT_SAME_DEVICE` (17).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NOT_SAME_DEVICE
pub const ERROR_NOT_SAME_DEVICE: WIN32_ERROR = 17u32;
/// `ERROR_NO_MORE_FILES` (18).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NO_MORE_FILES
pub const ERROR_NO_MORE_FILES: WIN32_ERROR = 18u32;
/// `ERROR_WRITE_PROTECT` (19).
///
/// replaces windows_sys::Win32::Foundation::ERROR_WRITE_PROTECT
pub const ERROR_WRITE_PROTECT: WIN32_ERROR = 19u32;
/// `ERROR_SHARING_VIOLATION` (32).
///
/// replaces windows_sys::Win32::Foundation::ERROR_SHARING_VIOLATION
pub const ERROR_SHARING_VIOLATION: WIN32_ERROR = 32u32;
/// `ERROR_LOCK_VIOLATION` (33): another process holds a conflicting byte-range lock.
///
/// replaces windows_sys::Win32::Foundation::ERROR_LOCK_VIOLATION
pub const ERROR_LOCK_VIOLATION: WIN32_ERROR = 33u32;
/// `ERROR_HANDLE_EOF` (38).
///
/// replaces windows_sys::Win32::Foundation::ERROR_HANDLE_EOF
pub const ERROR_HANDLE_EOF: WIN32_ERROR = 38u32;
/// `ERROR_NOT_SUPPORTED` (50).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NOT_SUPPORTED
pub const ERROR_NOT_SUPPORTED: WIN32_ERROR = 50u32;
/// `ERROR_NETNAME_DELETED` (64).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NETNAME_DELETED
pub const ERROR_NETNAME_DELETED: WIN32_ERROR = 64u32;
/// `ERROR_FILE_EXISTS` (80).
///
/// replaces windows_sys::Win32::Foundation::ERROR_FILE_EXISTS
pub const ERROR_FILE_EXISTS: WIN32_ERROR = 80u32;
/// `ERROR_INVALID_PARAMETER` (87).
///
/// replaces windows_sys::Win32::Foundation::ERROR_INVALID_PARAMETER
pub const ERROR_INVALID_PARAMETER: WIN32_ERROR = 87u32;
/// `ERROR_BROKEN_PIPE` (109).
///
/// replaces windows_sys::Win32::Foundation::ERROR_BROKEN_PIPE
pub const ERROR_BROKEN_PIPE: WIN32_ERROR = 109u32;
/// `ERROR_DISK_FULL` (112).
///
/// replaces windows_sys::Win32::Foundation::ERROR_DISK_FULL
pub const ERROR_DISK_FULL: WIN32_ERROR = 112u32;
/// `ERROR_INSUFFICIENT_BUFFER` (122).
///
/// replaces windows_sys::Win32::Foundation::ERROR_INSUFFICIENT_BUFFER
pub const ERROR_INSUFFICIENT_BUFFER: WIN32_ERROR = 122u32;
/// `ERROR_INVALID_NAME` (123).
///
/// replaces windows_sys::Win32::Foundation::ERROR_INVALID_NAME
pub const ERROR_INVALID_NAME: WIN32_ERROR = 123u32;
/// `ERROR_DIR_NOT_EMPTY` (145).
///
/// replaces windows_sys::Win32::Foundation::ERROR_DIR_NOT_EMPTY
pub const ERROR_DIR_NOT_EMPTY: WIN32_ERROR = 145u32;
/// `ERROR_BAD_PATHNAME` (161).
///
/// replaces windows_sys::Win32::Foundation::ERROR_BAD_PATHNAME
pub const ERROR_BAD_PATHNAME: WIN32_ERROR = 161u32;
/// `ERROR_ALREADY_EXISTS` (183).
///
/// replaces windows_sys::Win32::Foundation::ERROR_ALREADY_EXISTS
pub const ERROR_ALREADY_EXISTS: WIN32_ERROR = 183u32;
/// `ERROR_FILENAME_EXCED_RANGE` (206).
///
/// replaces windows_sys::Win32::Foundation::ERROR_FILENAME_EXCED_RANGE
pub const ERROR_FILENAME_EXCED_RANGE: WIN32_ERROR = 206u32;
/// `ERROR_NO_DATA` (232).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NO_DATA
pub const ERROR_NO_DATA: WIN32_ERROR = 232u32;
/// `ERROR_MORE_DATA` (234).
///
/// replaces windows_sys::Win32::Foundation::ERROR_MORE_DATA
pub const ERROR_MORE_DATA: WIN32_ERROR = 234u32;
/// `ERROR_PIPE_BUSY` (231): every instance of the named pipe is busy.
///
/// replaces windows_sys::Win32::Foundation::ERROR_PIPE_BUSY
pub const ERROR_PIPE_BUSY: WIN32_ERROR = 231u32;
/// `ERROR_PIPE_NOT_CONNECTED` (233): no process is on the other end of the pipe.
///
/// replaces windows_sys::Win32::Foundation::ERROR_PIPE_NOT_CONNECTED
pub const ERROR_PIPE_NOT_CONNECTED: WIN32_ERROR = 233u32;
/// `ERROR_PIPE_CONNECTED` (535): a client connected before `ConnectNamedPipe` was called.
///
/// replaces windows_sys::Win32::Foundation::ERROR_PIPE_CONNECTED
pub const ERROR_PIPE_CONNECTED: WIN32_ERROR = 535u32;
/// `ERROR_TIMEOUT` (1460): what `WaitOnAddress` leaves when its time ran out.
///
/// replaces windows_sys::Win32::Foundation::ERROR_TIMEOUT
pub const ERROR_TIMEOUT: WIN32_ERROR = 1460u32;
/// `ERROR_DIRECTORY` (267).
///
/// replaces windows_sys::Win32::Foundation::ERROR_DIRECTORY
pub const ERROR_DIRECTORY: WIN32_ERROR = 267u32;
/// `ERROR_DELETE_PENDING` (303).
///
/// replaces windows_sys::Win32::Foundation::ERROR_DELETE_PENDING
pub const ERROR_DELETE_PENDING: WIN32_ERROR = 303u32;
/// `ERROR_OPERATION_ABORTED` (995).
///
/// replaces windows_sys::Win32::Foundation::ERROR_OPERATION_ABORTED
pub const ERROR_OPERATION_ABORTED: WIN32_ERROR = 995u32;
/// `ERROR_IO_PENDING` (997).
///
/// replaces windows_sys::Win32::Foundation::ERROR_IO_PENDING
pub const ERROR_IO_PENDING: WIN32_ERROR = 997u32;
/// `ERROR_NOTIFY_ENUM_DIR` (1022).
///
/// replaces windows_sys::Win32::Foundation::ERROR_NOTIFY_ENUM_DIR
pub const ERROR_NOTIFY_ENUM_DIR: WIN32_ERROR = 1022u32;
/// `ERROR_JOURNAL_DELETE_IN_PROGRESS` (1178).
///
/// replaces windows_sys::Win32::Foundation::ERROR_JOURNAL_DELETE_IN_PROGRESS
pub const ERROR_JOURNAL_DELETE_IN_PROGRESS: WIN32_ERROR = 1178u32;
/// `ERROR_JOURNAL_NOT_ACTIVE` (1179).
///
/// replaces windows_sys::Win32::Foundation::ERROR_JOURNAL_NOT_ACTIVE
pub const ERROR_JOURNAL_NOT_ACTIVE: WIN32_ERROR = 1179u32;
/// `ERROR_JOURNAL_ENTRY_DELETED` (1181).
///
/// replaces windows_sys::Win32::Foundation::ERROR_JOURNAL_ENTRY_DELETED
pub const ERROR_JOURNAL_ENTRY_DELETED: WIN32_ERROR = 1181u32;
/// `ERROR_CONNECTION_ABORTED` (1236).
///
/// replaces windows_sys::Win32::Foundation::ERROR_CONNECTION_ABORTED
pub const ERROR_CONNECTION_ABORTED: WIN32_ERROR = 1236u32;
/// `ERROR_CANT_ACCESS_FILE` (1920).
///
/// replaces windows_sys::Win32::Foundation::ERROR_CANT_ACCESS_FILE
pub const ERROR_CANT_ACCESS_FILE: WIN32_ERROR = 1920u32;
/// `ERROR_CANT_RESOLVE_FILENAME` (1921): symlink loop or unresolvable reparse target.
///
/// replaces windows_sys::Win32::Foundation::ERROR_CANT_RESOLVE_FILENAME
pub const ERROR_CANT_RESOLVE_FILENAME: WIN32_ERROR = 1921u32;

/// `STATUS_SUCCESS` (`0x00000000`).
///
/// replaces windows_sys::Win32::Foundation::STATUS_SUCCESS
pub const STATUS_SUCCESS: NTSTATUS = 0i32;
/// `STATUS_PENDING` (`0x00000103`).
///
/// replaces windows_sys::Win32::Foundation::STATUS_PENDING
pub const STATUS_PENDING: NTSTATUS = 0x0000_0103i32;
/// `STATUS_COMMITMENT_LIMIT` (`0xC000012D`): the system's commit limit was reached.
///
/// replaces windows_sys::Win32::Foundation::STATUS_COMMITMENT_LIMIT
pub const STATUS_COMMITMENT_LIMIT: NTSTATUS = i32::from_ne_bytes(0xC000_012Du32.to_ne_bytes());

/// `OBJ_CASE_INSENSITIVE` (`0x00000040`): case-insensitive NT object lookup (`OBJECT_ATTRIBUTES`).
pub const OBJ_CASE_INSENSITIVE: u32 = 0x0000_0040u32;

/// `UNICODE_STRING` (winternl.h): counted UTF-16 string passed to `ntdll` calls (`NtCreateFile`).
///
/// replaces windows_sys::Win32::Foundation::UNICODE_STRING
#[derive(Clone, Copy)]
#[repr(C)]
pub struct UNICODE_STRING {
    /// Length in bytes (not including any trailing NUL).
    pub Length: u16,
    /// Allocated buffer length in bytes.
    pub MaximumLength: u16,
    /// Pointer to UTF-16 code units.
    pub Buffer: *mut u16,
}

/// `OBJECT_ATTRIBUTES` (winternl.h): root directory and relative name for `NtCreateFile`.
///
/// replaces windows_sys::Wdk::Foundation::OBJECT_ATTRIBUTES
#[derive(Clone, Copy)]
#[repr(C)]
pub struct OBJECT_ATTRIBUTES {
    pub Length: u32,
    pub RootDirectory: Handle,
    pub ObjectName: *const UNICODE_STRING,
    pub Attributes: u32,
    pub SecurityDescriptor: *mut c_void,
    pub SecurityQualityOfService: *mut c_void,
}

/// `IO_STATUS_BLOCK` (winternl.h): completion status and byte/information count for `Nt*File`.
///
/// replaces windows_sys::Win32::System::IO::IO_STATUS_BLOCK
#[derive(Clone, Copy)]
#[repr(C)]
pub struct IO_STATUS_BLOCK {
    pub Anonymous: IO_STATUS_BLOCK_0,
    pub Information: usize,
}

/// `IO_STATUS_BLOCK`'s unnamed union (winternl.h).
#[derive(Clone, Copy)]
#[repr(C)]
pub union IO_STATUS_BLOCK_0 {
    pub Status: NTSTATUS,
    pub Pointer: *mut c_void,
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const _: () = {
    assert!(size_of::<UNICODE_STRING>() == 16 && align_of::<UNICODE_STRING>() == 8);
    assert!(core::mem::offset_of!(UNICODE_STRING, Length) == 0);
    assert!(core::mem::offset_of!(UNICODE_STRING, MaximumLength) == 2);
    assert!(core::mem::offset_of!(UNICODE_STRING, Buffer) == 8);
    assert!(size_of::<OBJECT_ATTRIBUTES>() == 48 && align_of::<OBJECT_ATTRIBUTES>() == 8);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, Length) == 0);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, RootDirectory) == 8);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, ObjectName) == 16);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, Attributes) == 24);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, SecurityDescriptor) == 32);
    assert!(core::mem::offset_of!(OBJECT_ATTRIBUTES, SecurityQualityOfService) == 40);
    assert!(size_of::<IO_STATUS_BLOCK>() == 16 && align_of::<IO_STATUS_BLOCK>() == 8);
    assert!(core::mem::offset_of!(IO_STATUS_BLOCK, Information) == 8);
};

/// `WAIT_OBJECT_0` (0): the object is signaled.
///
/// replaces windows_sys::Win32::Foundation::WAIT_OBJECT_0
pub const WAIT_OBJECT_0: WAIT_EVENT = 0u32;
/// `WAIT_ABANDONED` (0x80): a mutex whose owner exited without releasing it.
///
/// replaces windows_sys::Win32::Foundation::WAIT_ABANDONED
pub const WAIT_ABANDONED: WAIT_EVENT = 128u32;
/// `WAIT_TIMEOUT` (258): the time ran out first.
///
/// replaces windows_sys::Win32::Foundation::WAIT_TIMEOUT
pub const WAIT_TIMEOUT: WAIT_EVENT = 258u32;
/// `WAIT_FAILED` (`0xFFFFFFFF`): see `GetLastError`.
///
/// replaces windows_sys::Win32::Foundation::WAIT_FAILED
pub const WAIT_FAILED: WAIT_EVENT = 4294967295u32;

/// `FILE_SUPPORTS_BLOCK_REFCOUNTING`: a volume flag (`GetVolumeInformationByHandleW`): block
/// cloning works (ReFS, Dev Drive).
///
/// replaces windows_sys::Win32::System::SystemServices::FILE_SUPPORTS_BLOCK_REFCOUNTING
pub const FILE_SUPPORTS_BLOCK_REFCOUNTING: u32 = 134217728u32;
/// `JOB_OBJECT_MSG_JOB_MEMORY_LIMIT` (10): a job's port message, the job hit its memory limit.
///
/// replaces windows_sys::Win32::System::SystemServices::JOB_OBJECT_MSG_JOB_MEMORY_LIMIT
pub const JOB_OBJECT_MSG_JOB_MEMORY_LIMIT: u32 = 10u32;
/// `SECURITY_DESCRIPTOR_REVISION` (1): what `InitializeSecurityDescriptor` takes.
///
/// replaces windows_sys::Win32::System::SystemServices::SECURITY_DESCRIPTOR_REVISION
pub const SECURITY_DESCRIPTOR_REVISION: u32 = 1u32;
/// `SYSTEM_MANDATORY_LABEL_NO_WRITE_UP` (1): a label ACE's policy: a process of a lower
/// integrity level may not write the object.
///
/// replaces windows_sys::Win32::System::SystemServices::SYSTEM_MANDATORY_LABEL_NO_WRITE_UP
pub const SYSTEM_MANDATORY_LABEL_NO_WRITE_UP: u32 = 1u32;

/// `FILETIME` (minwindef.h): 100-nanosecond intervals since 1601-01-01 UTC, in two halves.
///
/// replaces windows_sys::Win32::Foundation::FILETIME
#[derive(Clone, Copy)]
#[repr(C)]
pub struct FILETIME {
    pub dwLowDateTime: u32,
    pub dwHighDateTime: u32,
}

// minwindef.h, x86-64 and arm64 Windows alike: two `DWORD`s.
const _: () = {
    assert!(size_of::<FILETIME>() == 8);
    assert!(align_of::<FILETIME>() == 4);
    assert!(core::mem::offset_of!(FILETIME, dwLowDateTime) == 0);
    assert!(core::mem::offset_of!(FILETIME, dwHighDateTime) == 4);
};

// SAFETY: kernel32 uses WINAPI, pointer-sized HANDLE/HLOCAL, and 32-bit BOOL/DWORD.
#[link(name = "kernel32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `CloseHandle` (handleapi.h).
    ///
    /// replaces windows_sys::Win32::Foundation::CloseHandle
    pub fn CloseHandle(hobject: Handle) -> Bool;
    /// GetHandleInformation (handleapi.h).
    pub fn GetHandleInformation(handle: Handle, flags: *mut u32) -> Bool;
    /// `DuplicateHandle` (handleapi.h).
    ///
    /// replaces windows_sys::Win32::Foundation::DuplicateHandle
    pub fn DuplicateHandle(
        hsourceprocesshandle: Handle,
        hsourcehandle: Handle,
        htargetprocesshandle: Handle,
        lptargethandle: *mut Handle,
        dwdesiredaccess: u32,
        binherithandle: Bool,
        dwoptions: DUPLICATE_HANDLE_OPTIONS,
    ) -> Bool;
    /// `GetLastError` (errhandlingapi.h).
    ///
    /// replaces windows_sys::Win32::Foundation::GetLastError
    #[blaze::noalloc(trusted = "GetLastError reads the calling thread's existing error slot")]
    #[blaze::nopanic(trusted = "GetLastError returns a numeric code without invoking callbacks")]
    pub fn GetLastError() -> WIN32_ERROR;
    /// `LocalFree` (winbase.h): frees what a call allocated for the caller (a security
    /// descriptor from `GetSecurityInfo`); null on success.
    ///
    /// replaces windows_sys::Win32::Foundation::LocalFree
    pub fn LocalFree(hmem: HLOCAL) -> HLOCAL;
    /// `SetHandleInformation` (handleapi.h): sets or clears properties (such as
    /// [`HANDLE_FLAG_INHERIT`]) on a kernel handle.
    ///
    /// replaces windows_sys::Win32::Foundation::SetHandleInformation
    pub fn SetHandleInformation(hobject: Handle, dwmask: u32, dwflags: u32) -> Bool;
    /// `SetLastError` (errhandlingapi.h): sets the calling thread's last error.
    ///
    /// replaces windows_sys::Win32::Foundation::SetLastError
    pub fn SetLastError(dwerrcode: WIN32_ERROR);
}

// SAFETY: winternl.h declares NTAPI with a signed NTSTATUS and unsigned ULONG result.
#[link(name = "ntdll", kind = "raw-dylib")]
unsafe extern "system" {
    /// `RtlNtStatusToDosError` (winternl.h): the Win32 code an `NTSTATUS` means.
    ///
    /// replaces windows_sys::Win32::Foundation::RtlNtStatusToDosError
    #[blaze::noalloc(trusted = "ntdll translates status codes using its built-in mapping table")]
    #[blaze::nopanic(trusted = "unmapped status codes return ERROR_MR_MID_NOT_FOUND")]
    pub fn RtlNtStatusToDosError(status: NTSTATUS) -> u32;
}

/// Converts a Win32 `BOOL` return value into `Ok(())` or `Err(WinError::last())`.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn check_bool(ok: Bool) -> Result<(), WinError> {
    if ok.is_true() { Ok(()) } else { Err(WinError::last()) }
}

/// Converts an `NTSTATUS` into `Ok(())` when non-negative or `Err(WinError::from_ntstatus)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn check_ntstatus(status: NTSTATUS) -> Result<(), WinError> {
    if status >= 0 { Ok(()) } else { Err(WinError::from_ntstatus(status)) }
}

/// `SetLastError`: sets the calling thread's Win32 last-error code.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_last_error(code: u32) {
    // SAFETY: `SetLastError` writes only the calling thread's own TEB last-error slot.
    unsafe { SetLastError(code) }
}

impl super::OwnedHandle {
    /// Opens a non-inheritable file and takes its sole close obligation before
    /// returning. Use `windows::close` to observe close errors or drop for cleanup.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_file(
        path: super::fs::WideCStr<'_>,
        access: u32,
        share: super::fs::FILE_SHARE_MODE,
        disposition: super::fs::FILE_CREATION_DISPOSITION,
        flags: super::fs::FILE_FLAGS_AND_ATTRIBUTES,
    ) -> Result<Self, WinError> {
        let raw = super::fs::create_file(path, access, share, disposition, flags)?;
        // SAFETY: CreateFileW with null security attributes returned a fresh
        // non-inherited kernel handle with no outstanding operations.
        Ok(unsafe { Self::from_raw(raw) })
    }
}

/// `CloseHandle`: closes `handle` on success. A protected handle can remain open on failure.
///
/// # Safety
///
/// The caller uniquely owns a live kernel handle closed by `CloseHandle` (never a
/// pseudo-handle, socket or search handle). No wait may be pending on it and no
/// other user may race the close or use the handle after successful close.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn close_handle(handle: Handle) -> Result<(), WinError> {
    // SAFETY: the caller guarantees exclusive close rights and no pending wait.
    unsafe { CloseHandle(handle) }.ok()
}

/// `SetHandleInformation` for [`HANDLE_FLAG_INHERIT`]: enables or disables child inheritance on
/// `handle`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_handle_inherit(handle: Handle, inherit: bool) -> Result<(), WinError> {
    let flags = if inherit { HANDLE_FLAG_INHERIT } else { 0 };
    // SAFETY: `SetHandleInformation` takes only a kernel handle and integer bitmasks.
    check_bool(unsafe { SetHandleInformation(handle, HANDLE_FLAG_INHERIT, flags) })
}

/// Whether the handle is currently inheritable by a child process.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn handle_inheritable(handle: Handle) -> Result<bool, WinError> {
    let mut flags = 0u32;
    // SAFETY: flags is a writable DWORD for the duration of this call.
    check_bool(unsafe { GetHandleInformation(handle, &raw mut flags) })?;
    Ok(flags & HANDLE_FLAG_INHERIT != 0)
}

/// Duplicates `source` in the current process with `DUPLICATE_SAME_ACCESS` and `bInheritHandle`
/// set to `true`, returning an owned inheritable [`super::OwnedHandle`]. Rejects
/// `INVALID_HANDLE_VALUE`, which would grant the child access to this process.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn duplicate_inheritable(source: Handle) -> Result<super::OwnedHandle, WinError> {
    if source.is_invalid() {
        return Err(WinError(ERROR_INVALID_HANDLE));
    }
    duplicate_handle(source, true)
}

/// Duplicate within this process. Here -1 means the current process pseudo-handle.
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) fn duplicate_handle(source: Handle, inherit: bool) -> Result<super::OwnedHandle, WinError> {
    let current = super::threading::get_current_process();
    let mut dup = Handle::NULL;
    // SAFETY: both processes are current, the kernel validates the source token,
    // and only the exclusive local output is written. SAME_ACCESS leaves source open.
    check_bool(unsafe {
        DuplicateHandle(
            current,
            source,
            current,
            core::ptr::addr_of_mut!(dup),
            0,
            Bool::from(inherit),
            DUPLICATE_SAME_ACCESS,
        )
    })?;
    // SAFETY: `DuplicateHandle` just created a fresh kernel handle owned uniquely by this caller.
    Ok(unsafe { super::OwnedHandle::from_raw(dup) })
}

#[cfg(test)]
mod tests {
    use super::{
        ERROR_HANDLE_EOF, ERROR_IO_PENDING, ERROR_OPERATION_ABORTED, STATUS_COMMITMENT_LIMIT, WAIT_FAILED,
    };

    /// winerror.h's values for the codes the IOCP driver tells apart.
    #[test]
    fn the_codes_are_winerror_h_s() {
        assert_eq!((ERROR_IO_PENDING, ERROR_OPERATION_ABORTED, ERROR_HANDLE_EOF), (997, 995, 38));
        assert_eq!(u32::from_ne_bytes(STATUS_COMMITMENT_LIMIT.to_ne_bytes()), 0xC000_012D);
        assert_eq!(WAIT_FAILED, u32::MAX);
    }
}
