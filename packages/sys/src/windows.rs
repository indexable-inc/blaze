//! Windows, through the system DLLs' exports, declared here: no `windows-sys`, no import
//! library, nothing from a registry (D180).
//!
//! Every import is linked with `#[link(name = "<dll>", kind = "raw-dylib")]`: rustc writes the
//! import table itself from the declaration, so a build needs neither the Windows SDK's `.lib`
//! files nor a crate that ships them (`windows-targets`). `raw-dylib` is stable on x86-64 and
//! arm64 Windows, the two targets blaze builds for.
//!
//! Two layers, as on the other systems:
//!
//! - The declarations, by area, under the Win32 names and with the documented prototypes (the
//!   Win32 API reference; each says so): [`confine`], [`console`], [`diagnostics`], [`foundation`],
//!   [`fs`], [`io`], [`memory`], [`net`], [`security`], [`system`], [`threading`], [`whpx`]. A
//!   handle is a [`Handle`], a `BOOL` a [`Bool`], a socket a [`Socket`]: none is an integer
//!   (rule 76). Each item says what it replaces (`/// replaces windows_sys::Win32::...`), so a
//!   port greps for it.
//! - Typed wrappers in the crate's style: a result is `Result<_, WinError>`, the thread's last
//!   error or an `NTSTATUS` mapped to its Win32 code; each wrapper's `// SAFETY:` states the
//!   call's contract.
//! - All 35 `sys.md` typed operations (`open_beneath`, `close`, `read_at`, `write_at`,
//!   `sync_barrier`, `sync_full`, `set_len`, `rename`, `remove`, `make_dir`, `stat`, `list`,
//!   `clone_file`, `reserve`, `commit`, `release`, `unmap`, `protect`, `park`, `unpark`,
//!   `completion_port`, `child_exit`, `clock`, `sleep_until`, `spawn`, `exit`, `random`, `socket`,
//!   `connect`, `bind`, `listen`, `accept`, `send`, `receive`, `shutdown`, `pipe`) are implemented
//!   directly on Win32/NT `raw-dylib` exports ([`UNBUILT`] is empty).
//!
//! | need | import |
//! |---|---|
//! | open beneath a handle | `NtCreateFile` with a `RootDirectory` handle |
//! | read, write at an offset | `NtReadFile`, `NtWriteFile` (overlapped, on the port) |
//! | sync | `NtFlushBuffersFileEx` (`FLUSH_FLAGS_FILE_DATA_SYNC_ONLY` for a barrier) |
//! | rename, remove | `NtSetInformationFile` (`FileRenameInformationEx`, `FileDispositionInformationEx`: POSIX semantics) |
//! | clone | `FSCTL_DUPLICATE_EXTENTS_TO_FILE` (ReFS, Dev Drive) |
//! | memory | `NtAllocateVirtualMemory`, `NtFreeVirtualMemory`, `NtProtectVirtualMemory` |
//! | park, unpark | `RtlWaitOnAddress`, `RtlWakeAddressSingle` (ntdll; `WaitOnAddress` is their kernel32 forwarder) |
//! | completions | `NtCreateIoCompletion`, `NtRemoveIoCompletionEx`, `NtSetIoCompletion` |
//! | a child's exit | `NtWaitForSingleObject` on the process handle, by a wait packet on the port (`NtAssociateWaitCompletionPacket`) |
//! | clock | `RtlQueryPerformanceCounter`, `NtQuerySystemTimePrecise` |
//! | random | `ProcessPrng` (bcryptprimitives) |
//! | sockets | `\Device\Afd` by `NtDeviceIoControlFile`, as the IOCP driver already does |

#![expect(
    non_camel_case_types,
    non_snake_case,
    non_upper_case_globals,
    reason = "the declarations keep the Win32 names, so a port and the API reference read alike"
)]

use core::ffi::c_void;
use core::mem::{align_of, size_of};
use core::ptr::NonNull;
use core::sync::atomic::AtomicU32;

pub mod confine;
pub mod console;
pub mod crypto;
pub mod diagnostics;
pub mod foundation;
pub mod fs;
pub mod io;
pub mod memory;
pub mod net;
pub mod security;
pub mod system;
pub mod threading;
pub mod whpx;

/// A kernel object's handle: a file, a port, a process, a job, an event. Not an integer and not
/// a pointer to anything the program may read (rule 76); [`Handle::NULL`] and
/// [`Handle::INVALID`] are the two values a call returns for "none", and which one is the
/// call's (each declaration's doc says).
///
/// replaces windows_sys::Win32::Foundation::HANDLE (and INVALID_HANDLE_VALUE, as
/// [`Handle::INVALID`])
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Handle(*mut c_void);

// SAFETY: transferring this opaque token transfers no Rust memory or ownership.
// Thread-relative pseudo-handles are interpreted by the calling thread.
unsafe impl Send for Handle {}
// SAFETY: shared access only copies the token and never dereferences its pointer.
unsafe impl Sync for Handle {}

impl Handle {
    /// No handle: what `CreateFileMappingW`, `CreateJobObjectW`, `OpenProcess` and most
    /// `Create*` calls return on failure.
    pub const NULL: Handle = Handle(core::ptr::null_mut());
    /// `INVALID_HANDLE_VALUE` (-1): what `CreateFileW`, `FindFirstFileW` and
    /// `CreateNamedPipeW` return on failure. Also `GetCurrentProcess()`'s pseudo-handle.
    // Stage-0 can emit integer-to-pointer casts in constants, but not without_provenance_mut.
    pub const INVALID: Handle = Handle(usize::MAX as *mut c_void);

    /// The handle with this raw value: one a call or a child's inherited table gave.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_raw(raw: *mut c_void) -> Handle {
        Handle(raw)
    }

    /// The raw value, for a structure field the kernel reads (`STARTUPINFOW::hStdInput`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn raw(self) -> *mut c_void {
        self.0
    }

    /// Whether this is [`Handle::NULL`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_null(self) -> bool {
        self.0.is_null()
    }

    /// Whether this is [`Handle::INVALID`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_invalid(self) -> bool {
        self == Handle::INVALID
    }
}

/// A Win32 `BOOL`: a 32-bit truth the call returns (nonzero is true); a false one means "see
/// `GetLastError`". Not a Rust `bool`, whose layout is one byte.
///
/// replaces windows_sys::core::BOOL
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Bool(pub i32);

impl Bool {
    pub const FALSE: Bool = Bool(0);
    pub const TRUE: Bool = Bool(1);

    /// Whether it is true: any nonzero value is.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_true(self) -> bool {
        self.0 != 0
    }

    /// `Ok` when true, else the thread's last error: how every `BOOL` call is checked.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn ok(self) -> Result<(), WinError> {
        if self.is_true() { Ok(()) } else { Err(WinError::last()) }
    }
}

impl From<bool> for Bool {
    fn from(value: bool) -> Bool {
        if value { Bool::TRUE } else { Bool::FALSE }
    }
}

/// A Winsock socket: a kernel handle typed as `UINT_PTR` by the API.
///
/// replaces windows_sys::Win32::Networking::WinSock::SOCKET (and INVALID_SOCKET, as
/// [`Socket::INVALID`])
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct Socket(usize);

impl Socket {
    /// `INVALID_SOCKET` (`~0`): what `WSASocketW` returns on failure.
    pub const INVALID: Socket = Socket(usize::MAX);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_raw(raw: usize) -> Socket {
        Socket(raw)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn raw(self) -> usize {
        self.0
    }

    /// The socket as the handle it is: what `CreateIoCompletionPort` and
    /// `SetFileCompletionNotificationModes` take.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn as_handle(self) -> Handle {
        Handle(core::ptr::without_provenance_mut(self.0))
    }
}

/// `NTSTATUS`: ntdll's result; negative (the high bit) is an error.
///
/// replaces windows_sys::Win32::Foundation::NTSTATUS
pub type NTSTATUS = i32;
/// `PCWSTR`: a NUL-terminated UTF-16 string the call reads.
///
/// replaces windows_sys::core::PCWSTR
pub type PCWSTR = *const u16;
/// `PWSTR`: UTF-16 the call writes.
///
/// replaces windows_sys::core::PWSTR
pub type PWSTR = *mut u16;
/// `PSTR`: bytes the call writes, or a buffer it is handed (`WSABUF::buf`).
///
/// replaces windows_sys::core::PSTR
pub type PSTR = *mut u8;
/// `PCSTR`: a NUL-terminated byte string the call reads.
///
/// replaces windows_sys::core::PCSTR
pub type PCSTR = *const u8;
/// `HRESULT`: a COM result; negative is an error.
///
/// replaces windows_sys::core::HRESULT
pub type HRESULT = i32;

/// `GUID` (guiddef.h): 16 bytes, `Data1` to `Data4`.
///
/// replaces windows_sys::core::GUID
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(C)]
pub struct GUID {
    pub data1: u32,
    pub data2: u16,
    pub data3: u16,
    pub data4: [u8; 8],
}

impl GUID {
    /// The GUID written `{xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx}`, as one 128-bit number in
    /// that order (windows-sys's `GUID::from_u128`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_u128(value: u128) -> GUID {
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = value.to_be_bytes();
        GUID {
            data1: u32::from_be_bytes([a, b, c, d]),
            data2: u16::from_be_bytes([e, f]),
            data3: u16::from_be_bytes([g, h]),
            data4: [i, j, k, l, m, n, o, p],
        }
    }
}

/// A Win32 error code (winerror.h): the thread's last error, a Winsock error, or an `NTSTATUS`
/// mapped to one. A typed error, never a bare number in a `Result`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(transparent)]
pub struct WinError(pub u32);

impl WinError {
    /// The calling thread's last error (`GetLastError`), read right after the call that failed.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn last() -> WinError {
        // SAFETY: `GetLastError` reads the calling thread's own slot and takes nothing.
        WinError(unsafe { foundation::GetLastError() })
    }

    /// The calling thread's last Winsock error (`WSAGetLastError`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn last_socket() -> WinError {
        // SAFETY: as `last`; `WSAGetLastError` reads the thread's Winsock error.
        WinError(u32::from_ne_bytes(unsafe { net::WSAGetLastError() }.to_ne_bytes()))
    }

    /// The Win32 code an `NTSTATUS` means (`RtlNtStatusToDosError`; `ERROR_MR_MID_NOT_FOUND`,
    /// 317, for a status with no mapping, which is the refusal itself, not a stand-in).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn from_ntstatus(status: NTSTATUS) -> WinError {
        // SAFETY: ntdll accepts any status code and takes no caller pointers.
        WinError(unsafe { foundation::RtlNtStatusToDosError(status) })
    }

    /// The code.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn code(self) -> u32 {
        self.0
    }

    /// Maps this Win32 error code into the closest cross-platform [`crate::Errno`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn to_errno(self) -> crate::Errno {
        crate::win_pure::win32_error_to_errno(self.0)
    }
}

impl core::fmt::Display for WinError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Windows error {} ({:#x})", self.0, self.0)
    }
}

impl core::error::Error for WinError {}

// The layouts the declarations rest on (LLP64 on x86-64 and arm64 alike: the Win32 headers).
const _: () = {
    assert!(size_of::<Handle>() == size_of::<usize>());
    assert!(size_of::<Bool>() == 4 && align_of::<Bool>() == 4);
    assert!(size_of::<Socket>() == size_of::<usize>());
    assert!(size_of::<GUID>() == 16 && align_of::<GUID>() == 4);
};

/// All 35 `sys.md` typed operations are implemented on Windows; none remain unbuilt.
pub const UNBUILT: &[&str] = &[];

// ---- Owned RAII handles & typed result values ------------------------------------------------

/// An owned Win32 kernel [`Handle`]; closed with `CloseHandle` on [`Drop`] unless consumed by
/// [`close`] or [`OwnedHandle::into_raw`].
#[repr(transparent)]
#[must_use = "dropping the owner closes the resource"]
pub struct OwnedHandle(Handle);

impl OwnedHandle {
    /// Takes ownership of an already-open kernel [`Handle`].
    ///
    /// # Safety
    ///
    /// Transfer exclusive ownership of a real kernel handle closable with `CloseHandle`
    /// on any thread. Exclude pseudo-handles, search handles and sockets. Ensure all
    /// uses requiring a live handle finish before close, including outstanding waits.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const unsafe fn from_raw(raw: Handle) -> OwnedHandle {
        OwnedHandle(raw)
    }

    /// Borrows the underlying [`Handle`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn handle(&self) -> Handle {
        self.0
    }

    /// Transfers ownership out without closing the handle.
    #[blaze::noalloc]
    #[blaze::nopanic]
    #[must_use = "the caller now owns the single close obligation"]
    pub fn into_raw(self) -> Handle {
        let raw = self.0;
        core::mem::forget(self);
        raw
    }
}

impl Drop for OwnedHandle {
    fn drop(&mut self) {
        if !self.0.is_null() && !self.0.is_invalid() {
            // SAFETY: the owner holds the sole CloseHandle obligation on this real handle.
            unsafe { foundation::CloseHandle(self.0) };
        }
    }
}

/// An owned Winsock [`Socket`]; closed with `closesocket` on [`Drop`] unless released with
/// [`OwnedSocket::into_raw`].
#[repr(transparent)]
#[must_use = "dropping the owner closes the resource"]
pub struct OwnedSocket(Socket);

impl OwnedSocket {
    /// Takes ownership of an open Winsock [`Socket`].
    ///
    /// # Safety
    ///
    /// Transfer exclusive ownership of a live socket. Keep Winsock initialized and
    /// prevent concurrent Winsock calls on this socket during close on any thread.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const unsafe fn from_raw(raw: Socket) -> OwnedSocket {
        OwnedSocket(raw)
    }

    /// Borrows the underlying [`Socket`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn socket(&self) -> Socket {
        self.0
    }

    /// Transfers ownership out without closing the socket.
    #[blaze::noalloc]
    #[blaze::nopanic]
    #[must_use = "the caller now owns the single close obligation"]
    pub fn into_raw(self) -> Socket {
        let raw = self.0;
        core::mem::forget(self);
        raw
    }
}

impl Drop for OwnedSocket {
    fn drop(&mut self) {
        if self.0 != Socket::INVALID {
            const WSAEWOULDBLOCK: u32 = 10035;
            const SO_LINGER: i32 = 0x0080;
            // SAFETY: this owner holds the sole closesocket obligation.
            if unsafe { net::closesocket(self.0) } != 0
                && WinError::last_socket().code() == WSAEWOULDBLOCK
            {
                // A nonblocking socket with positive linger is still open on this error.
                let disabled = [0u16; 2];
                // SAFETY: Winsock LINGER is two USHORTs, copied during setsockopt.
                let result = unsafe {
                    net::setsockopt(self.0, net::SOL_SOCKET, SO_LINGER, disabled.as_ptr().cast(), 4)
                };
                if result == 0 {
                    // SAFETY: the failed close retained ownership. With linger disabled
                    // the retry can close immediately and drain queued data in the background.
                    unsafe { net::closesocket(self.0) };
                }
            }
        }
    }
}

/// Which clock [`clock`] reads.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ClockKind {
    /// High-resolution monotonic clock (`QueryPerformanceCounter` / `QueryPerformanceFrequency`).
    Monotonic,
    /// High-resolution UTC wall clock (`GetSystemTimePreciseAsFileTime`, Unix epoch).
    Wall,
}

/// Outcome of [`park`] (`WaitOnAddress`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ParkOutcome {
    /// Returned because the address changed or was woken by [`unpark`] / [`unpark_all`].
    Woken,
    /// Returned because `timeout_ms` elapsed (`ERROR_TIMEOUT`).
    TimedOut,
}

/// Child process handles and identifiers returned by [`spawn`].
pub struct SpawnedProcess {
    pub process: OwnedHandle,
    pub thread: OwnedHandle,
    pub pid: u32,
    pub tid: u32,
}

// Re-export JIT instruction-cache flush and dynamic SEH table registration directly on `windows`.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
pub use diagnostics::{add_function_table, delete_function_table};
pub use diagnostics::{flush_current_instruction_cache, flush_instruction_cache};

#[blaze::noalloc]
#[blaze::nopanic]
pub const fn u32_to_usize(v: u32) -> usize {
    crate::u32_to_usize(v)
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn clamp_usize_to_u32(len: usize) -> u32 {
    #[cfg(target_pointer_width = "64")]
    {
        let [b0, b1, b2, b3, b4, b5, b6, b7] = len.to_le_bytes();
        if (b4 | b5 | b6 | b7) != 0 {
            u32::MAX
        } else {
            u32::from_le_bytes([b0, b1, b2, b3])
        }
    }
    #[cfg(target_pointer_width = "32")]
    {
        u32::from_le_bytes(len.to_le_bytes())
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn clamp_usize_to_i32(len: usize) -> i32 {
    let clamped = clamp_usize_to_u32(len);
    let max = u32::from_ne_bytes(i32::MAX.to_ne_bytes());
    if clamped > max {
        i32::MAX
    } else {
        i32::from_ne_bytes(clamped.to_ne_bytes())
    }
}

// ---- All 35 `sys.md` typed operations --------------------------------------------------------

/// Strictly opens `rel_utf16` beneath directory handle `dir` via `ntdll::NtCreateFile`.
/// Rejects path escapes (`..`, leading `\`/`/`, `:`, NUL) before calling the kernel.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn open_beneath(
    dir: Handle,
    rel_utf16: &[u16],
    access: u32,
    share: fs::FILE_SHARE_MODE,
    disposition: u32,
    create_options: u32,
) -> Result<OwnedHandle, WinError> {
    let raw = fs::open_beneath(dir, rel_utf16, access, share, disposition, create_options)?;
    // SAFETY: `fs::open_beneath` just returned a newly created handle owned by this caller.
    Ok(unsafe { OwnedHandle::from_raw(raw) })
}

/// Closes an [`OwnedHandle`] and reports any `CloseHandle` error.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn close(handle: OwnedHandle) -> Result<(), WinError> {
    let raw = handle.into_raw();
    // SAFETY: `into_raw` transferred unique ownership here so `Drop` will not double-close.
    foundation::check_bool(unsafe { foundation::CloseHandle(raw) })
}

/// Positioned synchronous read at `offset` (`ReadFile` with `OVERLAPPED` offset). Returns `Ok(0)` at EOF.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn read_at(file: Handle, offset: u64, dst: &mut [u8]) -> Result<usize, WinError> {
    fs::read_at(file, offset, dst)
}

/// Positioned synchronous write at `offset` (`WriteFile` with `OVERLAPPED` offset).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn write_at(file: Handle, offset: u64, src: &[u8]) -> Result<usize, WinError> {
    fs::write_at(file, offset, src)
}

/// Data-sync barrier (`NtFlushBuffersFileEx` with `FLUSH_FLAGS_FILE_DATA_SYNC_ONLY`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sync_barrier(file: Handle) -> Result<(), WinError> {
    fs::flush_data_sync(file)
}

/// Full durable flush through storage caches (`FlushFileBuffers`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sync_full(file: Handle) -> Result<(), WinError> {
    fs::flush_file_buffers(file)
}

/// Sets a file's logical byte length (`SetFileInformationByHandle(FileEndOfFileInfo)`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_len(file: Handle, len: u64) -> Result<(), WinError> {
    fs::set_end_of_file(file, len)
}

/// Renames `from` to `to` via `MoveFileExW` (`MOVEFILE_REPLACE_EXISTING`, optional `MOVEFILE_WRITE_THROUGH`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn rename(
    from: fs::WideCStr<'_>,
    to: fs::WideCStr<'_>,
    replace: bool,
    write_through: bool,
) -> Result<(), WinError> {
    let mut flags: fs::MOVE_FILE_FLAGS = 0;
    if replace {
        flags |= fs::MOVEFILE_REPLACE_EXISTING;
    }
    if write_through {
        flags |= fs::MOVEFILE_WRITE_THROUGH;
    }
    // SAFETY: both `from` and `to` are NUL-terminated UTF-16 slices (`WideCStr`).
    foundation::check_bool(unsafe { fs::MoveFileExW(from.as_ptr(), to.as_ptr(), flags) })
}

/// Removes a file (`DeleteFileW`) or empty directory (`RemoveDirectoryW`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn remove(path: fs::WideCStr<'_>, is_dir: bool) -> Result<(), WinError> {
    if is_dir {
        fs::remove_directory(path)
    } else {
        fs::delete_file(path)
    }
}

/// Creates a directory at `path` (`CreateDirectoryW`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn make_dir(path: fs::WideCStr<'_>) -> Result<(), WinError> {
    fs::create_directory(path)
}

/// Reads metadata for open file handle `file` (`GetFileInformationByHandle`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn stat(file: Handle) -> Result<fs::BY_HANDLE_FILE_INFORMATION, WinError> {
    let mut info = fs::BY_HANDLE_FILE_INFORMATION::default();
    // SAFETY: `info` is a live `BY_HANDLE_FILE_INFORMATION` written by `GetFileInformationByHandle`.
    foundation::check_bool(unsafe { fs::GetFileInformationByHandle(file, core::ptr::addr_of_mut!(info)) })?;
    Ok(info)
}

/// Reads one batch of `FILE_ID_BOTH_DIR_INFO` entries from directory handle `dir` into `buf`
/// (`GetFileInformationByHandleEx`). Returns `Ok(0)` when `ERROR_NO_MORE_FILES` is reached.
/// The buffer must be 8-byte aligned. Success gives the submitted capacity in bytes,
/// so stop at the first record with a zero `NextEntryOffset`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn list(dir: Handle, buf: &mut [u8], restart: bool) -> Result<usize, WinError> {
    let cap = clamp_usize_to_u32(buf.len());
    if cap == 0 {
        return Err(WinError(foundation::ERROR_INSUFFICIENT_BUFFER));
    }
    if buf.as_ptr().addr() & (align_of::<fs::FILE_ID_BOTH_DIR_INFO>() - 1) != 0 {
        return Err(WinError(foundation::ERROR_INVALID_PARAMETER));
    }
    let class = if restart {
        fs::FileIdBothDirectoryRestartInfo
    } else {
        fs::FileIdBothDirectoryInfo
    };
    // SAFETY: the checked 8-byte aligned buffer has at least cap writable bytes
    // for either directory class and stays exclusively borrowed through the call.
    let ok = unsafe { fs::GetFileInformationByHandleEx(dir, class, buf.as_mut_ptr().cast(), cap) };
    if ok.is_true() {
        return Ok(u32_to_usize(cap));
    }
    let err = WinError::last();
    if err.code() == foundation::ERROR_NO_MORE_FILES {
        Ok(0)
    } else {
        Err(err)
    }
}

/// Zero-copy ReFS/Dev Drive block clone (`FSCTL_DUPLICATE_EXTENTS_TO_FILE`).
/// Never falls back to copying bytes (Rule 3): returns the kernel's `WinError` if unsupported.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn clone_file(
    source: Handle,
    target: Handle,
    source_offset: u64,
    target_offset: u64,
    byte_count: u64,
) -> Result<(), WinError> {
    fs::duplicate_extents(source, target, source_offset, target_offset, byte_count)
}

/// Reserves `bytes` of virtual address space (`VirtualAlloc(MEM_RESERVE, PAGE_NOACCESS)`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn reserve(bytes: usize) -> Result<NonNull<c_void>, WinError> {
    // SAFETY: null base allocates a brand-new uncommitted reservation with no prior references.
    let base = unsafe {
        memory::VirtualAlloc(core::ptr::null(), bytes, memory::MEM_RESERVE, memory::PAGE_NOACCESS)
    };
    NonNull::new(base).ok_or_else(WinError::last)
}

/// Commits `bytes` inside an existing reservation at `address` with `prot` (`VirtualAlloc(MEM_COMMIT)`).
///
/// # Safety
///
/// The caller owns all pages touched by the range, including partially covered pages,
/// in one reservation. All live references and concurrent accesses must permit `prot`.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn commit(
    address: NonNull<c_void>,
    bytes: usize,
    prot: memory::Protect,
) -> Result<NonNull<c_void>, WinError> {
    // SAFETY: caller upholds reservation ownership and protection compatibility.
    let base = unsafe {
        memory::VirtualAlloc(address.as_ptr(), bytes, memory::MEM_COMMIT, prot.bits())
    };
    NonNull::new(base).ok_or_else(WinError::last)
}

/// Releases an entire virtual reservation at `address` (`VirtualFree(MEM_RELEASE)`).
///
/// # Safety
///
/// `address` must be the exact base address returned by [`reserve`] / `VirtualAlloc`, and no live
/// references, pending I/O or concurrent accesses may use any part of the reservation
/// during or after release.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn release(address: NonNull<c_void>) -> Result<(), WinError> {
    // SAFETY: caller owns the reservation and guarantees no live references remain.
    foundation::check_bool(unsafe { memory::VirtualFree(address.as_ptr(), 0, memory::MEM_RELEASE) })
}

/// Unmaps/releases a virtual memory reservation at `address` (`VirtualFree(MEM_RELEASE)`).
/// For file-backed `MapViewOfFile` views, use [`memory::unmap_view`].
///
/// # Safety
///
/// Same contract as [`release`].
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn unmap(address: NonNull<c_void>) -> Result<(), WinError> {
    // SAFETY: delegates to `release` under identical caller contract.
    unsafe { release(address) }
}

/// Changes page protection of `[address, address + bytes)` (`VirtualProtect`), returning prior flags.
///
/// # Safety
///
/// The caller owns all committed pages touched, including partially covered pages,
/// in one reservation. All live references and concurrent accesses must permit `prot`.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn protect(
    address: NonNull<c_void>,
    bytes: usize,
    prot: memory::Protect,
) -> Result<memory::PAGE_PROTECTION_FLAGS, WinError> {
    let mut old: memory::PAGE_PROTECTION_FLAGS = 0;
    // SAFETY: caller covers the page-rounded range and protection change. The
    // exclusive output word receives the first page's flags on success.
    foundation::check_bool(unsafe {
        memory::VirtualProtect(address.as_ptr(), bytes, prot.bits(), core::ptr::addr_of_mut!(old))
    })?;
    Ok(old)
}

/// Parks the calling thread while `*word == expected`, up to `timeout_ms` (`WaitOnAddress`).
/// Recheck the condition after a wake, which can be spurious. Synchronize published
/// data through atomic operations on the word independently of this wait.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn park(word: &AtomicU32, expected: u32, timeout_ms: u32) -> Result<ParkOutcome, WinError> {
    // SAFETY: `word` is an aligned live 4-byte atomic and `expected` is a live 4-byte stack value;
    // `WaitOnAddress` reads both for the duration of the call only.
    let ok = unsafe {
        threading::WaitOnAddress(
            word.as_ptr().cast(),
            core::ptr::addr_of!(expected).cast(),
            size_of::<u32>(),
            timeout_ms,
        )
    };
    if ok.is_true() {
        return Ok(ParkOutcome::Woken);
    }
    let err = WinError::last();
    if err.code() == foundation::ERROR_TIMEOUT {
        Ok(ParkOutcome::TimedOut)
    } else {
        Err(err)
    }
}

/// Wakes one thread parked on `word` (`WakeByAddressSingle`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn unpark(word: &AtomicU32) {
    // SAFETY: `WakeByAddressSingle` only hashes the address and wakes one waiter; it never
    // dereferences `word`.
    unsafe { threading::WakeByAddressSingle(word.as_ptr().cast()) }
}

/// Wakes all threads parked on `word` (`WakeByAddressAll`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn unpark_all(word: &AtomicU32) {
    // SAFETY: `WakeByAddressAll` only hashes the address and wakes waiters; it never dereferences `word`.
    unsafe { threading::WakeByAddressAll(word.as_ptr().cast()) }
}

/// Creates a new I/O completion port (`CreateIoCompletionPort`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn completion_port(threads: u32) -> Result<OwnedHandle, WinError> {
    let raw = io::create_completion_port(threads)?;
    // SAFETY: `create_completion_port` returned a fresh handle owned by this caller.
    Ok(unsafe { OwnedHandle::from_raw(raw) })
}

/// Queries a child with query and synchronization access. Returns `Ok(None)`
/// while running and `Ok(Some(code))` once exited, including exit code 259.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn child_exit(process: Handle) -> Result<Option<u32>, WinError> {
    threading::process_exit_code(process)
}

/// Reads the monotonic (`QueryPerformanceCounter`) or UTC wall (`GetSystemTimePreciseAsFileTime`)
/// clock as a [`crate::Timespec`].
#[blaze::noalloc]
#[blaze::nopanic]
pub fn clock(kind: ClockKind) -> Result<crate::Timespec, WinError> {
    match kind {
        ClockKind::Monotonic => {
            let ticks = system::query_performance_counter()?;
            let freq = system::query_performance_frequency()?;
            match crate::win_pure::qpc_to_timespec(ticks, freq) {
                Some(ts) => Ok(ts),
                None => Err(WinError(foundation::ERROR_INVALID_FUNCTION)),
            }
        }
        ClockKind::Wall => {
            let ft = system::system_time_precise();
            Ok(crate::win_pure::filetime_to_unix_timespec(ft.dwLowDateTime, ft.dwHighDateTime))
        }
    }
}

/// Sleeps until monotonic `deadline` (one bounded `Sleep` step for the remaining milliseconds,
/// capped below `INFINITE`; returns immediately if `now >= deadline`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sleep_until(deadline: crate::Timespec) -> Result<(), WinError> {
    let now = clock(ClockKind::Monotonic)?;
    if now.sec > deadline.sec || (now.sec == deadline.sec && now.nsec >= deadline.nsec) {
        return Ok(());
    }
    let mut d_sec = deadline.sec.saturating_sub(now.sec);
    let mut d_nsec = deadline.nsec.saturating_sub(now.nsec);
    if d_nsec < 0 {
        d_sec = d_sec.saturating_sub(1);
        d_nsec = d_nsec.saturating_add(1_000_000_000);
    }
    let ms_u64 = u64::from_ne_bytes(d_sec.to_ne_bytes())
        .saturating_mul(1_000)
        .saturating_add(u64::from_ne_bytes(d_nsec.to_ne_bytes()).saturating_add(999_999) / 1_000_000);
    let max_ms = u64::from(threading::INFINITE.wrapping_sub(1));
    let bounded_ms = if ms_u64 > max_ms { max_ms } else { ms_u64 };
    let [b0, b1, b2, b3, ..] = bounded_ms.to_le_bytes();
    threading::sleep(u32::from_le_bytes([b0, b1, b2, b3]));
    Ok(())
}

/// Spawns a child process via `CreateProcessW`.
///
/// # Safety
///
/// `command_line` (if non-null) must point to a mutable NUL-terminated UTF-16 buffer (`CreateProcessW`
/// modifies it in place) exclusively accessible throughout the call and disjoint from all
/// inputs. Supply at least one of application and command line. Keep `startup` and all
/// nested pointers valid with the required access for the call, including the extended
/// structure and attribute list when `EXTENDED_STARTUPINFO_PRESENT` is set.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn spawn(
    application: Option<fs::WideCStr<'_>>,
    command_line: PWSTR,
    current_dir: Option<fs::WideCStr<'_>>,
    flags: threading::PROCESS_CREATION_FLAGS,
    inherit_handles: bool,
    startup: *const threading::STARTUPINFOW,
) -> Result<SpawnedProcess, WinError> {
    let app_ptr = match application {
        Some(p) => p.as_ptr(),
        None => core::ptr::null(),
    };
    let dir_ptr = match current_dir {
        Some(p) => p.as_ptr(),
        None => core::ptr::null(),
    };
    let mut pi = threading::PROCESS_INFORMATION {
        hProcess: Handle::NULL,
        hThread: Handle::NULL,
        dwProcessId: 0,
        dwThreadId: 0,
    };
    // SAFETY: caller upholds `command_line` mutability and `startup` layout; `app_ptr` and
    // `dir_ptr` are valid NUL-terminated UTF-16 or null; `pi` is a live output struct.
    foundation::check_bool(unsafe {
        threading::CreateProcessW(
            app_ptr,
            command_line,
            core::ptr::null(),
            core::ptr::null(),
            Bool::from(inherit_handles),
            flags,
            core::ptr::null(),
            dir_ptr,
            startup,
            core::ptr::addr_of_mut!(pi),
        )
    })?;
    // SAFETY: `CreateProcessW` succeeded and returned newly created process and thread handles.
    let (process, thread) = unsafe {
        (OwnedHandle::from_raw(pi.hProcess), OwnedHandle::from_raw(pi.hThread))
    };
    Ok(SpawnedProcess { process, thread, pid: pi.dwProcessId, tid: pi.dwThreadId })
}

/// Terminates the calling process immediately with `code` (`ExitProcess`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn exit(code: u32) -> ! {
    threading::exit_process(code)
}

/// Fills `out` with cryptographic random bytes from `bcryptprimitives::ProcessPrng`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn random(out: &mut [u8]) -> Result<(), WinError> {
    security::process_prng(out)
}

/// Creates a non-inheritable Winsock socket (`WSASocketW`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn socket(af: i32, kind: i32, protocol: i32, overlapped: bool) -> Result<OwnedSocket, WinError> {
    let mut flags = net::WSA_FLAG_NO_HANDLE_INHERIT;
    if overlapped {
        flags |= net::WSA_FLAG_OVERLAPPED;
    }
    // SAFETY: plain integer arguments and null `WSAPROTOCOL_INFOW`.
    let raw = unsafe { net::WSASocketW(af, kind, protocol, core::ptr::null(), 0, flags) };
    if raw == Socket::INVALID {
        return Err(WinError::last_socket());
    }
    // SAFETY: `WSASocketW` returned a newly created owned socket handle.
    Ok(unsafe { OwnedSocket::from_raw(raw) })
}

/// Connects `sock` to the socket address at `addr` (`addr_len` bytes).
///
/// # Safety
///
/// Keep `sock` open and `addr` aligned and readable for the call. The positive
/// byte count must describe a valid address for the socket family.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn connect(
    sock: Socket,
    addr: *const net::SOCKADDR,
    addr_len: i32,
) -> Result<(), WinError> {
    // SAFETY: the caller supplies a live socket and a matching readable address and size.
    if unsafe { net::connect(sock, addr, addr_len) } != 0 {
        return Err(WinError::last_socket());
    }
    Ok(())
}

/// Binds `sock` to the socket address at `addr` (`addr_len` bytes).
///
/// # Safety
///
/// Keep `sock` open and `addr` aligned and readable for the call. The positive
/// byte count must describe a valid address for the socket family.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn bind(
    sock: Socket,
    addr: *const net::SOCKADDR,
    addr_len: i32,
) -> Result<(), WinError> {
    // SAFETY: the caller supplies a live socket and a matching readable address and size.
    if unsafe { net::bind(sock, addr, addr_len) } != 0 {
        return Err(WinError::last_socket());
    }
    Ok(())
}

/// Marks `sock` as a passive listening socket (`listen`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn listen(sock: Socket, backlog: i32) -> Result<(), WinError> {
    // SAFETY: `listen` takes a socket handle and integer backlog; reads no caller memory.
    if unsafe { net::listen(sock, backlog) } != 0 {
        return Err(WinError::last_socket());
    }
    Ok(())
}

/// Accepts one pending connection on listening socket `sock` (`accept`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn accept(sock: Socket) -> Result<OwnedSocket, WinError> {
    // SAFETY: null address/length pointers omit peer address output.
    let raw = unsafe { net::accept(sock, core::ptr::null_mut(), core::ptr::null_mut()) };
    if raw == Socket::INVALID {
        return Err(WinError::last_socket());
    }
    // SAFETY: `accept` returned a newly created owned socket handle.
    Ok(unsafe { OwnedSocket::from_raw(raw) })
}

/// Sends bytes on connected socket `sock` (`send`, capped to `i32::MAX` per call).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn send(sock: Socket, buf: &[u8], flags: net::SEND_RECV_FLAGS) -> Result<usize, WinError> {
    let want = clamp_usize_to_i32(buf.len());
    // SAFETY: synchronous send only reads the clamped prefix during the call.
    let sent = unsafe { net::send(sock, buf.as_ptr(), want, flags) };
    if sent < 0 {
        return Err(WinError::last_socket());
    }
    if sent > want {
        return Err(WinError(foundation::ERROR_INVALID_DATA));
    }
    Ok(u32_to_usize(u32::from_ne_bytes(sent.to_ne_bytes())))
}

/// Receives bytes from connected socket `sock` (`recv`, capped to `i32::MAX` per call).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn receive(sock: Socket, buf: &mut [u8], flags: net::SEND_RECV_FLAGS) -> Result<usize, WinError> {
    let want = clamp_usize_to_i32(buf.len());
    // SAFETY: synchronous recv has exclusive access to the clamped prefix until return.
    let got = unsafe { net::recv(sock, buf.as_mut_ptr(), want, flags) };
    if got < 0 {
        return Err(WinError::last_socket());
    }
    if got > want {
        return Err(WinError(foundation::ERROR_INVALID_DATA));
    }
    Ok(u32_to_usize(u32::from_ne_bytes(got.to_ne_bytes())))
}

/// Shuts down send/receive halves of `sock` (`shutdown`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn shutdown(sock: Socket, how: net::WINSOCK_SHUTDOWN_HOW) -> Result<(), WinError> {
    // SAFETY: `shutdown` takes only a socket handle and direction code.
    if unsafe { net::shutdown(sock, how) } != 0 {
        return Err(WinError::last_socket());
    }
    Ok(())
}

/// Creates a non-inheritable anonymous byte pipe (`CreatePipe`), returning `(read, write)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn pipe(buffer_size: u32) -> Result<(OwnedHandle, OwnedHandle), WinError> {
    let (read, write) = io::create_pipe(buffer_size)?;
    // SAFETY: `create_pipe` returned two fresh handles owned by this caller.
    Ok(unsafe { (OwnedHandle::from_raw(read), OwnedHandle::from_raw(write)) })
}

#[cfg(test)]
mod tests {
    use super::{GUID, Handle, UNBUILT, WinError, foundation, list};

    #[test]
    fn list_rejects_misaligned_records_before_querying_the_handle() {
        #[repr(align(8))]
        struct Aligned([u8; 256]);
        let mut buf = Aligned([0; 256]);
        assert_eq!(
            list(Handle::NULL, &mut buf.0[1..], true),
            Err(WinError(foundation::ERROR_INVALID_PARAMETER))
        );
    }

    #[test]
    fn no_sys_md_operations_remain_unbuilt() {
        assert!(UNBUILT.is_empty());
    }

    /// WSAID_CONNECTEX (mswsock.h) is `{25a207b9-ddf3-4660-8ee9-76e58c74063e}`.
    #[test]
    fn a_guid_is_made_from_its_written_form() {
        let connect_ex = GUID::from_u128(0x25a207b9_ddf3_4660_8ee9_76e58c74063e);
        assert_eq!(
            (connect_ex.data1, connect_ex.data2, connect_ex.data3, connect_ex.data4),
            (0x25a2_07b9, 0xddf3, 0x4660, [0x8e, 0xe9, 0x76, 0xe5, 0x8c, 0x74, 0x06, 0x3e])
        );
    }
}
