//! `Win32::System::Threading` and `Win32::System::JobObjects`: processes and their start-up
//! records, waits, fibers, thread-pool waits, NUMA, and the job objects a child runs in.

use core::ffi::c_void;
use core::mem::{align_of, size_of, size_of_val};

use super::{
    Bool, Handle, PCWSTR, PWSTR, WinError,
    foundation::{WAIT_ABANDONED, WAIT_EVENT, WAIT_FAILED, WAIT_OBJECT_0, WAIT_TIMEOUT},
    security::{SECURITY_ATTRIBUTES, TOKEN_ACCESS_MASK},
};

/// `PROCESS_CREATION_FLAGS`: `CreateProcessW`'s `dwCreationFlags`.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_CREATION_FLAGS
pub type PROCESS_CREATION_FLAGS = u32;
/// `STARTUPINFOW_FLAGS`: `STARTUPINFOW::dwFlags`.
///
/// replaces windows_sys::Win32::System::Threading::STARTUPINFOW_FLAGS
pub type STARTUPINFOW_FLAGS = u32;
/// `WORKER_THREAD_FLAGS`: `RegisterWaitForSingleObject`'s flags.
///
/// replaces windows_sys::Win32::System::Threading::WORKER_THREAD_FLAGS
pub type WORKER_THREAD_FLAGS = u32;
/// WinBase.h: ProcThreadAttributeValue(ProcThreadAttributeJobList, FALSE, TRUE, FALSE).
pub const PROC_THREAD_ATTRIBUTE_JOB_LIST: usize = 0x0002_000d;
/// WinBase.h: opt out of resources granted to ALL APPLICATION PACKAGES (LPAC).
const PROC_THREAD_ATTRIBUTE_ALL_APPLICATION_PACKAGES_POLICY: usize = 0x0002_000f;
const PROCESS_CREATION_ALL_APPLICATION_PACKAGES_OPT_OUT: u32 = 1;

/// `LPPROC_THREAD_ATTRIBUTE_LIST`: an opaque attribute list the caller allocates (a pointer to
/// memory, not a kernel handle).
///
/// replaces windows_sys::Win32::System::Threading::LPPROC_THREAD_ATTRIBUTE_LIST
pub type LPPROC_THREAD_ATTRIBUTE_LIST = *mut c_void;
/// `LPFIBER_START_ROUTINE` (winbase.h): a fiber's entry.
///
/// replaces windows_sys::Win32::System::Threading::LPFIBER_START_ROUTINE
// SAFETY: the fiber entry uses WINAPI and receives its original opaque parameter.
pub type LPFIBER_START_ROUTINE = Option<unsafe extern "system" fn(lpfiberparameter: *mut c_void)>;
/// `WAITORTIMERCALLBACK` (winnt.h): a thread-pool wait's callback; the `BOOLEAN` is whether
/// the wait timed out.
///
/// replaces windows_sys::Win32::System::Threading::WAITORTIMERCALLBACK
// SAFETY: CALLBACK uses the system ABI. The timeout flag is TRUE or FALSE (one-byte BOOLEAN).
pub type WAITORTIMERCALLBACK = Option<unsafe extern "system" fn(param0: *mut c_void, param1: bool)>;
/// `JOB_OBJECT_LIMIT`: `JOBOBJECT_BASIC_LIMIT_INFORMATION::LimitFlags`.
///
/// replaces windows_sys::Win32::System::JobObjects::JOB_OBJECT_LIMIT
pub type JOB_OBJECT_LIMIT = u32;
/// `JOBOBJECTINFOCLASS`: which record `Query`/`SetInformationJobObject` read or write.
///
/// replaces windows_sys::Win32::System::JobObjects::JOBOBJECTINFOCLASS
pub type JOBOBJECTINFOCLASS = i32;

/// `CREATE_SUSPENDED` (4).
///
/// replaces windows_sys::Win32::System::Threading::CREATE_SUSPENDED
pub const CREATE_SUSPENDED: PROCESS_CREATION_FLAGS = 4u32;
/// `DETACHED_PROCESS` (`0x8`): the child does not inherit the parent's console.
///
/// replaces windows_sys::Win32::System::Threading::DETACHED_PROCESS
pub const DETACHED_PROCESS: PROCESS_CREATION_FLAGS = 8u32;
/// `CREATE_NEW_PROCESS_GROUP` (`0x200`): the child is the root of a new console process group.
///
/// replaces windows_sys::Win32::System::Threading::CREATE_NEW_PROCESS_GROUP
pub const CREATE_NEW_PROCESS_GROUP: PROCESS_CREATION_FLAGS = 512u32;
/// `CREATE_UNICODE_ENVIRONMENT` (`0x400`): the environment block is UTF-16.
///
/// replaces windows_sys::Win32::System::Threading::CREATE_UNICODE_ENVIRONMENT
pub const CREATE_UNICODE_ENVIRONMENT: PROCESS_CREATION_FLAGS = 1024u32;
/// `EXTENDED_STARTUPINFO_PRESENT` (`0x80000`): the start-up record is a [`STARTUPINFOEXW`].
///
/// replaces windows_sys::Win32::System::Threading::EXTENDED_STARTUPINFO_PRESENT
pub const EXTENDED_STARTUPINFO_PRESENT: PROCESS_CREATION_FLAGS = 524288u32;
/// `CREATE_NO_WINDOW` (`0x8000000`).
///
/// replaces windows_sys::Win32::System::Threading::CREATE_NO_WINDOW
pub const CREATE_NO_WINDOW: PROCESS_CREATION_FLAGS = 134217728u32;
/// `STARTF_USESTDHANDLES` (`0x100`): the `hStd*` fields are the child's standard handles.
///
/// replaces windows_sys::Win32::System::Threading::STARTF_USESTDHANDLES
pub const STARTF_USESTDHANDLES: STARTUPINFOW_FLAGS = 256u32;
/// `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` (`0x20002`): the only handles a child inherits.
///
/// replaces windows_sys::Win32::System::Threading::PROC_THREAD_ATTRIBUTE_HANDLE_LIST
pub const PROC_THREAD_ATTRIBUTE_HANDLE_LIST: u32 = 131074u32;
/// `PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES` (`0x20009`): binds an AppContainer
/// [`super::confine::SECURITY_CAPABILITIES`] record to a spawned child process.
///
/// replaces windows_sys::Win32::System::Threading::PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES
pub const PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES: usize = 0x0002_0009;
/// `WT_EXECUTEONLYONCE` (8): the wait's callback runs once.
///
/// replaces windows_sys::Win32::System::Threading::WT_EXECUTEONLYONCE
pub const WT_EXECUTEONLYONCE: WORKER_THREAD_FLAGS = 8u32;
/// `STILL_ACTIVE` (`STATUS_PENDING` = 259): what `GetExitCodeProcess` writes while a process is
/// still running.
pub const STILL_ACTIVE: u32 = 259u32;

/// `INFINITE` (`0xFFFFFFFF`): a wait with no timeout.
///
/// replaces windows_sys::Win32::System::Threading::INFINITE
pub const INFINITE: u32 = 4294967295u32;

/// `PROCESS_ACCESS_RIGHTS`: what `OpenProcess` asks of a process.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_ACCESS_RIGHTS
pub type PROCESS_ACCESS_RIGHTS = u32;
/// `PROCESS_TERMINATE` (1).
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_TERMINATE
pub const PROCESS_TERMINATE: PROCESS_ACCESS_RIGHTS = 1u32;
/// `PROCESS_VM_OPERATION` (8): change the process's address space (`VirtualAlloc2`,
/// `VirtualProtectEx`, `MapViewOfFile3`).
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_VM_OPERATION
pub const PROCESS_VM_OPERATION: PROCESS_ACCESS_RIGHTS = 8u32;
/// `PROCESS_VM_READ` (16): `ReadProcessMemory`.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_VM_READ
pub const PROCESS_VM_READ: PROCESS_ACCESS_RIGHTS = 16u32;
/// `PROCESS_VM_WRITE` (32): `WriteProcessMemory`.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_VM_WRITE
pub const PROCESS_VM_WRITE: PROCESS_ACCESS_RIGHTS = 32u32;
/// `PROCESS_DUP_HANDLE` (64): duplicate handles into or out of the process.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_DUP_HANDLE
pub const PROCESS_DUP_HANDLE: PROCESS_ACCESS_RIGHTS = 64u32;
/// `PROCESS_QUERY_INFORMATION` (`0x400`).
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_QUERY_INFORMATION
pub const PROCESS_QUERY_INFORMATION: PROCESS_ACCESS_RIGHTS = 1024u32;
/// `PROCESS_QUERY_LIMITED_INFORMATION` (`0x1000`): enough for `OpenProcessToken`'s query.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_QUERY_LIMITED_INFORMATION
pub const PROCESS_QUERY_LIMITED_INFORMATION: PROCESS_ACCESS_RIGHTS = 4096u32;
/// `PROCESS_SYNCHRONIZE` (`0x100000`): wait for the process to end.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_SYNCHRONIZE
pub const PROCESS_SYNCHRONIZE: PROCESS_ACCESS_RIGHTS = 1048576u32;

/// `JOB_OBJECT_LIMIT_ACTIVE_PROCESS` (8).
///
/// replaces windows_sys::Win32::System::JobObjects::JOB_OBJECT_LIMIT_ACTIVE_PROCESS
pub const JOB_OBJECT_LIMIT_ACTIVE_PROCESS: JOB_OBJECT_LIMIT = 8u32;
/// `JOB_OBJECT_LIMIT_JOB_MEMORY` (`0x200`).
///
/// replaces windows_sys::Win32::System::JobObjects::JOB_OBJECT_LIMIT_JOB_MEMORY
pub const JOB_OBJECT_LIMIT_JOB_MEMORY: JOB_OBJECT_LIMIT = 512u32;
/// `JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION` (`0x400`).
///
/// replaces windows_sys::Win32::System::JobObjects::JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION
pub const JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION: JOB_OBJECT_LIMIT = 1024u32;
/// `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` (`0x2000`).
///
/// replaces windows_sys::Win32::System::JobObjects::JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
pub const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: JOB_OBJECT_LIMIT = 8192u32;
/// `JobObjectAssociateCompletionPortInformation` (7).
///
/// replaces windows_sys::Win32::System::JobObjects::JobObjectAssociateCompletionPortInformation
pub const JobObjectAssociateCompletionPortInformation: JOBOBJECTINFOCLASS = 7i32;
/// `JobObjectExtendedLimitInformation` (9).
///
/// replaces windows_sys::Win32::System::JobObjects::JobObjectExtendedLimitInformation
pub const JobObjectExtendedLimitInformation: JOBOBJECTINFOCLASS = 9i32;

/// `PROCESS_INFORMATION` (processthreadsapi.h): what `CreateProcessW` writes: the child's
/// process and first thread, both handles the caller now owns.
///
/// replaces windows_sys::Win32::System::Threading::PROCESS_INFORMATION
#[derive(Clone, Copy)]
#[repr(C)]
pub struct PROCESS_INFORMATION {
    pub hProcess: Handle,
    pub hThread: Handle,
    pub dwProcessId: u32,
    pub dwThreadId: u32,
}

/// `STARTUPINFOW` (processthreadsapi.h): a child's start-up record.
///
/// replaces windows_sys::Win32::System::Threading::STARTUPINFOW
#[derive(Clone, Copy)]
#[repr(C)]
pub struct STARTUPINFOW {
    pub cb: u32,
    pub lpReserved: PWSTR,
    pub lpDesktop: PWSTR,
    pub lpTitle: PWSTR,
    pub dwX: u32,
    pub dwY: u32,
    pub dwXSize: u32,
    pub dwYSize: u32,
    pub dwXCountChars: u32,
    pub dwYCountChars: u32,
    pub dwFillAttribute: u32,
    pub dwFlags: STARTUPINFOW_FLAGS,
    pub wShowWindow: u16,
    pub cbReserved2: u16,
    pub lpReserved2: *mut u8,
    pub hStdInput: Handle,
    pub hStdOutput: Handle,
    pub hStdError: Handle,
}

/// `STARTUPINFOEXW` (winbase.h): the start-up record with an attribute list.
///
/// replaces windows_sys::Win32::System::Threading::STARTUPINFOEXW
#[derive(Clone, Copy)]
#[repr(C)]
pub struct STARTUPINFOEXW {
    pub StartupInfo: STARTUPINFOW,
    pub lpAttributeList: LPPROC_THREAD_ATTRIBUTE_LIST,
}

/// `IO_COUNTERS` (winnt.h).
///
/// replaces windows_sys::Win32::System::Threading::IO_COUNTERS
#[derive(Clone, Copy)]
#[repr(C)]
pub struct IO_COUNTERS {
    pub ReadOperationCount: u64,
    pub WriteOperationCount: u64,
    pub OtherOperationCount: u64,
    pub ReadTransferCount: u64,
    pub WriteTransferCount: u64,
    pub OtherTransferCount: u64,
}

/// `JOBOBJECT_ASSOCIATE_COMPLETION_PORT` (winnt.h): the port a job posts its messages to.
///
/// replaces windows_sys::Win32::System::JobObjects::JOBOBJECT_ASSOCIATE_COMPLETION_PORT
#[derive(Clone, Copy)]
#[repr(C)]
pub struct JOBOBJECT_ASSOCIATE_COMPLETION_PORT {
    pub CompletionKey: *mut c_void,
    pub CompletionPort: Handle,
}

/// `JOBOBJECT_BASIC_LIMIT_INFORMATION` (winnt.h).
///
/// replaces windows_sys::Win32::System::JobObjects::JOBOBJECT_BASIC_LIMIT_INFORMATION
#[derive(Clone, Copy)]
#[repr(C)]
pub struct JOBOBJECT_BASIC_LIMIT_INFORMATION {
    pub PerProcessUserTimeLimit: i64,
    pub PerJobUserTimeLimit: i64,
    pub LimitFlags: JOB_OBJECT_LIMIT,
    pub MinimumWorkingSetSize: usize,
    pub MaximumWorkingSetSize: usize,
    pub ActiveProcessLimit: u32,
    pub Affinity: usize,
    pub PriorityClass: u32,
    pub SchedulingClass: u32,
}

/// `JOBOBJECT_EXTENDED_LIMIT_INFORMATION` (winnt.h).
///
/// replaces windows_sys::Win32::System::JobObjects::JOBOBJECT_EXTENDED_LIMIT_INFORMATION
#[derive(Clone, Copy)]
#[repr(C)]
pub struct JOBOBJECT_EXTENDED_LIMIT_INFORMATION {
    pub BasicLimitInformation: JOBOBJECT_BASIC_LIMIT_INFORMATION,
    pub IoInfo: IO_COUNTERS,
    pub ProcessMemoryLimit: usize,
    pub JobMemoryLimit: usize,
    pub PeakProcessMemoryUsed: usize,
    pub PeakJobMemoryUsed: usize,
}

// winnt.h: the same on every Windows target.
const _: () = {
    assert!(size_of::<IO_COUNTERS>() == 48 && align_of::<IO_COUNTERS>() == 8);
};

// processthreadsapi.h, winbase.h and winnt.h, x86-64 and arm64 Windows (LLP64, 8-byte
// pointers and `SIZE_T`): identical.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const _: () = {
    assert!(size_of::<PROCESS_INFORMATION>() == 24 && align_of::<PROCESS_INFORMATION>() == 8);
    assert!(core::mem::offset_of!(PROCESS_INFORMATION, hProcess) == 0);
    assert!(core::mem::offset_of!(PROCESS_INFORMATION, hThread) == 8);
    assert!(core::mem::offset_of!(PROCESS_INFORMATION, dwProcessId) == 16);
    assert!(core::mem::offset_of!(PROCESS_INFORMATION, dwThreadId) == 20);
    assert!(size_of::<STARTUPINFOW>() == 104 && align_of::<STARTUPINFOW>() == 8);
    assert!(core::mem::offset_of!(STARTUPINFOW, cb) == 0);
    assert!(core::mem::offset_of!(STARTUPINFOW, lpReserved) == 8);
    assert!(core::mem::offset_of!(STARTUPINFOW, dwFlags) == 60);
    assert!(core::mem::offset_of!(STARTUPINFOW, wShowWindow) == 64);
    assert!(core::mem::offset_of!(STARTUPINFOW, lpReserved2) == 72);
    assert!(core::mem::offset_of!(STARTUPINFOW, hStdInput) == 80);
    assert!(core::mem::offset_of!(STARTUPINFOW, hStdOutput) == 88);
    assert!(core::mem::offset_of!(STARTUPINFOW, hStdError) == 96);
    assert!(size_of::<STARTUPINFOEXW>() == 112 && align_of::<STARTUPINFOEXW>() == 8);
    assert!(core::mem::offset_of!(STARTUPINFOEXW, lpAttributeList) == 104);
    assert!(size_of::<JOBOBJECT_ASSOCIATE_COMPLETION_PORT>() == 16);
    assert!(core::mem::offset_of!(JOBOBJECT_ASSOCIATE_COMPLETION_PORT, CompletionKey) == 0);
    assert!(core::mem::offset_of!(JOBOBJECT_ASSOCIATE_COMPLETION_PORT, CompletionPort) == 8);
    assert!(size_of::<JOBOBJECT_BASIC_LIMIT_INFORMATION>() == 64);
    assert!(align_of::<JOBOBJECT_BASIC_LIMIT_INFORMATION>() == 8);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, LimitFlags) == 16);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, MinimumWorkingSetSize) == 24);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, ActiveProcessLimit) == 40);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, Affinity) == 48);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, PriorityClass) == 56);
    assert!(core::mem::offset_of!(JOBOBJECT_BASIC_LIMIT_INFORMATION, SchedulingClass) == 60);
    assert!(size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() == 144);
    assert!(core::mem::offset_of!(JOBOBJECT_EXTENDED_LIMIT_INFORMATION, IoInfo) == 64);
    assert!(core::mem::offset_of!(JOBOBJECT_EXTENDED_LIMIT_INFORMATION, ProcessMemoryLimit) == 112);
    assert!(core::mem::offset_of!(JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JobMemoryLimit) == 120);
    assert!(core::mem::offset_of!(JOBOBJECT_EXTENDED_LIMIT_INFORMATION, PeakProcessMemoryUsed) == 128);
    assert!(core::mem::offset_of!(JOBOBJECT_EXTENDED_LIMIT_INFORMATION, PeakJobMemoryUsed) == 136);
};

/// Psapi.h PROCESS_MEMORY_COUNTERS. Only the peak working set is read.
#[repr(C)]
struct ProcessMemoryCounters {
    cb: u32,
    page_faults: u32,
    peak_working_set: usize,
    remaining: [usize; 7],
}

#[link(name = "kernel32", kind = "raw-dylib")]
// SAFETY: kernel32 uses WINAPI, DWORD/BOOL are 32 bits, and SIZE_T and handles are
// pointer-sized. Callers supply live records, locks and callback contexts as required.
unsafe extern "system" {
    fn K32GetProcessMemoryInfo(process: Handle, counters: *mut ProcessMemoryCounters, bytes: u32) -> Bool;
    /// `CreateProcessW` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::CreateProcessW
    pub fn CreateProcessW(
        lpapplicationname: PCWSTR,
        lpcommandline: PWSTR,
        lpprocessattributes: *const SECURITY_ATTRIBUTES,
        lpthreadattributes: *const SECURITY_ATTRIBUTES,
        binherithandles: Bool,
        dwcreationflags: PROCESS_CREATION_FLAGS,
        lpenvironment: *const c_void,
        lpcurrentdirectory: PCWSTR,
        lpstartupinfo: *const STARTUPINFOW,
        lpprocessinformation: *mut PROCESS_INFORMATION,
    ) -> Bool;
    /// `GetCurrentProcess` (processthreadsapi.h): the pseudo-handle -1, never closed.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetCurrentProcess
    pub fn GetCurrentProcess() -> Handle;
    /// `GetCurrentProcessId` (processthreadsapi.h): the calling process's PID.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetCurrentProcessId
    pub fn GetCurrentProcessId() -> u32;
    /// `ExitProcess` (processthreadsapi.h): terminates the calling process and all its threads.
    ///
    /// replaces windows_sys::Win32::System::Threading::ExitProcess
    pub fn ExitProcess(uexitcode: u32) -> !;
    /// `GetExitCodeProcess` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::GetExitCodeProcess
    pub fn GetExitCodeProcess(hprocess: Handle, lpexitcode: *mut u32) -> Bool;
    /// `GetProcessId` (processthreadsapi.h): 0 on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetProcessId
    pub fn GetProcessId(process: Handle) -> u32;
    /// `TerminateProcess` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::TerminateProcess
    pub fn TerminateProcess(hprocess: Handle, uexitcode: u32) -> Bool;
    /// `ResumeThread` (processthreadsapi.h): the previous suspend count, `u32::MAX` on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::ResumeThread
    pub fn ResumeThread(hthread: Handle) -> u32;
    /// `InitializeProcThreadAttributeList` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::InitializeProcThreadAttributeList
    pub fn InitializeProcThreadAttributeList(
        lpattributelist: LPPROC_THREAD_ATTRIBUTE_LIST,
        dwattributecount: u32,
        dwflags: u32,
        lpsize: *mut usize,
    ) -> Bool;
    /// `UpdateProcThreadAttribute` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::UpdateProcThreadAttribute
    pub fn UpdateProcThreadAttribute(
        lpattributelist: LPPROC_THREAD_ATTRIBUTE_LIST,
        dwflags: u32,
        attribute: usize,
        lpvalue: *const c_void,
        cbsize: usize,
        lppreviousvalue: *mut c_void,
        lpreturnsize: *const usize,
    ) -> Bool;
    /// `DeleteProcThreadAttributeList` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::DeleteProcThreadAttributeList
    pub fn DeleteProcThreadAttributeList(lpattributelist: LPPROC_THREAD_ATTRIBUTE_LIST);
    /// `WaitForSingleObject` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::WaitForSingleObject
    pub fn WaitForSingleObject(hhandle: Handle, dwmilliseconds: u32) -> WAIT_EVENT;
    /// `Sleep` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::Sleep
    pub fn Sleep(dwmilliseconds: u32);
    /// `SwitchToThread` (processthreadsapi.h): yields execution to another thread ready to run on
    /// the current processor; returns nonzero if execution switched, zero if none was ready
    /// (does not set last error).
    ///
    /// replaces windows_sys::Win32::System::Threading::SwitchToThread
    pub fn SwitchToThread() -> Bool;
    /// `RegisterWaitForSingleObject` (winbase.h): a thread-pool wait on `hobject`.
    ///
    /// replaces windows_sys::Win32::System::Threading::RegisterWaitForSingleObject
    pub fn RegisterWaitForSingleObject(
        phnewwaitobject: *mut Handle,
        hobject: Handle,
        callback: WAITORTIMERCALLBACK,
        context: *const c_void,
        dwmilliseconds: u32,
        dwflags: WORKER_THREAD_FLAGS,
    ) -> Bool;
    /// `UnregisterWaitEx` (winbase.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::UnregisterWaitEx
    pub fn UnregisterWaitEx(waithandle: Handle, completionevent: Handle) -> Bool;
    /// `ConvertThreadToFiberEx` (winbase.h): the thread's fiber, null on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::ConvertThreadToFiberEx
    pub fn ConvertThreadToFiberEx(lpparameter: *const c_void, dwflags: u32) -> *mut c_void;
    /// `ConvertFiberToThread` (winbase.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::ConvertFiberToThread
    pub fn ConvertFiberToThread() -> Bool;
    /// `CreateFiberEx` (winbase.h): a new fiber, null on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::CreateFiberEx
    pub fn CreateFiberEx(
        dwstackcommitsize: usize,
        dwstackreservesize: usize,
        dwflags: u32,
        lpstartaddress: LPFIBER_START_ROUTINE,
        lpparameter: *const c_void,
    ) -> *mut c_void;
    /// `DeleteFiber` (winbase.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::DeleteFiber
    pub fn DeleteFiber(lpfiber: *const c_void);
    /// `SwitchToFiber` (winbase.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::SwitchToFiber
    pub fn SwitchToFiber(lpfiber: *const c_void);
    /// `IsThreadAFiber` (fibersapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::IsThreadAFiber
    pub fn IsThreadAFiber() -> Bool;
    /// `GetNumaHighestNodeNumber` (systemtopologyapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::GetNumaHighestNodeNumber
    pub fn GetNumaHighestNodeNumber(highestnodenumber: *mut u32) -> Bool;

    /// `CreateJobObjectW` (jobapi2.h): null on failure.
    ///
    /// replaces windows_sys::Win32::System::JobObjects::CreateJobObjectW
    pub fn CreateJobObjectW(lpjobattributes: *const SECURITY_ATTRIBUTES, lpname: PCWSTR) -> Handle;
    /// `AssignProcessToJobObject` (jobapi2.h).
    ///
    /// replaces windows_sys::Win32::System::JobObjects::AssignProcessToJobObject
    pub fn AssignProcessToJobObject(hjob: Handle, hprocess: Handle) -> Bool;
    /// `QueryInformationJobObject` (jobapi2.h).
    ///
    /// replaces windows_sys::Win32::System::JobObjects::QueryInformationJobObject
    pub fn QueryInformationJobObject(
        hjob: Handle,
        jobobjectinformationclass: JOBOBJECTINFOCLASS,
        lpjobobjectinformation: *mut c_void,
        cbjobobjectinformationlength: u32,
        lpreturnlength: *mut u32,
    ) -> Bool;
    /// `SetInformationJobObject` (jobapi2.h).
    ///
    /// replaces windows_sys::Win32::System::JobObjects::SetInformationJobObject
    pub fn SetInformationJobObject(
        hjob: Handle,
        jobobjectinformationclass: JOBOBJECTINFOCLASS,
        lpjobobjectinformation: *const c_void,
        cbjobobjectinformationlength: u32,
    ) -> Bool;
    /// `TerminateJobObject` (jobapi2.h).
    ///
    /// replaces windows_sys::Win32::System::JobObjects::TerminateJobObject
    pub fn TerminateJobObject(hjob: Handle, uexitcode: u32) -> Bool;

    /// `CreateEventW` (synchapi.h): [`Handle::NULL`] on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::CreateEventW
    pub fn CreateEventW(
        lpeventattributes: *const SECURITY_ATTRIBUTES,
        bmanualreset: Bool,
        binitialstate: Bool,
        lpname: PCWSTR,
    ) -> Handle;
    /// `SetEvent` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::SetEvent
    pub fn SetEvent(hevent: Handle) -> Bool;
    /// `WaitForMultipleObjects` (synchapi.h): `WAIT_OBJECT_0 + i` for the first signaled.
    ///
    /// replaces windows_sys::Win32::System::Threading::WaitForMultipleObjects
    pub fn WaitForMultipleObjects(
        ncount: u32,
        lphandles: *const Handle,
        bwaitall: Bool,
        dwmilliseconds: u32,
    ) -> WAIT_EVENT;
    /// `GetCurrentThreadId` (processthreadsapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::GetCurrentThreadId
    pub fn GetCurrentThreadId() -> u32;
    /// `OpenProcess` (processthreadsapi.h): [`Handle::NULL`] on failure.
    ///
    /// replaces windows_sys::Win32::System::Threading::OpenProcess
    pub fn OpenProcess(dwdesiredaccess: PROCESS_ACCESS_RIGHTS, binherithandle: Bool, dwprocessid: u32) -> Handle;
    /// `GetProcessTimes` (processthreadsapi.h): creation, exit, kernel, and user times in 100 ns ticks.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetProcessTimes
    pub fn GetProcessTimes(
        hprocess: Handle,
        lpcreationtime: *mut super::foundation::FILETIME,
        lpexittime: *mut super::foundation::FILETIME,
        lpkerneltime: *mut super::foundation::FILETIME,
        lpusertime: *mut super::foundation::FILETIME,
    ) -> Bool;
    /// `GetSystemTimes` (processthreadsapi.h): aggregate system idle, kernel (includes idle), and user times.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetSystemTimes
    pub fn GetSystemTimes(
        lpidletime: *mut super::foundation::FILETIME,
        lpkerneltime: *mut super::foundation::FILETIME,
        lpusertime: *mut super::foundation::FILETIME,
    ) -> Bool;
    /// `GetCurrentThreadStackLimits` (processthreadsapi.h): low and high bounds of the calling thread's stack.
    ///
    /// replaces windows_sys::Win32::System::Threading::GetCurrentThreadStackLimits
    pub fn GetCurrentThreadStackLimits(pulowlimit: *mut usize, puhighlimit: *mut usize);
    /// `AcquireSRWLockExclusive` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::AcquireSRWLockExclusive
    pub fn AcquireSRWLockExclusive(srwlock: *mut SRWLOCK);
    /// `ReleaseSRWLockExclusive` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::ReleaseSRWLockExclusive
    pub fn ReleaseSRWLockExclusive(srwlock: *mut SRWLOCK);
    /// `SleepConditionVariableSRW` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::SleepConditionVariableSRW
    pub fn SleepConditionVariableSRW(
        conditionvariable: *mut CONDITION_VARIABLE,
        srwlock: *mut SRWLOCK,
        dwmilliseconds: u32,
        flags: u32,
    ) -> Bool;
    /// `WakeConditionVariable` (synchapi.h).
    ///
    /// replaces windows_sys::Win32::System::Threading::WakeConditionVariable
    pub fn WakeConditionVariable(conditionvariable: *mut CONDITION_VARIABLE);
}

/// `SRWLOCK` (synchapi.h): pointer-sized zero-initialized slim reader/writer lock.
///
/// replaces windows_sys::Win32::System::Threading::SRWLOCK
#[repr(C)]
#[derive(Clone, Copy)]
pub struct SRWLOCK {
    pub Ptr: *mut c_void,
}

/// Zero-initializer for [`SRWLOCK`] (`SRWLOCK_INIT`).
pub const SRWLOCK_INIT: SRWLOCK = SRWLOCK { Ptr: core::ptr::null_mut() };

/// `CONDITION_VARIABLE` (synchapi.h): pointer-sized zero-initialized condition variable.
///
/// replaces windows_sys::Win32::System::Threading::CONDITION_VARIABLE
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CONDITION_VARIABLE {
    pub Ptr: *mut c_void,
}

/// Zero-initializer for [`CONDITION_VARIABLE`] (`CONDITION_VARIABLE_INIT`).
pub const CONDITION_VARIABLE_INIT: CONDITION_VARIABLE =
    CONDITION_VARIABLE { Ptr: core::ptr::null_mut() };

/// `GetCurrentThreadStackLimits`: returns `(low, high)` stack bounds for the calling thread.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn current_thread_stack_limits() -> (usize, usize) {
    let mut low = 0usize;
    let mut high = 0usize;
    // SAFETY: `low` and `high` are live stack outputs written by `GetCurrentThreadStackLimits`.
    unsafe { GetCurrentThreadStackLimits(core::ptr::addr_of_mut!(low), core::ptr::addr_of_mut!(high)) };
    (low, high)
}

// windows-sys links these through the API set the Win32 reference names (kernelbase's exports).
#[link(name = "api-ms-win-core-synch-l1-2-0", kind = "raw-dylib")]
// SAFETY: synchapi.h uses WINAPI and SIZE_T for the comparison width. Callers keep
// the addresses stable and supply matching 1, 2, 4 or 8 byte operands for the wait.
unsafe extern "system" {
    /// `WaitOnAddress` (synchapi.h): sleeps while the `addresssize` bytes at `address` equal
    /// those at `compareaddress`, until woken or the time runs out (false, `ERROR_TIMEOUT`).
    ///
    /// replaces windows_sys::Win32::System::Threading::WaitOnAddress
    pub fn WaitOnAddress(
        address: *const c_void,
        compareaddress: *const c_void,
        addresssize: usize,
        dwmilliseconds: u32,
    ) -> Bool;
    /// `WakeByAddressSingle` (synchapi.h): wakes one thread waiting in `WaitOnAddress` on `address`.
    ///
    /// replaces windows_sys::Win32::System::Threading::WakeByAddressSingle
    pub fn WakeByAddressSingle(address: *const c_void);
    /// `WakeByAddressAll` (synchapi.h): wakes every thread in `WaitOnAddress` on `address`.
    ///
    /// replaces windows_sys::Win32::System::Threading::WakeByAddressAll
    pub fn WakeByAddressAll(address: *const c_void);
}

#[link(name = "advapi32", kind = "raw-dylib")]
// SAFETY: OpenProcessToken takes a HANDLE, DWORD and writable PHANDLE via WINAPI.
unsafe extern "system" {
    /// `OpenProcessToken` (processthreadsapi.h; advapi32 per the API reference).
    ///
    /// replaces windows_sys::Win32::System::Threading::OpenProcessToken
    pub fn OpenProcessToken(
        processhandle: Handle,
        desiredaccess: TOKEN_ACCESS_MASK,
        tokenhandle: *mut Handle,
    ) -> Bool;
}

/// How a [`wait_for_single_object`] ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wait {
    /// `WAIT_OBJECT_0`: the object is signaled.
    Signaled,
    /// `WAIT_ABANDONED`: a mutex whose owner thread exited holding it; the caller now owns it.
    Abandoned,
    /// `WAIT_TIMEOUT`: the time ran out first.
    TimedOut,
}

/// `WaitForSingleObject` on `handle` for up to `timeout_ms` milliseconds ([`INFINITE`] waits
/// without end, which a caller passes only where its own deadline is elsewhere). `WAIT_FAILED`
/// is the thread's last error; a return the API does not document for a non-alertable wait is
/// passed on as `WinError` of that raw value, never read as one of the three.
/// The handle must support duplication. A private duplicate keeps the wait valid even
/// if another thread drops the original owner. Duplication errors are returned directly.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn wait_for_single_object(handle: Handle, timeout_ms: u32) -> Result<Wait, WinError> {
    let owned = super::foundation::duplicate_handle(handle, false)?;
    wait_owned(&owned, timeout_ms)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn wait_owned(owned: &super::OwnedHandle, timeout_ms: u32) -> Result<Wait, WinError> {
    // SAFETY: the borrowed owner keeps the handle open throughout the wait.
    // Windows checks the object type and SYNCHRONIZE access. Capture errors before drop.
    match unsafe { WaitForSingleObject(owned.handle(), timeout_ms) } {
        WAIT_OBJECT_0 => Ok(Wait::Signaled),
        WAIT_ABANDONED => Ok(Wait::Abandoned),
        WAIT_TIMEOUT => Ok(Wait::TimedOut),
        WAIT_FAILED => Err(WinError::last()),
        other => Err(WinError(other)),
    }
}

/// `GetCurrentProcess`: this process's pseudo-handle ([`Handle::INVALID`]'s value), valid
/// everywhere in this process and never closed.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_current_process() -> Handle {
    // SAFETY: the call takes nothing and returns a constant pseudo-handle.
    unsafe { GetCurrentProcess() }
}

/// `GetCurrentProcessId`: the calling process's numeric PID.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_current_process_id() -> u32 {
    // SAFETY: `GetCurrentProcessId` reads the calling process's TEB/PEB PID and takes no arguments.
    unsafe { GetCurrentProcessId() }
}

/// `GetCurrentThreadId`: the calling thread's OS thread identifier.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_current_thread_id() -> u32 {
    // SAFETY: `GetCurrentThreadId` reads the calling thread's TEB TID and takes no arguments.
    unsafe { GetCurrentThreadId() }
}

/// Immediately aborts the calling process without running destructors or DLL unload handlers
/// (Windows counterpart to POSIX `abort(3)`).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn abort() -> ! {
    // `STATUS_FATAL_APP_EXIT` / CRT abort exit code `3`.
    const ABORT_EXIT_CODE: u32 = 3;
    // Self-termination only returns on failure. Even an unexpected success
    // return must leave through ExitProcess with the same abort code.
    match terminate_process(get_current_process(), ABORT_EXIT_CODE) {
        Err(_) | Ok(()) => exit_process(ABORT_EXIT_CODE),
    }
}

/// `ExitProcess`: immediately terminates the calling process with exit code `code`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn exit_process(code: u32) -> ! {
    // SAFETY: every DWORD is a valid exit code. ExitProcess does not return.
    unsafe { ExitProcess(code) }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn query_exit_code(owned: &super::OwnedHandle) -> Result<u32, WinError> {
    let mut code = 0u32;
    // SAFETY: the owner keeps the handle live and code is a writable DWORD.
    unsafe { GetExitCodeProcess(owned.handle(), core::ptr::addr_of_mut!(code)) }.ok()?;
    Ok(code)
}

/// Returns `Ok(None)` while running and `Ok(Some(code))` on exit, including exit code 259.
/// Requires a duplicable process handle with query and synchronization access.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn process_exit_code(process: Handle) -> Result<Option<u32>, WinError> {
    let owned = super::foundation::duplicate_handle(process, false)?;
    // Query first to reject non-process handles before waiting (e.g. a mutex).
    let code = query_exit_code(&owned)?;
    if code != STILL_ACTIVE {
        return Ok(Some(code));
    }
    // The process may have exited between query and poll. Read the final code
    // only after observing the signal, using the same duplicate throughout.
    exit_after_poll(wait_owned(&owned, 0)?, || query_exit_code(&owned))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn exit_after_poll<#[blaze::noalloc] #[blaze::nopanic] F: FnOnce() -> Result<u32, WinError>>(
    poll: Wait,
    query: F,
) -> Result<Option<u32>, WinError> {
    match poll {
        Wait::TimedOut => Ok(None),
        Wait::Signaled => query().map(Some),
        Wait::Abandoned => Err(WinError(WAIT_ABANDONED)),
    }
}

#[cfg(test)]
#[test]
fn signaled_process_can_exit_with_still_active() {
    assert_eq!(exit_after_poll(Wait::Signaled, || Ok(STILL_ACTIVE)), Ok(Some(259)));
    assert_eq!(exit_after_poll(Wait::Signaled, || Ok(42)), Ok(Some(42)));
    assert_eq!(exit_after_poll(Wait::TimedOut, || Ok(42)), Ok(None));
    assert_eq!(exit_after_poll(Wait::Signaled, || Err(WinError(5))), Err(WinError(5)));
}

/// `TerminateProcess`: forcibly ends `process` with `exit_code`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn terminate_process(process: Handle, exit_code: u32) -> Result<(), WinError> {
    // SAFETY: `TerminateProcess` takes only a process handle and an integer exit code.
    super::foundation::check_bool(unsafe { TerminateProcess(process, exit_code) })
}

/// `ResumeThread`: decrements `thread`'s suspend count and returns the previous count.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn resume_thread(thread: Handle) -> Result<u32, WinError> {
    // SAFETY: `ResumeThread` takes only a thread handle; `u32::MAX` signals failure.
    let prev = unsafe { ResumeThread(thread) };
    if prev == u32::MAX { Err(WinError::last()) } else { Ok(prev) }
}

/// Parameters for [`spawn_with_stdio`]: `CreateProcessW` with explicit standard handles,
/// optional `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` inheritance allowlist, Unicode environment block,
/// and working directory.
pub struct SpawnStdio<'a> {
    pub application: Option<super::fs::WideCStr<'a>>,
    /// Mutable NUL-terminated UTF-16 command line (`CreateProcessW` may edit it in place).
    pub command_line: &'a mut [u16],
    /// Optional Unicode environment block terminated by two NUL code units.
    pub environment: Option<&'a [u16]>,
    pub current_dir: Option<super::fs::WideCStr<'a>>,
    pub flags: PROCESS_CREATION_FLAGS,
    /// Explicit `(stdin, stdout, stderr)` handles when `STARTF_USESTDHANDLES` is desired.
    pub std_handles: Option<[Handle; 3]>,
    /// Exact inheritable handles to keep open through process creation, including every
    /// requested stdio handle. When empty, `bInheritHandles` is `FALSE`.
    pub inherit_handles: &'a [Handle],
}

/// Stack guard that always runs `DeleteProcThreadAttributeList` once initialized.
struct AttrListGuard(LPPROC_THREAD_ATTRIBUTE_LIST);

impl Drop for AttrListGuard {
    fn drop(&mut self) {
        // SAFETY: the sole guard is installed after initialization and drops before
        // the backing array and the borrowed handle list go out of scope.
        unsafe { DeleteProcThreadAttributeList(self.0) };
    }
}

/// Safe, zero-allocation `CreateProcessW` wrapper with explicit standard handles and an optional
/// stack-allocated `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` so no unrelated parent handles leak.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn spawn_with_stdio(spec: SpawnStdio<'_>) -> Result<super::SpawnedProcess, WinError> {
    spawn_with_attributes(spec, None)
}

/// Start a suspended test child in a less privileged AppContainer without capabilities.
/// The job, LPAC opt-out, package SID and handle allowlist all take effect at creation.
/// Unsupported attributes fail the launch before any child code can execute.
#[cfg(target_arch = "aarch64")]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn spawn_with_lpac(
    spec: SpawnStdio<'_>,
    package: &super::confine::AppContainerSid,
    job: &super::confine::JobObject,
) -> Result<super::SpawnedProcess, WinError> {
    if spec.flags & CREATE_SUSPENDED == 0
        || spec.inherit_handles.is_empty()
        || spec.environment.is_none()
        || spec.application.is_none()
        || spec.current_dir.is_none()
    {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    let capabilities = package.security_capabilities(&mut [])?;
    spawn_with_attributes(spec, Some((&capabilities, &job.handle())))
}

#[blaze::noalloc]
#[blaze::nopanic]
fn spawn_with_attributes(
    spec: SpawnStdio<'_>,
    lpac: Option<(&super::confine::SECURITY_CAPABILITIES, &Handle)>,
) -> Result<super::SpawnedProcess, WinError> {
    // CreateProcessW counts the terminator in the 32,767 UTF-16 unit limit.
    if spec.command_line.len() > 32_767 || spec.command_line.last() != Some(&0) {
        return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
    }
    let env_ptr: *const c_void = match spec.environment {
        Some(block) => {
            if !matches!(block, [.., 0, 0]) {
                return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
            }
            block.as_ptr().cast()
        }
        None => core::ptr::null(),
    };
    let app_ptr = match spec.application {
        Some(p) => p.as_ptr(),
        None => core::ptr::null(),
    };
    let dir_ptr = match spec.current_dir {
        Some(p) => p.as_ptr(),
        None => core::ptr::null(),
    };

    // This wrapper chooses the startup record size and supplies the attribute list.
    let mut flags = spec.flags & !EXTENDED_STARTUPINFO_PRESENT;
    if spec.environment.is_some() {
        flags |= CREATE_UNICODE_ENVIRONMENT;
    }

    let (std_flags, h_in, h_out, h_err) = match spec.std_handles {
        Some([stdin, stdout, stderr]) => {
            // Windows copies stdio values verbatim, even if the child did not inherit them.
            if !spec.inherit_handles.contains(&stdin)
                || !spec.inherit_handles.contains(&stdout)
                || !spec.inherit_handles.contains(&stderr)
            {
                return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
            }
            (STARTF_USESTDHANDLES, stdin, stdout, stderr)
        }
        None => (0, Handle::NULL, Handle::NULL, Handle::NULL),
    };

    // At most four attributes. Ask Windows for the actual size and refuse if it doesn't fit.
    let count = if lpac.is_some() { 4 } else { 1 };
    let mut attr_buf = [0usize; 32];
    let opt_out = PROCESS_CREATION_ALL_APPLICATION_PACKAGES_OPT_OUT;
    let mut _attr_guard: Option<AttrListGuard> = None;
    let use_inherit = !spec.inherit_handles.is_empty();
    let attr_list: LPPROC_THREAD_ATTRIBUTE_LIST = if use_inherit {
        for handle in spec.inherit_handles {
            // Exclude null and the reserved process, thread and token pseudo-handles (-6..=-1).
            if handle.is_null() || handle.raw().addr() >= usize::MAX - 5 {
                return Err(WinError(super::foundation::ERROR_INVALID_HANDLE));
            }
        }
        flags |= EXTENDED_STARTUPINFO_PRESENT;
        let mut needed = 0usize;
        // SAFETY: the null-list size probe writes only to the live SIZE_T output.
        let probe = unsafe {
            InitializeProcThreadAttributeList(core::ptr::null_mut(), count, 0, core::ptr::addr_of_mut!(needed))
        };
        if !probe.is_true() {
            let err = WinError::last();
            if err.code() != super::foundation::ERROR_INSUFFICIENT_BUFFER {
                return Err(err);
            }
        }
        if needed == 0 || needed > size_of_val(&attr_buf) {
            return Err(WinError(super::foundation::ERROR_INSUFFICIENT_BUFFER));
        }
        let list_ptr: LPPROC_THREAD_ATTRIBUTE_LIST = attr_buf.as_mut_ptr().cast();
        // SAFETY: the exclusive pointer-aligned array holds at least `needed` bytes
        // and stays in place until the guard deletes the list. The size is a separate in/out.
        super::foundation::check_bool(unsafe {
            InitializeProcThreadAttributeList(list_ptr, count, 0, core::ptr::addr_of_mut!(needed))
        })?;
        _attr_guard = Some(AttrListGuard(list_ptr));
        // SAFETY: `list_ptr` has at least one slot and `spec.inherit_handles`
        // outlives the `CreateProcessW` call below.
        super::foundation::check_bool(unsafe {
            UpdateProcThreadAttribute(
                list_ptr,
                0,
                super::u32_to_usize(PROC_THREAD_ATTRIBUTE_HANDLE_LIST),
                spec.inherit_handles.as_ptr().cast(),
                size_of_val(spec.inherit_handles),
                core::ptr::null_mut(),
                core::ptr::null(),
            )
        })?;
        if let Some((capabilities, job)) = lpac {
            // SAFETY: three slots remain. The caller keeps the capabilities, SID and job
            // handle live until after the list is deleted. The opt-out DWORD also outlives
            // the list guard. JOB_LIST accepts an array of handles, here exactly one.
            unsafe {
                super::confine::attach_security_capabilities(list_ptr, capabilities)?;
                super::foundation::check_bool(UpdateProcThreadAttribute(
                    list_ptr,
                    0,
                    PROC_THREAD_ATTRIBUTE_JOB_LIST,
                    core::ptr::addr_of!(*job).cast(),
                    size_of::<Handle>(),
                    core::ptr::null_mut(),
                    core::ptr::null(),
                ))?;
                super::foundation::check_bool(UpdateProcThreadAttribute(
                    list_ptr,
                    0,
                    PROC_THREAD_ATTRIBUTE_ALL_APPLICATION_PACKAGES_POLICY,
                    core::ptr::addr_of!(opt_out).cast(),
                    size_of::<u32>(),
                    core::ptr::null_mut(),
                    core::ptr::null(),
                ))?;
            }
        }
        list_ptr
    } else {
        core::ptr::null_mut()
    };

    let cb = if use_inherit {
        match u32::try_from(size_of::<STARTUPINFOEXW>()) {
            Ok(n) => n,
            Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
        }
    } else {
        match u32::try_from(size_of::<STARTUPINFOW>()) {
            Ok(n) => n,
            Err(_) => return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER)),
        }
    };
    let startup = STARTUPINFOEXW {
        StartupInfo: STARTUPINFOW {
            cb,
            lpReserved: core::ptr::null_mut(),
            lpDesktop: core::ptr::null_mut(),
            lpTitle: core::ptr::null_mut(),
            dwX: 0,
            dwY: 0,
            dwXSize: 0,
            dwYSize: 0,
            dwXCountChars: 0,
            dwYCountChars: 0,
            dwFillAttribute: 0,
            dwFlags: std_flags,
            wShowWindow: 0,
            cbReserved2: 0,
            lpReserved2: core::ptr::null_mut(),
            hStdInput: h_in,
            hStdOutput: h_out,
            hStdError: h_err,
        },
        lpAttributeList: attr_list,
    };
    let mut pi = PROCESS_INFORMATION {
        hProcess: Handle::NULL,
        hThread: Handle::NULL,
        dwProcessId: 0,
        dwThreadId: 0,
    };
    // SAFETY: optional paths are WideCStr, the exclusive command line is bounded and
    // terminated, and any UTF-16 environment ends in two NULs. The pointer covers the
    // entire repr(C) record. Its cb and flags select the same prefix or guarded extended
    // list. The call writes a separate pi, consumed only on success.
    super::foundation::check_bool(unsafe {
        CreateProcessW(
            app_ptr,
            spec.command_line.as_mut_ptr(),
            core::ptr::null(),
            core::ptr::null(),
            Bool::from(use_inherit),
            flags,
            env_ptr,
            dir_ptr,
            core::ptr::addr_of!(startup).cast::<STARTUPINFOW>(),
            core::ptr::addr_of_mut!(pi),
        )
    })?;
    // SAFETY: `CreateProcessW` succeeded and returned newly created process and thread handles.
    let process = unsafe { super::OwnedHandle::from_raw(pi.hProcess) };
    // SAFETY: the successful call also transfers a distinct, unowned primary thread handle.
    let thread = unsafe { super::OwnedHandle::from_raw(pi.hThread) };
    Ok(super::SpawnedProcess { process, thread, pid: pi.dwProcessId, tid: pi.dwThreadId })
}

/// Probes whether a Windows process with `pid` is currently alive via
/// `OpenProcess(PROCESS_SYNCHRONIZE)` and a zero-duration wait.
/// If synchronization is denied, limited query access can still prove exit
/// for codes other than 259. Treat ambiguous or inaccessible PIDs as alive.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn is_process_alive(pid: u32) -> Result<bool, WinError> {
    if pid == 0 {
        return Ok(false);
    }
    // SAFETY: `OpenProcess` takes only plain integers; invalid PIDs return `Handle::NULL`.
    let mut handle = unsafe { OpenProcess(PROCESS_SYNCHRONIZE, Bool::FALSE, pid) };
    let query_only = handle.is_null() && WinError::last().code() == super::foundation::ERROR_ACCESS_DENIED;
    if query_only {
        // SAFETY: same arguments as above with a distinct access right.
        handle = unsafe { OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, Bool::FALSE, pid) };
    }
    if handle.is_null() {
        let err = WinError::last();
        return match err.code() {
            super::foundation::ERROR_INVALID_PARAMETER => Ok(false),
            super::foundation::ERROR_ACCESS_DENIED => Ok(true),
            _ => Err(err),
        };
    }
    // SAFETY: OpenProcess transferred a fresh, uniquely owned process handle.
    let owned = unsafe { super::OwnedHandle::from_raw(handle) };
    let result = if query_only {
        query_exit_code(&owned).map(|code| code == STILL_ACTIVE)
    } else {
        match wait_owned(&owned, 0) {
            Ok(Wait::TimedOut) => Ok(true),
            Ok(Wait::Signaled) => Ok(false),
            Ok(Wait::Abandoned) => Err(WinError(WAIT_ABANDONED)),
            Err(error) => Err(error),
        }
    };
    let closed = super::close(owned);
    result.and_then(|alive| closed.map(|()| alive))
}

/// `Sleep` for `ms` milliseconds ([`INFINITE`] never returns).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sleep(ms: u32) {
    // SAFETY: the call takes a number and touches no memory of ours.
    unsafe { Sleep(ms) }
}

/// `SwitchToThread`: yields execution to another thread ready to run on the current processor,
/// if one waits.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn switch_to_thread() {
    // SAFETY: `SwitchToThread` takes no arguments and touches no memory of ours.
    unsafe { SwitchToThread() };
}

/// `GetNumaHighestNodeNumber`: the highest NUMA node number (0 on a machine with one node).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn numa_highest_node() -> Result<u32, WinError> {
    let mut highest = 0u32;
    // SAFETY: `highest` is a live `u32` the call writes; it keeps no pointer.
    unsafe { GetNumaHighestNodeNumber(core::ptr::addr_of_mut!(highest)) }.ok()?;
    Ok(highest)
}

/// Peak resident memory in bytes for a process with query access.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn peak_working_set(process: Handle) -> Result<usize, WinError> {
    const BYTES: u32 = 72;
    const _: () = assert!(size_of::<ProcessMemoryCounters>() == 72);
    let mut counters = ProcessMemoryCounters { cb: BYTES, page_faults: 0, peak_working_set: 0, remaining: [0; 7] };
    // SAFETY: the live output has the 64-bit PROCESS_MEMORY_COUNTERS layout and
    // capacity checked above. The kernel checks the handle and retains no pointer.
    unsafe { K32GetProcessMemoryInfo(process, core::ptr::addr_of_mut!(counters), BYTES) }.ok()?;
    Ok(counters.peak_working_set)
}

/// Cumulative CPU times of a process in 100-nanosecond ticks (`GetProcessTimes`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProcessTimes {
    pub creation_100ns: u64,
    pub exit_100ns: u64,
    pub kernel_100ns: u64,
    pub user_100ns: u64,
}

/// Cumulative aggregate CPU times of the system in 100-nanosecond ticks (`GetSystemTimes`).
/// Note: Win32 `kernel_100ns` INCLUDES `idle_100ns`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SystemTimes {
    pub idle_100ns: u64,
    pub kernel_100ns: u64,
    pub user_100ns: u64,
}

/// `GetProcessTimes`: queries creation, exit, kernel, and user times for `process`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_process_times(process: Handle) -> Result<ProcessTimes, WinError> {
    let zero = super::foundation::FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    let mut creation = zero;
    let mut exit = zero;
    let mut kernel = zero;
    let mut user = zero;
    // SAFETY: all four `FILETIME` pointers are live stack outputs written by `GetProcessTimes`.
    super::foundation::check_bool(unsafe {
        GetProcessTimes(
            process,
            core::ptr::addr_of_mut!(creation),
            core::ptr::addr_of_mut!(exit),
            core::ptr::addr_of_mut!(kernel),
            core::ptr::addr_of_mut!(user),
        )
    })?;
    Ok(ProcessTimes {
        creation_100ns: crate::win_pure::filetime_to_u64(creation.dwLowDateTime, creation.dwHighDateTime),
        exit_100ns: crate::win_pure::filetime_to_u64(exit.dwLowDateTime, exit.dwHighDateTime),
        kernel_100ns: crate::win_pure::filetime_to_u64(kernel.dwLowDateTime, kernel.dwHighDateTime),
        user_100ns: crate::win_pure::filetime_to_u64(user.dwLowDateTime, user.dwHighDateTime),
    })
}

/// `GetSystemTimes`: queries aggregate system idle, kernel (including idle), and user times.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_system_times() -> Result<SystemTimes, WinError> {
    let zero = super::foundation::FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    let mut idle = zero;
    let mut kernel = zero;
    let mut user = zero;
    // SAFETY: all three `FILETIME` pointers are live stack outputs written by `GetSystemTimes`.
    super::foundation::check_bool(unsafe {
        GetSystemTimes(core::ptr::addr_of_mut!(idle), core::ptr::addr_of_mut!(kernel), core::ptr::addr_of_mut!(user))
    })?;
    Ok(SystemTimes {
        idle_100ns: crate::win_pure::filetime_to_u64(idle.dwLowDateTime, idle.dwHighDateTime),
        kernel_100ns: crate::win_pure::filetime_to_u64(kernel.dwLowDateTime, kernel.dwHighDateTime),
        user_100ns: crate::win_pure::filetime_to_u64(user.dwLowDateTime, user.dwHighDateTime),
    })
}
