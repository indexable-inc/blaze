//! Windows process confinement primitives: Job Objects and AppContainer isolation (Wave 4 seam).
//!
//! All imports use `#[link(name = "...", kind = "raw-dylib")]` (`kernel32`, `userenv`, `advapi32`).
//! Zero ambient allocation, zero `core::fmt`, zero silent fallbacks (Rule 3, Rule 11, Rule 87).

#![allow(
    non_upper_case_globals,
    reason = "Win32 spells Job Object info classes in camel case (`JobObjectBasicUIRestrictions`)"
)]

use core::ffi::c_void;

use super::foundation::{
    CloseHandle, ERROR_ALREADY_EXISTS, ERROR_INVALID_PARAMETER, check_bool,
};
use super::fs::WideCStr;
use super::security::{PSID, SID_AND_ATTRIBUTES};
use super::threading::{
    AssignProcessToJobObject, CreateJobObjectW, IO_COUNTERS,
    JOB_OBJECT_LIMIT_ACTIVE_PROCESS, JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION,
    JOB_OBJECT_LIMIT_JOB_MEMORY, JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
    JOBOBJECT_BASIC_LIMIT_INFORMATION, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
    JOBOBJECTINFOCLASS, JobObjectExtendedLimitInformation, LPPROC_THREAD_ATTRIBUTE_LIST,
    PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES, SetInformationJobObject, TerminateJobObject,
    UpdateProcThreadAttribute,
};
use super::{HRESULT, Handle, PCWSTR, WinError};

// ---- Job Object constants & structs -----------------------------------------------------------

/// `JOB_OBJECT_LIMIT_PROCESS_TIME` (`0x0002`): per-process user-mode execution time limit.
pub const JOB_OBJECT_LIMIT_PROCESS_TIME: u32 = 0x0002;
/// `JOB_OBJECT_LIMIT_JOB_TIME` (`0x0004`): per-job user-mode execution time limit.
pub const JOB_OBJECT_LIMIT_JOB_TIME: u32 = 0x0004;
/// `JOB_OBJECT_LIMIT_PROCESS_MEMORY` (`0x0100`): per-process commit memory limit.
pub const JOB_OBJECT_LIMIT_PROCESS_MEMORY: u32 = 0x0100;
/// `JOB_OBJECT_LIMIT_BREAKAWAY_OK` (`0x0800`).
pub const JOB_OBJECT_LIMIT_BREAKAWAY_OK: u32 = 0x0800;
/// `JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK` (`0x1000`).
pub const JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK: u32 = 0x1000;

/// `JobObjectBasicUIRestrictions` (4): `JOBOBJECT_BASIC_UI_RESTRICTIONS` info class.
pub const JobObjectBasicUIRestrictions: JOBOBJECTINFOCLASS = 4i32;

/// `JOB_OBJECT_UILIMIT_*` (winnt.h): block desktop/clipboard/window/shutdown access.
pub const JOB_OBJECT_UILIMIT_HANDLES: u32 = 0x0000_0001;
pub const JOB_OBJECT_UILIMIT_READCLIPBOARD: u32 = 0x0000_0002;
pub const JOB_OBJECT_UILIMIT_WRITECLIPBOARD: u32 = 0x0000_0004;
pub const JOB_OBJECT_UILIMIT_SYSTEMPARAMETERS: u32 = 0x0000_0008;
pub const JOB_OBJECT_UILIMIT_DISPLAYSETTINGS: u32 = 0x0000_0010;
pub const JOB_OBJECT_UILIMIT_GLOBALATOMS: u32 = 0x0000_0020;
pub const JOB_OBJECT_UILIMIT_DESKTOP: u32 = 0x0000_0040;
pub const JOB_OBJECT_UILIMIT_EXITWINDOWS: u32 = 0x0000_0080;
/// Full UI isolation mask blocking every UI surface from a confined child.
pub const JOB_OBJECT_UILIMIT_ALL: u32 = JOB_OBJECT_UILIMIT_HANDLES
    | JOB_OBJECT_UILIMIT_READCLIPBOARD
    | JOB_OBJECT_UILIMIT_WRITECLIPBOARD
    | JOB_OBJECT_UILIMIT_SYSTEMPARAMETERS
    | JOB_OBJECT_UILIMIT_DISPLAYSETTINGS
    | JOB_OBJECT_UILIMIT_GLOBALATOMS
    | JOB_OBJECT_UILIMIT_DESKTOP
    | JOB_OBJECT_UILIMIT_EXITWINDOWS;

/// `JOBOBJECT_BASIC_UI_RESTRICTIONS` (winnt.h).
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct JOBOBJECT_BASIC_UI_RESTRICTIONS {
    pub UIRestrictionsClass: u32,
}

/// `SECURITY_CAPABILITIES` (winnt.h): AppContainer SID and optional capability SID array passed
/// via `PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES`.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SECURITY_CAPABILITIES {
    pub AppContainerSid: PSID,
    pub Capabilities: *mut SID_AND_ATTRIBUTES,
    pub CapabilityCount: u32,
    pub Reserved: u32,
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const _: () = {
    use core::mem::offset_of;
    assert!(
        size_of::<JOBOBJECT_BASIC_UI_RESTRICTIONS>() == 4
            && align_of::<JOBOBJECT_BASIC_UI_RESTRICTIONS>() == 4
    );
    assert!(size_of::<SECURITY_CAPABILITIES>() == 24 && align_of::<SECURITY_CAPABILITIES>() == 8);
    assert!(offset_of!(SECURITY_CAPABILITIES, AppContainerSid) == 0);
    assert!(offset_of!(SECURITY_CAPABILITIES, Capabilities) == 8);
    assert!(offset_of!(SECURITY_CAPABILITIES, CapabilityCount) == 16);
    assert!(offset_of!(SECURITY_CAPABILITIES, Reserved) == 20);
};

/// `HRESULT_FROM_WIN32(ERROR_ALREADY_EXISTS)` (`0x800700B7`): returned by
/// `CreateAppContainerProfile` when the profile already exists.
pub const HRESULT_ALREADY_EXISTS: HRESULT = 0x8007_00B7u32.cast_signed();

// ---- Raw DLL imports -------------------------------------------------------------------------

// SAFETY: userenv.h uses WINAPI, UTF-16 pointers, a DWORD entry count and PSID* outputs.
// Callers provide terminated strings and live capability SIDs, and own successful SID outputs.
#[link(name = "userenv", kind = "raw-dylib")]
unsafe extern "system" {
    /// `CreateAppContainerProfile` (userenv.h): creates a per-user AppContainer profile and
    /// outputs its newly allocated SID (free with `FreeSid`).
    pub fn CreateAppContainerProfile(
        pszappcontainername: PCWSTR,
        pszdisplayname: PCWSTR,
        pszdescription: PCWSTR,
        pcapabilities: *const SID_AND_ATTRIBUTES,
        dwcapabilitycount: u32,
        ppsidappcontainersid: *mut PSID,
    ) -> HRESULT;

    /// `DeleteAppContainerProfile` (userenv.h): removes an AppContainer profile by name.
    pub fn DeleteAppContainerProfile(pszappcontainername: PCWSTR) -> HRESULT;

    /// `DeriveAppContainerSidFromAppContainerName` (userenv.h): derives an AppContainer's SID
    /// deterministically from its name without touching profile storage (free with `FreeSid`).
    pub fn DeriveAppContainerSidFromAppContainerName(
        pszappcontainername: PCWSTR,
        ppsidappcontainersid: *mut PSID,
    ) -> HRESULT;
}

// SAFETY: securitybaseapi.h declares WINAPI FreeSid(PSID) returning PVOID.
// Only an owned SID from a matching allocator may be released.
#[link(name = "advapi32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `FreeSid` (securitybaseapi.h): frees a SID allocated by `AllocateAndInitializeSid`,
    /// `CreateAppContainerProfile`, or `DeriveAppContainerSidFromAppContainerName`; returns null
    /// on success.
    pub fn FreeSid(psid: PSID) -> *mut c_void;
}

// ---- Typed Job Object wrapper ----------------------------------------------------------------

/// Declarative resource and UI limits applied to a [`JobObject`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct JobLimits {
    /// Set `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`: closing the job terminates every child in it.
    pub kill_on_close: bool,
    /// Set `JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION`: prevent crash dialogs on fault.
    pub die_on_unhandled_exception: bool,
    /// Optional cap on simultaneously active processes (`JOB_OBJECT_LIMIT_ACTIVE_PROCESS`).
    pub active_process_limit: Option<u32>,
    /// Optional total commit memory cap across the entire job (`JOB_OBJECT_LIMIT_JOB_MEMORY`).
    pub job_memory_limit: Option<usize>,
    /// Optional per-process commit memory cap (`JOB_OBJECT_LIMIT_PROCESS_MEMORY`).
    pub process_memory_limit: Option<usize>,
    /// Optional cumulative user-mode CPU time limit in 100 ns ticks (`JOB_OBJECT_LIMIT_JOB_TIME`).
    pub job_time_limit_100ns: Option<i64>,
    /// Apply [`JOB_OBJECT_UILIMIT_ALL`] to block desktop/clipboard/UI interactions.
    pub restrict_ui: bool,
}

impl JobLimits {
    /// Strict default confinement for build scripts and proc macros: kill-on-close, no crash UI,
    /// full UI restrictions, and caller-provided process & memory limits.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn confined(active_processes: u32, job_memory_bytes: usize) -> JobLimits {
        JobLimits {
            kill_on_close: true,
            die_on_unhandled_exception: true,
            active_process_limit: Some(active_processes),
            job_memory_limit: Some(job_memory_bytes),
            process_memory_limit: None,
            job_time_limit_100ns: None,
            restrict_ui: true,
        }
    }
}

/// Owned Windows Job Object handle; closed automatically on [`Drop`].
#[repr(transparent)]
pub struct JobObject(Handle);

impl JobObject {
    /// Creates an unnamed Windows Job Object via `CreateJobObjectW`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create() -> Result<JobObject, WinError> {
        // SAFETY: null security attributes and null name create a private unnamed job object.
        let handle = unsafe { CreateJobObjectW(core::ptr::null(), core::ptr::null()) };
        if handle.is_null() {
            return Err(WinError::last());
        }
        Ok(JobObject(handle))
    }

    /// Creates a new Job Object and immediately applies `limits`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_with_limits(limits: JobLimits) -> Result<JobObject, WinError> {
        let job = JobObject::create()?;
        job.apply_limits(limits)?;
        Ok(job)
    }

    /// Applies extended resource limits and optional UI restrictions to this job.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn apply_limits(&self, limits: JobLimits) -> Result<(), WinError> {
        let mut flags: u32 = 0;
        if limits.kill_on_close {
            flags |= JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        }
        if limits.die_on_unhandled_exception {
            flags |= JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION;
        }
        let active_limit = match limits.active_process_limit {
            Some(n) => {
                flags |= JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
                n
            }
            None => 0,
        };
        let job_mem = match limits.job_memory_limit {
            Some(bytes) => {
                flags |= JOB_OBJECT_LIMIT_JOB_MEMORY;
                bytes
            }
            None => 0,
        };
        let proc_mem = match limits.process_memory_limit {
            Some(bytes) => {
                flags |= JOB_OBJECT_LIMIT_PROCESS_MEMORY;
                bytes
            }
            None => 0,
        };
        let job_time = match limits.job_time_limit_100ns {
            Some(ticks) => {
                flags |= JOB_OBJECT_LIMIT_JOB_TIME;
                ticks
            }
            None => 0,
        };

        let info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION {
            BasicLimitInformation: JOBOBJECT_BASIC_LIMIT_INFORMATION {
                PerProcessUserTimeLimit: 0,
                PerJobUserTimeLimit: job_time,
                LimitFlags: flags,
                MinimumWorkingSetSize: 0,
                MaximumWorkingSetSize: 0,
                ActiveProcessLimit: active_limit,
                Affinity: 0,
                PriorityClass: 0,
                SchedulingClass: 0,
            },
            IoInfo: IO_COUNTERS {
                ReadOperationCount: 0,
                WriteOperationCount: 0,
                OtherOperationCount: 0,
                ReadTransferCount: 0,
                WriteTransferCount: 0,
                OtherTransferCount: 0,
            },
            ProcessMemoryLimit: proc_mem,
            JobMemoryLimit: job_mem,
            PeakProcessMemoryUsed: 0,
            PeakJobMemoryUsed: 0,
        };
        let ext_size = match u32::try_from(size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>()) {
            Ok(n) => n,
            Err(_) => return Err(WinError(ERROR_INVALID_PARAMETER)),
        };
        // SAFETY: self keeps the job open. The class selects the exact repr(C) record
        // passed by address and byte size, read only during the call.
        check_bool(unsafe {
            SetInformationJobObject(
                self.0,
                JobObjectExtendedLimitInformation,
                core::ptr::from_ref(&info).cast(),
                ext_size,
            )
        })?;

        if limits.restrict_ui {
            let ui = JOBOBJECT_BASIC_UI_RESTRICTIONS {
                UIRestrictionsClass: JOB_OBJECT_UILIMIT_ALL,
            };
            let ui_size = match u32::try_from(size_of::<JOBOBJECT_BASIC_UI_RESTRICTIONS>()) {
                Ok(n) => n,
                Err(_) => return Err(WinError(ERROR_INVALID_PARAMETER)),
            };
            // SAFETY: the live job receives the UI class's single DWORD by address
            // and byte size. The call finishes reading it before returning.
            check_bool(unsafe {
                SetInformationJobObject(
                    self.0,
                    JobObjectBasicUIRestrictions,
                    core::ptr::from_ref(&ui).cast(),
                    ui_size,
                )
            })?;
        }
        Ok(())
    }

    /// Assigns `process` (typically spawned `CREATE_SUSPENDED`) to this Job Object.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn assign_process(&self, process: Handle) -> Result<(), WinError> {
        // SAFETY: both `self.0` and `process` are kernel handle values; no memory is dereferenced.
        check_bool(unsafe { AssignProcessToJobObject(self.0, process) })
    }

    /// Terminates every process in this job with `exit_code`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn terminate(&self, exit_code: u32) -> Result<(), WinError> {
        // SAFETY: `self.0` is an owned live job handle.
        check_bool(unsafe { TerminateJobObject(self.0, exit_code) })
    }

    /// Borrows the underlying raw job [`Handle`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn handle(&self) -> Handle {
        self.0
    }

    /// Releases ownership without closing the handle.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn into_raw(self) -> Handle {
        let raw = self.0;
        core::mem::forget(self);
        raw
    }
}

impl Drop for JobObject {
    fn drop(&mut self) {
        // SAFETY: `JobObject` uniquely owns `self.0`.
        unsafe { CloseHandle(self.0) };
    }
}

// ---- Typed AppContainer SID wrapper ----------------------------------------------------------

/// Converts a failed `HRESULT` into a [`WinError`] (extracting the embedded Win32 error code when
/// facility is `FACILITY_WIN32`, i.e. `0x8007_xxxx`, else preserving the raw `HRESULT` bits).
#[blaze::noalloc]
#[blaze::nopanic]
fn win_error_from_hresult(hr: HRESULT) -> WinError {
    let raw = hr.cast_unsigned();
    if (raw & 0xFFFF_0000) == 0x8007_0000 {
        WinError(raw & 0x0000_FFFF)
    } else {
        WinError(raw)
    }
}

/// Owned AppContainer SID allocated by `userenv.dll`; freed via `advapi32::FreeSid` on [`Drop`].
#[repr(transparent)]
pub struct AppContainerSid(PSID);

// SAFETY: the owned SID is a process allocation. FreeSid has no thread affinity.
unsafe impl Send for AppContainerSid {}
// SAFETY: shared methods only copy the SID pointer. No safe method mutates the SID,
// and freeing it requires exclusive ownership.
unsafe impl Sync for AppContainerSid {}

impl AppContainerSid {
    /// Creates a new AppContainer profile and returns its owned SID.
    ///
    /// Fails with `WinError(ERROR_ALREADY_EXISTS)` if a profile with `name` already exists (no
    /// silent fallback: callers wanting an existing SID call [`derive_from_name`] explicitly).
    ///
    /// # Safety
    ///
    /// Every `Sid` in `capabilities` must point to an aligned, valid capability SID,
    /// readable in full and unchanged until the call returns.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn create_profile(
        name: WideCStr<'_>,
        display_name: WideCStr<'_>,
        description: WideCStr<'_>,
        capabilities: &[SID_AND_ATTRIBUTES],
    ) -> Result<AppContainerSid, WinError> {
        let cap_count = match u32::try_from(capabilities.len()) {
            Ok(n) => n,
            Err(_) => return Err(WinError(ERROR_INVALID_PARAMETER)),
        };
        let cap_ptr = if capabilities.is_empty() {
            core::ptr::null()
        } else {
            capabilities.as_ptr()
        };
        let mut sid: PSID = core::ptr::null_mut();
        // SAFETY: WideCStr supplies terminated inputs. The slice covers the checked
        // entry count (null for zero), and the caller guarantees each nested SID.
        // The exclusive output slot is consumed only on success with a non-null SID.
        let hr = unsafe {
            CreateAppContainerProfile(
                name.as_ptr(),
                display_name.as_ptr(),
                description.as_ptr(),
                cap_ptr,
                cap_count,
                &raw mut sid,
            )
        };
        if hr < 0 {
            if hr == HRESULT_ALREADY_EXISTS {
                return Err(WinError(ERROR_ALREADY_EXISTS));
            }
            return Err(win_error_from_hresult(hr));
        }
        if sid.is_null() {
            return Err(WinError(ERROR_INVALID_PARAMETER));
        }
        Ok(AppContainerSid(sid))
    }

    /// Deterministically derives an AppContainer SID from `name` via
    /// `DeriveAppContainerSidFromAppContainerName`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn derive_from_name(name: WideCStr<'_>) -> Result<AppContainerSid, WinError> {
        let mut sid: PSID = core::ptr::null_mut();
        // SAFETY: `name` is NUL-terminated UTF-16 (`WideCStr`) and `sid` is a live output pointer.
        let hr = unsafe { DeriveAppContainerSidFromAppContainerName(name.as_ptr(), &raw mut sid) };
        if hr < 0 {
            return Err(win_error_from_hresult(hr));
        }
        if sid.is_null() {
            return Err(WinError(ERROR_INVALID_PARAMETER));
        }
        Ok(AppContainerSid(sid))
    }

    /// Deletes an existing AppContainer profile by `name` via `DeleteAppContainerProfile`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn delete_profile(name: WideCStr<'_>) -> Result<(), WinError> {
        // SAFETY: `name` is NUL-terminated UTF-16 (`WideCStr`).
        let hr = unsafe { DeleteAppContainerProfile(name.as_ptr()) };
        if hr < 0 {
            Err(win_error_from_hresult(hr))
        } else {
            Ok(())
        }
    }

    /// Raw `PSID` pointer borrowed for `SECURITY_CAPABILITIES`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn as_psid(&self) -> PSID {
        self.0
    }

    /// Builds a [`SECURITY_CAPABILITIES`] record borrowing `self` and `capabilities`.
    ///
    /// The raw record carries no lifetime. Keep `self`, the array and its SIDs alive
    /// and the referenced storage stable until the attribute list is deleted.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn security_capabilities(
        &self,
        capabilities: &mut [SID_AND_ATTRIBUTES],
    ) -> Result<SECURITY_CAPABILITIES, WinError> {
        let count = match u32::try_from(capabilities.len()) {
            Ok(n) => n,
            Err(_) => return Err(WinError(ERROR_INVALID_PARAMETER)),
        };
        let ptr = if capabilities.is_empty() {
            core::ptr::null_mut()
        } else {
            capabilities.as_mut_ptr()
        };
        Ok(SECURITY_CAPABILITIES {
            AppContainerSid: self.0,
            Capabilities: ptr,
            CapabilityCount: count,
            Reserved: 0,
        })
    }
}

impl Drop for AppContainerSid {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: `self.0` was allocated by `userenv.dll` and is uniquely owned by `self`.
            unsafe { FreeSid(self.0) };
        }
    }
}

/// Attaches `capabilities` to an initialized `PROC_THREAD_ATTRIBUTE_LIST` using
/// [`PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES`].
///
/// # Safety
///
/// `attr_list` must be exclusively writable, initialized by
/// `InitializeProcThreadAttributeList` and have room for this attribute.
/// `capabilities` must point to an initialized record with zero reserved bits, a valid
/// AppContainer SID and `CapabilityCount` readable entries (null allowed for zero),
/// each with a valid SID. Keep the record, array and SIDs disjoint from the list,
/// aligned, readable and unchanged through `DeleteProcThreadAttributeList`.
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn attach_security_capabilities(
    attr_list: LPPROC_THREAD_ATTRIBUTE_LIST,
    capabilities: *const SECURITY_CAPABILITIES,
) -> Result<(), WinError> {
    // SAFETY: the caller supplies exclusive list space and keeps all referenced
    // storage valid through deletion. The attribute uses the record's byte size
    // and requires zero flags and null previous-value and size pointers.
    check_bool(unsafe {
        UpdateProcThreadAttribute(
            attr_list,
            0,
            PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES,
            capabilities.cast(),
            size_of::<SECURITY_CAPABILITIES>(),
            core::ptr::null_mut(),
            core::ptr::null(),
        )
    })
}
