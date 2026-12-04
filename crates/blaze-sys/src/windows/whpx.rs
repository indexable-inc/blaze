//! Windows Hypervisor Platform (`WinHvPlatform.dll`) `raw-dylib` bindings and SPTM-safe
//! `AnonymousPrivateGuestRam` wrappers (Wave 4 seam).
//!
//! Host safety invariant (matching `docs/plan/design/hvbox.md`):
//! - ONLY [`AnonymousPrivateGuestRam`] — fresh anonymous private `PAGE_READWRITE` pages allocated
//!   via `VirtualAlloc(NULL, bytes, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)` (never executable on
//!   the host, never file-backed, never shared) — may be passed to [`WhvPartition::map_gpa_range`].
//! - Every mapping validates 4 KiB page alignment and strict bounds via
//!   [`crate::win_pure::whpx_validate_gpa_mapping`] before entering `WHvMapGpaRange`.
//! - Virtual processors borrow their owning [`WhvPartition`] so every VP is deleted before the
//!   partition is destroyed.

#![allow(
    non_upper_case_globals,
    reason = "WHPX enum constants keep their WinHvPlatformDefs.h names (`WHvCapabilityCode*`)"
)]

use core::ffi::c_void;
use core::ptr::NonNull;

use super::foundation::{ERROR_INVALID_PARAMETER, ERROR_NOT_SUPPORTED};
use super::memory::{MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc, VirtualFree};
use super::{HRESULT, WinError};
use crate::win_pure::{WHPX_PAGE_SIZE, WhvMapRangeError, whpx_validate_gpa_mapping};

// ---- Handle & primitive aliases --------------------------------------------------------------

/// `WHV_PARTITION_HANDLE` (`WinHvPlatformDefs.h`): opaque kernel handle to a WHPX partition.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct WHV_PARTITION_HANDLE(pub *mut c_void);

// SAFETY: WHPX partition handles are kernel handles safe to transfer across threads.
unsafe impl Send for WHV_PARTITION_HANDLE {}
// SAFETY: WHPX synchronizes concurrent partition calls internally.
unsafe impl Sync for WHV_PARTITION_HANDLE {}

impl WHV_PARTITION_HANDLE {
    pub const NULL: WHV_PARTITION_HANDLE = WHV_PARTITION_HANDLE(core::ptr::null_mut());

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_null(self) -> bool {
        self.0.is_null()
    }
}

/// `WHV_CAPABILITY_CODE` (`WinHvPlatformDefs.h`).
pub type WHV_CAPABILITY_CODE = i32;
pub const WHvCapabilityCodeHypervisorPresent: WHV_CAPABILITY_CODE = 0x0000_0000;
pub const WHvCapabilityCodeFeatures: WHV_CAPABILITY_CODE = 0x0000_0001;
pub const WHvCapabilityCodeExtendedVmExits: WHV_CAPABILITY_CODE = 0x0000_0002;
pub const WHvCapabilityCodeProcessorVendor: WHV_CAPABILITY_CODE = 0x0000_1000;
pub const WHvCapabilityCodeProcessorFeatures: WHV_CAPABILITY_CODE = 0x0000_1001;

/// `WHV_PARTITION_PROPERTY_CODE` (`WinHvPlatformDefs.h`).
pub type WHV_PARTITION_PROPERTY_CODE = i32;
pub const WHvPartitionPropertyCodeExtendedVmExits: WHV_PARTITION_PROPERTY_CODE = 0x0000_0001;
pub const WHvPartitionPropertyCodeProcessorCount: WHV_PARTITION_PROPERTY_CODE = 0x0000_1FFF;

/// `WHV_MAP_GPA_RANGE_FLAGS` (`WinHvPlatformDefs.h`).
pub type WHV_MAP_GPA_RANGE_FLAGS = u32;
pub const WHvMapGpaRangeFlagNone: WHV_MAP_GPA_RANGE_FLAGS = 0x0000_0000;
pub const WHvMapGpaRangeFlagRead: WHV_MAP_GPA_RANGE_FLAGS = 0x0000_0001;
pub const WHvMapGpaRangeFlagWrite: WHV_MAP_GPA_RANGE_FLAGS = 0x0000_0002;
pub const WHvMapGpaRangeFlagExecute: WHV_MAP_GPA_RANGE_FLAGS = 0x0000_0004;
pub const WHvMapGpaRangeFlagTrackDirtyPages: WHV_MAP_GPA_RANGE_FLAGS = 0x0000_0008;

/// `WHV_REGISTER_NAME` (`WinHvPlatformDefs.h`).
pub type WHV_REGISTER_NAME = u32;

/// `WHV_RUN_VP_EXIT_REASON` (`WinHvPlatformDefs.h`).
pub type WHV_RUN_VP_EXIT_REASON = u32;
pub const WHvRunVpExitReasonNone: WHV_RUN_VP_EXIT_REASON = 0x0000_0000;
pub const WHvRunVpExitReasonMemoryAccess: WHV_RUN_VP_EXIT_REASON = 0x0000_0001;
pub const WHvRunVpExitReasonX64IoPortAccess: WHV_RUN_VP_EXIT_REASON = 0x0000_0002;
pub const WHvRunVpExitReasonUnrecoverableException: WHV_RUN_VP_EXIT_REASON = 0x0000_0004;
pub const WHvRunVpExitReasonInvalidVpRegisterValue: WHV_RUN_VP_EXIT_REASON = 0x0000_0005;
pub const WHvRunVpExitReasonUnsupportedFeature: WHV_RUN_VP_EXIT_REASON = 0x0000_0006;
pub const WHvRunVpExitReasonX64Halt: WHV_RUN_VP_EXIT_REASON = 0x0000_0008;
pub const WHvRunVpExitReasonException: WHV_RUN_VP_EXIT_REASON = 0x0000_1002;
pub const WHvRunVpExitReasonHypercall: WHV_RUN_VP_EXIT_REASON = 0x0000_1005;
pub const WHvRunVpExitReasonCanceled: WHV_RUN_VP_EXIT_REASON = 0x0000_2001;

// ---- ABI structs -----------------------------------------------------------------------------

/// `WHV_UINT128` (`WinHvPlatformDefs.h`): 128-bit register value.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[repr(C)]
pub struct WHV_UINT128 {
    pub Low64: u64,
    pub High64: u64,
}

/// `WHV_REGISTER_VALUE` (`WinHvPlatformDefs.h`): 16-byte aligned register storage.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub union WHV_REGISTER_VALUE {
    pub Reg128: WHV_UINT128,
    pub Reg64: u64,
    pub Reg32: u32,
    pub Reg16: u16,
    pub Reg8: u8,
}

impl Default for WHV_REGISTER_VALUE {
    fn default() -> Self {
        WHV_REGISTER_VALUE { Reg128: WHV_UINT128 { Low64: 0, High64: 0 } }
    }
}

/// `WHV_RUN_VP_EXIT_CONTEXT` (`WinHvPlatformDefs.h`): exit header plus arch-neutral exit payload
/// buffer (264 bytes total, strictly covering both x64 and ARM64 exit payloads).
#[derive(Clone, Copy)]
#[repr(C)]
pub struct WHV_RUN_VP_EXIT_CONTEXT {
    pub ExitReason: WHV_RUN_VP_EXIT_REASON,
    pub Reserved: u32,
    pub Payload: [u64; 32],
}

impl Default for WHV_RUN_VP_EXIT_CONTEXT {
    fn default() -> Self {
        WHV_RUN_VP_EXIT_CONTEXT { ExitReason: WHvRunVpExitReasonNone, Reserved: 0, Payload: [0; 32] }
    }
}

const _: () = {
    use core::mem::offset_of;
    assert!(size_of::<WHV_PARTITION_HANDLE>() == size_of::<usize>());
    assert!(size_of::<WHV_UINT128>() == 16 && align_of::<WHV_UINT128>() == 8);
    assert!(size_of::<WHV_REGISTER_VALUE>() == 16 && align_of::<WHV_REGISTER_VALUE>() == 16);
    assert!(size_of::<WHV_RUN_VP_EXIT_CONTEXT>() == 264 && align_of::<WHV_RUN_VP_EXIT_CONTEXT>() == 8);
    assert!(offset_of!(WHV_RUN_VP_EXIT_CONTEXT, ExitReason) == 0);
    assert!(offset_of!(WHV_RUN_VP_EXIT_CONTEXT, Reserved) == 4);
    assert!(offset_of!(WHV_RUN_VP_EXIT_CONTEXT, Payload) == 8);
};

// ---- Raw `WinHvPlatform.dll` imports ---------------------------------------------------------

#[link(name = "WinHvPlatform", kind = "raw-dylib")]
unsafe extern "system" {
    /// `WHvGetCapability` (`WinHvPlatform.h`).
    pub fn WHvGetCapability(
        capabilitycode: WHV_CAPABILITY_CODE,
        capabilitybuffer: *mut c_void,
        capabilitybuffersizeinbytes: u32,
        writtensizeinbytes: *mut u32,
    ) -> HRESULT;

    /// `WHvCreatePartition` (`WinHvPlatform.h`).
    pub fn WHvCreatePartition(partition: *mut WHV_PARTITION_HANDLE) -> HRESULT;

    /// `WHvSetPartitionProperty` (`WinHvPlatform.h`).
    pub fn WHvSetPartitionProperty(
        partition: WHV_PARTITION_HANDLE,
        propertycode: WHV_PARTITION_PROPERTY_CODE,
        propertybuffer: *const c_void,
        propertybuffersizeinbytes: u32,
    ) -> HRESULT;

    /// `WHvSetupPartition` (`WinHvPlatform.h`).
    pub fn WHvSetupPartition(partition: WHV_PARTITION_HANDLE) -> HRESULT;

    /// `WHvDeletePartition` (`WinHvPlatform.h`).
    pub fn WHvDeletePartition(partition: WHV_PARTITION_HANDLE) -> HRESULT;

    /// `WHvMapGpaRange` (`WinHvPlatform.h`).
    pub fn WHvMapGpaRange(
        partition: WHV_PARTITION_HANDLE,
        sourceaddress: *const c_void,
        guestaddress: u64,
        sizeinbytes: u64,
        flags: WHV_MAP_GPA_RANGE_FLAGS,
    ) -> HRESULT;

    /// `WHvUnmapGpaRange` (`WinHvPlatform.h`).
    pub fn WHvUnmapGpaRange(
        partition: WHV_PARTITION_HANDLE,
        guestaddress: u64,
        sizeinbytes: u64,
    ) -> HRESULT;

    /// `WHvCreateVirtualProcessor` (`WinHvPlatform.h`).
    pub fn WHvCreateVirtualProcessor(
        partition: WHV_PARTITION_HANDLE,
        vpindex: u32,
        flags: u32,
    ) -> HRESULT;

    /// `WHvDeleteVirtualProcessor` (`WinHvPlatform.h`).
    pub fn WHvDeleteVirtualProcessor(
        partition: WHV_PARTITION_HANDLE,
        vpindex: u32,
    ) -> HRESULT;

    /// `WHvRunVirtualProcessor` (`WinHvPlatform.h`).
    pub fn WHvRunVirtualProcessor(
        partition: WHV_PARTITION_HANDLE,
        vpindex: u32,
        exitcontext: *mut c_void,
        exitcontextsizeinbytes: u32,
    ) -> HRESULT;

    /// `WHvGetVirtualProcessorRegisters` (`WinHvPlatform.h`).
    pub fn WHvGetVirtualProcessorRegisters(
        partition: WHV_PARTITION_HANDLE,
        vpindex: u32,
        registernames: *const WHV_REGISTER_NAME,
        registercount: u32,
        registervalues: *mut WHV_REGISTER_VALUE,
    ) -> HRESULT;

    /// `WHvSetVirtualProcessorRegisters` (`WinHvPlatform.h`).
    pub fn WHvSetVirtualProcessorRegisters(
        partition: WHV_PARTITION_HANDLE,
        vpindex: u32,
        registernames: *const WHV_REGISTER_NAME,
        registercount: u32,
        registervalues: *const WHV_REGISTER_VALUE,
    ) -> HRESULT;
}

// ---- Typed errors & flags --------------------------------------------------------------------

/// Typed WHPX failure (never a raw integer or silent fallback).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WhvError {
    /// A `WinHvPlatform.dll` call returned a failing `HRESULT`.
    HResult(HRESULT),
    /// A mapping request failed page-alignment or `AnonymousPrivateGuestRam` bounds validation.
    Range(WhvMapRangeError),
    /// Caller supplied mismatched register-name and value slice lengths or invalid parameters.
    InvalidArgs,
    /// Underlying Win32 memory allocation error.
    Os(WinError),
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn check_hr(hr: HRESULT) -> Result<(), WhvError> {
    if hr < 0 { Err(WhvError::HResult(hr)) } else { Ok(()) }
}

flag_set! {
    /// Stage-2 GPA access permissions for [`WhvPartition::map_gpa_range`].
    WhvMapGpaRangeFlags: u32 {
        /// Guest may read from the mapped GPA range.
        READ = WHvMapGpaRangeFlagRead;
        /// Guest may write to the mapped GPA range.
        WRITE = WHvMapGpaRangeFlagWrite;
        /// Guest may execute code from the mapped GPA range (host pages stay non-executable!).
        EXECUTE = WHvMapGpaRangeFlagExecute;
        /// Track dirty pages in the mapped GPA range.
        TRACK_DIRTY = WHvMapGpaRangeFlagTrackDirtyPages;
    }
}

// ---- SPTM-safe `AnonymousPrivateGuestRam` proof type -----------------------------------------

/// Fresh anonymous private host RAM (`VirtualAlloc(MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)`),
/// never executable on the host, never file-backed, never shared.
///
/// Only a slice of an [`AnonymousPrivateGuestRam`] can be passed to [`WhvPartition::map_gpa_range`],
/// enforcing the `hvbox.md` host-safety contract by construction (Rule 73, Rule 74).
pub struct AnonymousPrivateGuestRam {
    base: NonNull<c_void>,
    len: usize,
}

// SAFETY: `AnonymousPrivateGuestRam` uniquely owns its private virtual memory allocation.
unsafe impl Send for AnonymousPrivateGuestRam {}
// SAFETY: shared immutable reads (`as_slice`) are synchronized by Rust's borrow rules.
unsafe impl Sync for AnonymousPrivateGuestRam {}

impl AnonymousPrivateGuestRam {
    /// Allocates `bytes` (must be non-zero and 4 KiB page-aligned) of zeroed, anonymous,
    /// private, non-executable (`PAGE_READWRITE`) host RAM for a WHPX guest.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn allocate(bytes: usize) -> Result<AnonymousPrivateGuestRam, WhvError> {
        let mask = match usize::try_from(WHPX_PAGE_SIZE.wrapping_sub(1)) {
            Ok(m) => m,
            Err(_) => return Err(WhvError::InvalidArgs),
        };
        if bytes == 0 || (bytes & mask) != 0 {
            return Err(WhvError::Range(WhvMapRangeError::Unaligned));
        }
        // SAFETY: null base address allocates a brand-new private anonymous `PAGE_READWRITE`
        // region owned exclusively by the returned `AnonymousPrivateGuestRam`.
        let ptr = unsafe {
            VirtualAlloc(core::ptr::null(), bytes, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)
        };
        let Some(base) = NonNull::new(ptr) else {
            return Err(WhvError::Os(WinError::last()));
        };
        Ok(AnonymousPrivateGuestRam { base, len: bytes })
    }

    /// Length of this guest RAM region in bytes (always a positive multiple of 4096).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Always `false` because empty guest RAM cannot be constructed.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Borrows the host view of guest RAM as read-only bytes.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `self.base` points to `self.len` committed `PAGE_READWRITE` bytes owned by `self`.
        unsafe { core::slice::from_raw_parts(self.base.as_ptr().cast(), self.len) }
    }

    /// Borrows the host view of guest RAM as mutable bytes (for copying guest binaries/inputs in).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: `self.base` points to `self.len` committed `PAGE_READWRITE` bytes uniquely owned by `self`.
        unsafe { core::slice::from_raw_parts_mut(self.base.as_ptr().cast(), self.len) }
    }

    /// Intentionally leaks the host allocation (used only if partition teardown fails while the
    /// hypervisor might still reference these pages, matching `hvbox.md`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn leak_on_teardown_failure(self) {
        core::mem::forget(self);
    }
}

impl Drop for AnonymousPrivateGuestRam {
    fn drop(&mut self) {
        // SAFETY: `self.base` is the reservation base returned by `VirtualAlloc`, and `self` owns it.
        unsafe { VirtualFree(self.base.as_ptr(), 0, MEM_RELEASE) };
    }
}

// ---- Typed Partition & Virtual Processor wrappers --------------------------------------------

/// Queries `WHvGetCapability(WHvCapabilityCodeHypervisorPresent)` to check whether WHPX is enabled.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn hypervisor_present() -> Result<bool, WhvError> {
    let mut present: u32 = 0;
    let mut written: u32 = 0;
    let size = match u32::try_from(size_of::<u32>()) {
        Ok(n) => n,
        Err(_) => return Err(WhvError::InvalidArgs),
    };
    // SAFETY: `present` and `written` are live stack `u32`s matching `WHvCapabilityCodeHypervisorPresent`.
    check_hr(unsafe {
        WHvGetCapability(
            WHvCapabilityCodeHypervisorPresent,
            (&raw mut present).cast(),
            size,
            &raw mut written,
        )
    })?;
    Ok(present != 0)
}

/// Owned Windows Hypervisor Platform partition (`WHvCreatePartition` .. `WHvDeletePartition`).
#[repr(transparent)]
pub struct WhvPartition(WHV_PARTITION_HANDLE);

impl WhvPartition {
    /// Creates an unconfigured WHPX partition.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create() -> Result<WhvPartition, WhvError> {
        let mut handle = WHV_PARTITION_HANDLE::NULL;
        // SAFETY: `handle` is a live output pointer written by `WHvCreatePartition`.
        check_hr(unsafe { WHvCreatePartition(&raw mut handle) })?;
        if handle.is_null() {
            return Err(WhvError::Os(WinError(ERROR_NOT_SUPPORTED)));
        }
        Ok(WhvPartition(handle))
    }

    /// Sets the number of virtual processors for this partition (`WHvPartitionPropertyCodeProcessorCount`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_processor_count(&self, count: u32) -> Result<(), WhvError> {
        if count == 0 {
            return Err(WhvError::InvalidArgs);
        }
        let size = match u32::try_from(size_of::<u32>()) {
            Ok(n) => n,
            Err(_) => return Err(WhvError::InvalidArgs),
        };
        // SAFETY: `count` is a live `u32` matching `WHvPartitionPropertyCodeProcessorCount`.
        check_hr(unsafe {
            WHvSetPartitionProperty(
                self.0,
                WHvPartitionPropertyCodeProcessorCount,
                (&raw const count).cast(),
                size,
            )
        })
    }

    /// Finalizes partition setup (`WHvSetupPartition`) before mapping memory or creating VPs.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn setup(&self) -> Result<(), WhvError> {
        // SAFETY: `self.0` is an owned live WHPX partition handle.
        check_hr(unsafe { WHvSetupPartition(self.0) })
    }

    /// Maps `[host_offset .. host_offset + size_in_bytes)` of an [`AnonymousPrivateGuestRam`]
    /// into guest physical address `guest_address` with `flags`.
    ///
    /// # Safety
    ///
    /// Caller must keep `ram` alive and unmoved until [`Self::unmap_gpa_range`] succeeds or this
    /// partition is deleted (`Drop`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn map_gpa_range(
        &self,
        ram: &AnonymousPrivateGuestRam,
        host_offset: usize,
        guest_address: u64,
        size_in_bytes: u64,
        flags: WhvMapGpaRangeFlags,
    ) -> Result<(), WhvError> {
        if let Err(err) = whpx_validate_gpa_mapping(ram.len(), host_offset, guest_address, size_in_bytes) {
            return Err(WhvError::Range(err));
        }
        // SAFETY: `whpx_validate_gpa_mapping` proved `host_offset + size_in_bytes <= ram.len()`,
        // so `add(host_offset)` stays strictly inside the `AnonymousPrivateGuestRam` allocation.
        let src = unsafe { ram.base.as_ptr().cast::<u8>().add(host_offset) };
        // SAFETY: `src` points to `size_in_bytes` valid 4 KiB-aligned anonymous private pages,
        // and caller guarantees `ram` outlives the GPA mapping.
        check_hr(unsafe {
            WHvMapGpaRange(self.0, src.cast(), guest_address, size_in_bytes, flags.bits())
        })
    }

    /// Unmaps `[guest_address .. guest_address + size_in_bytes)` from the partition's GPA space.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn unmap_gpa_range(&self, guest_address: u64, size_in_bytes: u64) -> Result<(), WhvError> {
        let mask = WHPX_PAGE_SIZE.wrapping_sub(1);
        if size_in_bytes == 0 || (guest_address & mask) != 0 || (size_in_bytes & mask) != 0 {
            return Err(WhvError::Range(WhvMapRangeError::Unaligned));
        }
        // SAFETY: `self.0` is an owned live WHPX partition handle.
        check_hr(unsafe { WHvUnmapGpaRange(self.0, guest_address, size_in_bytes) })
    }

    /// Creates virtual processor `vp_index` scoped to the lifetime of `&self` so it is always
    /// destroyed before the partition drops.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_virtual_processor(&self, vp_index: u32) -> Result<WhvVirtualProcessor<'_>, WhvError> {
        // SAFETY: `self.0` is a live set-up partition handle.
        check_hr(unsafe { WHvCreateVirtualProcessor(self.0, vp_index, 0) })?;
        Ok(WhvVirtualProcessor { partition: self, vp_index })
    }

    /// Borrows the raw `WHV_PARTITION_HANDLE`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn raw(&self) -> WHV_PARTITION_HANDLE {
        self.0
    }
}

impl Drop for WhvPartition {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: `WhvPartition` uniquely owns `self.0`, and all `WhvVirtualProcessor<'_>`
            // borrows have already dropped.
            unsafe { WHvDeletePartition(self.0) };
        }
    }
}

/// Scoped WHPX virtual processor handle; calls `WHvDeleteVirtualProcessor` on [`Drop`].
pub struct WhvVirtualProcessor<'p> {
    partition: &'p WhvPartition,
    vp_index: u32,
}

impl WhvVirtualProcessor<'_> {
    /// Runs the virtual processor until the next VM exit, writing the exit details into `exit`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn run(&mut self, exit: &mut WHV_RUN_VP_EXIT_CONTEXT) -> Result<(), WhvError> {
        let size = match u32::try_from(size_of::<WHV_RUN_VP_EXIT_CONTEXT>()) {
            Ok(n) => n,
            Err(_) => return Err(WhvError::InvalidArgs),
        };
        // SAFETY: `exit` is a live `WHV_RUN_VP_EXIT_CONTEXT` of `size` writable bytes, and
        // `self.partition` is alive for `'p`.
        check_hr(unsafe {
            WHvRunVirtualProcessor(self.partition.0, self.vp_index, core::ptr::from_mut(exit).cast(), size)
        })
    }

    /// Reads the registers named by `names` into `values` (slices must have equal lengths).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn get_registers(
        &self,
        names: &[WHV_REGISTER_NAME],
        values: &mut [WHV_REGISTER_VALUE],
    ) -> Result<(), WhvError> {
        if names.len() != values.len() {
            return Err(WhvError::InvalidArgs);
        }
        if names.is_empty() {
            return Ok(());
        }
        let count = match u32::try_from(names.len()) {
            Ok(n) => n,
            Err(_) => return Err(WhvError::Os(WinError(ERROR_INVALID_PARAMETER))),
        };
        // SAFETY: `names` and `values` have identical length `count` and are live for the call.
        check_hr(unsafe {
            WHvGetVirtualProcessorRegisters(
                self.partition.0,
                self.vp_index,
                names.as_ptr(),
                count,
                values.as_mut_ptr(),
            )
        })
    }

    /// Writes `values` into the registers named by `names` (slices must have equal lengths).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_registers(
        &mut self,
        names: &[WHV_REGISTER_NAME],
        values: &[WHV_REGISTER_VALUE],
    ) -> Result<(), WhvError> {
        if names.len() != values.len() {
            return Err(WhvError::InvalidArgs);
        }
        if names.is_empty() {
            return Ok(());
        }
        let count = match u32::try_from(names.len()) {
            Ok(n) => n,
            Err(_) => return Err(WhvError::Os(WinError(ERROR_INVALID_PARAMETER))),
        };
        // SAFETY: `names` and `values` have identical length `count` and are live for the call.
        check_hr(unsafe {
            WHvSetVirtualProcessorRegisters(
                self.partition.0,
                self.vp_index,
                names.as_ptr(),
                count,
                values.as_ptr(),
            )
        })
    }

    /// Virtual processor index within its partition.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn index(&self) -> u32 {
        self.vp_index
    }
}

impl Drop for WhvVirtualProcessor<'_> {
    fn drop(&mut self) {
        // SAFETY: `self` uniquely owns this virtual processor on the live partition `self.partition`.
        unsafe { WHvDeleteVirtualProcessor(self.partition.0, self.vp_index) };
    }
}
