//! Windows Hypervisor Platform (`WinHvPlatform.dll`) `raw-dylib` bindings and SPTM-safe
//! `AnonymousPrivateGuestRam` wrappers (Wave 4 seam).
//!
//! Host safety invariant (matching `docs/plan/design/hvbox.md`):
//! - ONLY [`AnonymousPrivateGuestRam`] — fresh anonymous private `PAGE_READWRITE` pages allocated
//!   via `VirtualAlloc(NULL, bytes, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)` (never executable on
//!   the host, never file-backed, never shared) — may be passed to [`WhvPartition::map_gpa_range`].
//! - Every mapping validates 4 KiB page alignment and strict bounds via
//!   [`crate::win_pure::whpx_validate_gpa_mapping`] before entering `WHvMapGpaRange`.
//! - Virtual processors borrow their owning [`WhvPartition`] so no VP can run after teardown.

use core::ffi::c_void;
use core::mem::{align_of, size_of};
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

// SAFETY: this opaque WHPX token has no thread affinity. Moving it never accesses guest RAM.
unsafe impl Send for WHV_PARTITION_HANDLE {}
// SAFETY: sharing copies only the token. WHPX supports concurrent VPs, and the
// owning partition cannot drop while borrowed. Raw operations remain unsafe.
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
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonMemoryAccess: WHV_RUN_VP_EXIT_REASON = 0x0000_0001;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonUnmappedGpa: WHV_RUN_VP_EXIT_REASON = 0x8000_0000;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonGpaIntercept: WHV_RUN_VP_EXIT_REASON = 0x8000_0001;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonMemoryAccess: WHV_RUN_VP_EXIT_REASON = WHvRunVpExitReasonGpaIntercept;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonX64IoPortAccess: WHV_RUN_VP_EXIT_REASON = 0x0000_0002;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonUnrecoverableException: WHV_RUN_VP_EXIT_REASON = 0x0000_0004;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonUnrecoverableException: WHV_RUN_VP_EXIT_REASON = 0x8000_0021;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonInvalidVpRegisterValue: WHV_RUN_VP_EXIT_REASON = 0x0000_0005;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonInvalidVpRegisterValue: WHV_RUN_VP_EXIT_REASON = 0x8000_0020;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonUnsupportedFeature: WHV_RUN_VP_EXIT_REASON = 0x0000_0006;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonUnsupportedFeature: WHV_RUN_VP_EXIT_REASON = 0x8000_0022;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonX64Halt: WHV_RUN_VP_EXIT_REASON = 0x0000_0008;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonException: WHV_RUN_VP_EXIT_REASON = 0x0000_1002;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonHypercall: WHV_RUN_VP_EXIT_REASON = 0x0000_1005;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonHypercall: WHV_RUN_VP_EXIT_REASON = 0x8000_0050;
#[cfg(target_arch = "x86_64")]
pub const WHvRunVpExitReasonCanceled: WHV_RUN_VP_EXIT_REASON = 0x0000_2001;
#[cfg(target_arch = "aarch64")]
pub const WHvRunVpExitReasonCanceled: WHV_RUN_VP_EXIT_REASON = 0xffff_ffff;

// ---- ABI structs -----------------------------------------------------------------------------

/// `WHV_UINT128` (`WinHvPlatformDefs.h`): 128-bit register value.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[repr(C, align(16))]
pub struct WHV_UINT128 {
    pub Low64: u64,
    pub High64: u64,
}

/// `WHV_REGISTER_VALUE` (`WinHvPlatformDefs.h`): 16-byte aligned register storage.
/// Construct through `Reg128` even for scalars. A register name can select all
/// 16 bytes independently of the value supplied to `set_registers`.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub union WHV_REGISTER_VALUE {
    pub Reg128: WHV_UINT128,
    // Read-only view by crate convention for hv_windows_whpx::read_reg64.
    // Every constructor must initialize Reg128 to keep safe register writes sound.
    pub(crate) Reg64: u64,
}

impl Default for WHV_REGISTER_VALUE {
    fn default() -> Self {
        WHV_REGISTER_VALUE { Reg128: WHV_UINT128 { Low64: 0, High64: 0 } }
    }
}

// Following the common eight-byte header, x64 has a 40-byte VP context
// and a 176-byte union. ARM64 has a reserved u64 and a 256-byte union.
#[cfg(target_arch = "x86_64")]
const EXIT_WORDS: usize = 27;
#[cfg(target_arch = "aarch64")]
const EXIT_WORDS: usize = 33;

/// `WHV_RUN_VP_EXIT_CONTEXT` (WinHvPlatformDefs.h), with architecture-specific payload.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub struct WHV_RUN_VP_EXIT_CONTEXT {
    pub ExitReason: WHV_RUN_VP_EXIT_REASON,
    pub Reserved: u32,
    pub Payload: [u64; EXIT_WORDS],
}

impl Default for WHV_RUN_VP_EXIT_CONTEXT {
    fn default() -> Self {
        WHV_RUN_VP_EXIT_CONTEXT { ExitReason: WHvRunVpExitReasonNone, Reserved: 0, Payload: [0; EXIT_WORDS] }
    }
}

const _: () = {
    assert!(size_of::<WHV_PARTITION_HANDLE>() == size_of::<usize>());
    assert!(size_of::<WHV_UINT128>() == 16 && align_of::<WHV_UINT128>() == 16);
    assert!(size_of::<WHV_REGISTER_VALUE>() == 16 && align_of::<WHV_REGISTER_VALUE>() == 16);
    assert!(align_of::<WHV_RUN_VP_EXIT_CONTEXT>() == 16);
    #[cfg(target_arch = "x86_64")]
    assert!(size_of::<WHV_RUN_VP_EXIT_CONTEXT>() == 224);
    #[cfg(target_arch = "aarch64")]
    assert!(size_of::<WHV_RUN_VP_EXIT_CONTEXT>() == 272);
    assert!(core::mem::offset_of!(WHV_RUN_VP_EXIT_CONTEXT, ExitReason) == 0);
    assert!(core::mem::offset_of!(WHV_RUN_VP_EXIT_CONTEXT, Reserved) == 4);
    assert!(core::mem::offset_of!(WHV_RUN_VP_EXIT_CONTEXT, Payload) == 8);
};

// ---- Raw `WinHvPlatform.dll` imports ---------------------------------------------------------

// SAFETY: WinHvPlatform.h uses the system ABI, HRESULTs, UINT32 buffer
// lengths/register counts and UINT64 GPA ranges. Callers own handle lifetimes,
// buffer validity and synchronization of retained mappings.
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

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WhvMapGpaRangeFlagsDomain {}

impl crate::flags::Domain for WhvMapGpaRangeFlagsDomain {
    const NAME: &'static str = "WhvMapGpaRangeFlags";
}

/// Stage-2 GPA access permissions for [`WhvPartition::map_gpa_range`].
pub type WhvMapGpaRangeFlags = crate::flags::Flags<u32, WhvMapGpaRangeFlagsDomain>;

impl WhvMapGpaRangeFlags {
    /// Guest may read from the mapped GPA range.
    pub const READ: Self = Self::from_bits(WHvMapGpaRangeFlagRead);
    /// Guest may write to the mapped GPA range.
    pub const WRITE: Self = Self::from_bits(WHvMapGpaRangeFlagWrite);
    /// Guest may execute code from the mapped GPA range (host pages stay non-executable!).
    pub const EXECUTE: Self = Self::from_bits(WHvMapGpaRangeFlagExecute);
    /// Track dirty pages in the mapped GPA range.
    pub const TRACK_DIRTY: Self = Self::from_bits(WHvMapGpaRangeFlagTrackDirtyPages);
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

// SAFETY: the reservation has one owner and VirtualFree has no thread affinity.
unsafe impl Send for AnonymousPrivateGuestRam {}
// SAFETY: shared safe access is read-only. Unsafe mappers must exclude
// overlapping guest writes for the full lifetime of every shared slice.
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
        if isize::try_from(bytes).is_err() {
            return Err(WhvError::Range(WhvMapRangeError::OutOfBounds));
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
        // SAFETY: one non-null, zero-initialized allocation of at most isize::MAX
        // bytes lives through this borrow. The mapping contract excludes guest writes.
        unsafe { core::slice::from_raw_parts(self.base.as_ptr().cast(), self.len) }
    }

    /// Borrows the host view of guest RAM as mutable bytes (for copying guest binaries/inputs in).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: the exclusive borrow covers the single non-null, initialized
        // allocation (len <= isize::MAX). Mappers must exclude all guest access.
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
        // SAFETY: mappings have ended by contract. This is the unique original
        // reservation base and MEM_RELEASE requires a zero size.
        // Drop cannot return a release error. On failure the unmapped reservation
        // stays allocated until process exit.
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
            core::ptr::addr_of_mut!(present).cast(),
            size,
            core::ptr::addr_of_mut!(written),
        )
    })?;
    if written != size {
        return Err(WhvError::InvalidArgs);
    }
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
        check_hr(unsafe { WHvCreatePartition(core::ptr::addr_of_mut!(handle)) })?;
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
                core::ptr::addr_of!(count).cast(),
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
    /// Keep the allocation committed and alive until successful unmap or partition
    /// deletion, even if the partition is forgotten. Synchronize every VP and
    /// mapping alias with host access. No guest writes may overlap a shared slice,
    /// and no guest access may overlap a mutable slice of the mapped bytes.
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
        let src = ram.base.as_ptr().cast::<u8>().wrapping_add(host_offset);
        // SAFETY: validation proves aligned, nonwrapping ranges inside the live
        // allocation and GPA space. The caller preserves backing and excludes
        // conflicting host borrows through unmap or partition deletion.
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
        if guest_address.checked_add(size_in_bytes).is_none() {
            return Err(WhvError::Range(WhvMapRangeError::OutOfBounds));
        }
        // SAFETY: the partition is live and the nonempty GPA range is aligned
        // and nonwrapping. WHPX validates its mapping state.
        check_hr(unsafe { WHvUnmapGpaRange(self.0, guest_address, size_in_bytes) })
    }

    /// Creates virtual processor `vp_index` scoped to the lifetime of `&self`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_virtual_processor(&self, vp_index: u32) -> Result<WhvVirtualProcessor<'_>, WhvError> {
        // SAFETY: the borrowed partition is live. WHPX validates setup and
        // index availability, and the reserved flags are zero.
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
            // SAFETY: we own the partition and no borrowed VP can still run.
            // Returning after failure could let the owner free still-mapped RAM.
            if unsafe { WHvDeletePartition(self.0) } < 0 {
                super::threading::abort();
            }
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
        // SAFETY: this exclusive VP borrow keeps the partition live. The
        // 16-aligned output spans the native context and remains exclusively
        // writable for the call. Mappers guarantee guest memory access.
        check_hr(unsafe {
            WHvRunVirtualProcessor(
                self.partition.0,
                self.vp_index,
                core::ptr::from_mut(exit).cast(),
                size,
            )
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
        // SAFETY: live VP, count readable names and count disjoint, exclusively
        // writable 16-aligned union slots, all borrowed for the synchronous call.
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
        // SAFETY: live VP, count names and count 16-aligned values borrowed
        // for this call. All constructors initialize Reg128, so even a
        // full-width register selected by a caller has 16 initialized bytes.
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
        // The partition still owns any VP left behind and deletes it on teardown.
        unsafe { WHvDeleteVirtualProcessor(self.partition.0, self.vp_index) };
    }
}
