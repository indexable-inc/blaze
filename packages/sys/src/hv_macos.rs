//! macOS Apple Silicon `Hypervisor.framework` thin driver with SPTM-safe
//! [`AnonymousPrivateGuestRam`] proof enforcement (`#![no_std]`).
//!
//! Host safety contract (`docs/plan/design/hvbox.md`, 2026-11-16 macOS SPTM incident):
//! - **ONLY [`AnonymousPrivateGuestRam`]** — fresh anonymous private `PROT_READ | PROT_WRITE`
//!   memory allocated via `mmap(MAP_PRIVATE | MAP_ANON)` (NEVER executable on the host, NEVER
//!   `MAP_JIT`, NEVER file-backed, NEVER `MAP_SHARED`, NEVER the dyld shared cache) — may be
//!   passed to [`HvVm::map_ipa`]. Passing a file-backed executable page (`XNU_USER_EXEC`) to
//!   `hv_vm_map` causes an unrecoverable macOS SPTM kernel panic.
//! - Dynamically loads `/System/Library/Frameworks/Hypervisor.framework/Hypervisor` via
//!   `dlopen`/`dlsym` (zero static link dependency, zero changes to `blaze-sys-libsystem.txt`).
//! - [`HvVcpu<'_>`] borrows [`HvVm`] so every vCPU is destroyed before `hv_vm_destroy`.

use core::ffi::{CStr, c_void};
use core::mem::{align_of, size_of};
use core::ptr::{NonNull, addr_of, addr_of_mut};

use crate::Errno;
use crate::hv_pure::{
    HV_PAGE_SIZE_16K, HvAarch64Regs, HvExit, HvMapRangeError, HvMemoryAccess, HvStepControl,
    hv_validate_gpa_mapping,
};
use crate::posix::io::{MapFlags, Prot, mmap, munmap};
use crate::power::Image;

// ---- Apple `Hypervisor.framework` AArch64 ABI Constants & Structs ----------------------------

/// `hv_return_t` (`Hypervisor/hv_error.h`).
pub type HvReturn = i32;
pub const HV_SUCCESS: HvReturn = 0;

/// `hv_vcpu_t` (`Hypervisor/hv_vcpu_types.h`).
pub type HvVcpuId = u64;
/// `hv_reg_t` (`Hypervisor/hv_vcpu_types.h`).
pub type HvReg = u32;
/// `hv_sys_reg_t` (`Hypervisor/hv_vcpu_types.h`).
pub type HvSysReg = u16;

/// `hv_exit_reason_t` (`Hypervisor/hv_vcpu_types.h`).
pub const HV_EXIT_REASON_CANCELED: u32 = 0;
pub const HV_EXIT_REASON_EXCEPTION: u32 = 1;
pub const HV_EXIT_REASON_VTIMER_ACTIVATED: u32 = 2;
pub const HV_EXIT_REASON_UNKNOWN: u32 = 3;

/// `hv_reg_t` general register IDs (`Hypervisor/hv_vcpu_types.h`).
pub const HV_REG_X0: HvReg = 0;
pub const HV_REG_PC: HvReg = 31;
pub const HV_REG_CPSR: HvReg = 34;

/// `hv_sys_reg_t` architectural system register IDs (`Hypervisor/hv_vcpu_types.h`).
pub const HV_SYS_REG_SCTLR_EL1: HvSysReg = 0xC080;
pub const HV_SYS_REG_CPACR_EL1: HvSysReg = 0xC082;
pub const HV_SYS_REG_TTBR0_EL1: HvSysReg = 0xC100;
pub const HV_SYS_REG_TCR_EL1: HvSysReg = 0xC102;
pub const HV_SYS_REG_SPSR_EL1: HvSysReg = 0xC200;
pub const HV_SYS_REG_ELR_EL1: HvSysReg = 0xC201;
pub const HV_SYS_REG_SP_EL0: HvSysReg = 0xC208;
pub const HV_SYS_REG_ESR_EL1: HvSysReg = 0xC290;
pub const HV_SYS_REG_FAR_EL1: HvSysReg = 0xC300;
pub const HV_SYS_REG_MAIR_EL1: HvSysReg = 0xC510;
pub const HV_SYS_REG_VBAR_EL1: HvSysReg = 0xC600;
pub const HV_SYS_REG_CNTKCTL_EL1: HvSysReg = 0xC708;
pub const HV_SYS_REG_TPIDR_EL0: HvSysReg = 0xDE82;

/// `hv_vcpu_exit_exception_t` (`Hypervisor/hv_vcpu_types.h`): 24 bytes.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct HvVcpuExitException {
    pub syndrome: u64,
    pub virtual_address: u64,
    pub physical_address: u64,
}

/// `hv_vcpu_exit_t` (`Hypervisor/hv_vcpu_types.h`): 32 bytes.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct HvVcpuExit {
    pub reason: u32,
    pub _pad: u32,
    pub exception: HvVcpuExitException,
}

const _: () = {
    assert!(size_of::<HvVcpuExitException>() == 24 && align_of::<HvVcpuExitException>() == 8);
    assert!(size_of::<HvVcpuExit>() == 32 && align_of::<HvVcpuExit>() == 8);
    assert!(core::mem::offset_of!(HvVcpuExit, reason) == 0);
    assert!(core::mem::offset_of!(HvVcpuExit, exception) == 8);
};

// ---- Typed Errors ----------------------------------------------------------------------------

/// Typed failure returned by the macOS `Hypervisor.framework` driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HvMacosError {
    /// `Hypervisor.framework` could not be opened or lacked a required symbol.
    FrameworkUnavailable,
    /// A `Hypervisor.framework` call returned a non-zero `hv_return_t`.
    HvReturn(HvReturn),
    /// A stage-2 mapping violated 16 KiB alignment or `AnonymousPrivateGuestRam` bounds.
    Range(HvMapRangeError),
    /// Underlying macOS `mmap`/`munmap` error.
    Os(Errno),
    /// `hv_vcpu_create` succeeded but wrote a null `hv_vcpu_exit_t` pointer.
    NullExitPointer,
    /// Run loop reached the caller-supplied maximum exit budget without stopping.
    ExitLimitExceeded,
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn check_hv(ret: HvReturn) -> Result<(), HvMacosError> {
    if ret == HV_SUCCESS { Ok(()) } else { Err(HvMacosError::HvReturn(ret)) }
}

// ---- SPTM-Safe `AnonymousPrivateGuestRam` Proof Type -----------------------------------------

include!("hv_guest_ram.rs");

impl AnonymousPrivateGuestRam {
    /// Allocates `bytes` (must be non-zero and 16 KiB page-aligned on Apple Silicon) of fresh
    /// anonymous private `PROT_READ | PROT_WRITE` guest RAM.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn allocate(bytes: usize) -> Result<AnonymousPrivateGuestRam, HvMacosError> {
        let mask = HV_PAGE_SIZE_16K - 1;
        if bytes == 0 || (crate::usize_to_u64(bytes) & mask) != 0 {
            return Err(HvMacosError::Range(HvMapRangeError::Unaligned));
        }
        Self::map_pages(bytes).map_err(HvMacosError::Os)
    }
}

// ---- Dynamically Loaded `Hypervisor.framework` Dispatch Table --------------------------------

type FnVmCreate = unsafe extern "C" fn(*mut c_void) -> HvReturn;
type FnVmDestroy = unsafe extern "C" fn() -> HvReturn;
type FnVmMap = unsafe extern "C" fn(*mut c_void, u64, usize, u64) -> HvReturn;
type FnVmUnmap = unsafe extern "C" fn(u64, usize) -> HvReturn;
type FnVmProtect = unsafe extern "C" fn(u64, usize, u64) -> HvReturn;
type FnVcpuCreate = unsafe extern "C" fn(*mut HvVcpuId, *mut *mut HvVcpuExit, *mut c_void) -> HvReturn;
type FnVcpuDestroy = unsafe extern "C" fn(HvVcpuId) -> HvReturn;
type FnVcpuRun = unsafe extern "C" fn(HvVcpuId) -> HvReturn;
type FnVcpuGetReg = unsafe extern "C" fn(HvVcpuId, HvReg, *mut u64) -> HvReturn;
type FnVcpuSetReg = unsafe extern "C" fn(HvVcpuId, HvReg, u64) -> HvReturn;
type FnVcpuGetSysReg = unsafe extern "C" fn(HvVcpuId, HvSysReg, *mut u64) -> HvReturn;
type FnVcpuSetSysReg = unsafe extern "C" fn(HvVcpuId, HvSysReg, u64) -> HvReturn;
type FnVcpuSetVtimerMask = unsafe extern "C" fn(HvVcpuId, bool) -> HvReturn;

struct HvApi {
    _framework: Image,
    vm_create: FnVmCreate,
    vm_destroy: FnVmDestroy,
    vm_map: FnVmMap,
    vm_unmap: FnVmUnmap,
    vm_protect: FnVmProtect,
    vcpu_create: FnVcpuCreate,
    vcpu_destroy: FnVcpuDestroy,
    vcpu_run: FnVcpuRun,
    vcpu_get_reg: FnVcpuGetReg,
    vcpu_set_reg: FnVcpuSetReg,
    vcpu_get_sys_reg: FnVcpuGetSysReg,
    vcpu_set_sys_reg: FnVcpuSetSysReg,
    vcpu_set_vtimer_mask: FnVcpuSetVtimerMask,
}

const HV_FRAMEWORK_PATH: &CStr = crate::cstr_from_nul(b"/System/Library/Frameworks/Hypervisor.framework/Hypervisor\0");

impl HvApi {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn load() -> Result<HvApi, HvMacosError> {
        let framework = Image::open(HV_FRAMEWORK_PATH).ok_or(HvMacosError::FrameworkUnavailable)?;
        use core::mem::transmute;
        let resolve = |name: &CStr| {
            let ptr = framework.symbol(name).ok_or(HvMacosError::FrameworkUnavailable)?;
            Ok::<*mut c_void, HvMacosError>(ptr.as_ptr())
        };
        // SAFETY: Each symbol has its hv_vm.h or hv_vcpu.h signature. HvApi
        // keeps the image loaded through the final VM call.
        Ok(unsafe {
            HvApi {
                vm_create: transmute::<*mut c_void, FnVmCreate>(resolve(const { crate::cstr_from_nul(b"hv_vm_create\0") })?),
                vm_destroy: transmute::<*mut c_void, FnVmDestroy>(resolve(const { crate::cstr_from_nul(b"hv_vm_destroy\0") })?),
                vm_map: transmute::<*mut c_void, FnVmMap>(resolve(const { crate::cstr_from_nul(b"hv_vm_map\0") })?),
                vm_unmap: transmute::<*mut c_void, FnVmUnmap>(resolve(const { crate::cstr_from_nul(b"hv_vm_unmap\0") })?),
                vm_protect: transmute::<*mut c_void, FnVmProtect>(resolve(const { crate::cstr_from_nul(b"hv_vm_protect\0") })?),
                vcpu_create: transmute::<*mut c_void, FnVcpuCreate>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_create\0") })?),
                vcpu_destroy: transmute::<*mut c_void, FnVcpuDestroy>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_destroy\0") })?),
                vcpu_run: transmute::<*mut c_void, FnVcpuRun>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_run\0") })?),
                vcpu_get_reg: transmute::<*mut c_void, FnVcpuGetReg>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_get_reg\0") })?),
                vcpu_set_reg: transmute::<*mut c_void, FnVcpuSetReg>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_set_reg\0") })?),
                vcpu_get_sys_reg: transmute::<*mut c_void, FnVcpuGetSysReg>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_get_sys_reg\0") })?),
                vcpu_set_sys_reg: transmute::<*mut c_void, FnVcpuSetSysReg>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_set_sys_reg\0") })?),
                vcpu_set_vtimer_mask: transmute::<*mut c_void, FnVcpuSetVtimerMask>(resolve(const { crate::cstr_from_nul(b"hv_vcpu_set_vtimer_mask\0") })?),
                _framework: framework,
            }
        })
    }
}

// ---- Owned VM & Scoped vCPU Wrappers ---------------------------------------------------------

/// Owned Apple Silicon `Hypervisor.framework` VM (`hv_vm_create` .. `hv_vm_destroy`).
pub struct HvVm {
    api: HvApi,
    destroyed: bool,
}

impl HvVm {
    /// Creates the process's `Hypervisor.framework` VM instance.
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vm_create C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vm_create C fn pointer")]
    pub fn create() -> Result<HvVm, HvMacosError> {
        let api = HvApi::load()?;
        // SAFETY: `hv_vm_create(NULL)` creates a VM with default configuration.
        check_hv(unsafe { (api.vm_create)(core::ptr::null_mut()) })?;
        Ok(HvVm { api, destroyed: false })
    }

    /// Explicitly destroys the VM, surfacing any `hv_vm_destroy` failure so the caller can invoke
    /// [`AnonymousPrivateGuestRam::leak_on_teardown_failure`] if teardown fails (per `hvbox.md`).
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vm_destroy C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vm_destroy C fn pointer")]
    pub fn destroy(mut self) -> Result<(), HvMacosError> {
        self.destroyed = true;
        // SAFETY: `HvVcpu<'_>` borrows `&HvVm` and must not be leaked; `hv_vm_destroy` returns
        // an error code (`HV_BUSY`) if any vCPU is still attached.
        check_hv(unsafe { (self.api.vm_destroy)() })
    }

    /// Maps `[host_offset .. host_offset + size_in_bytes)` of an SPTM-safe
    /// [`AnonymousPrivateGuestRam`] into guest IPA `guest_ipa` with stage-2 `access`.
    ///
    /// # Safety
    ///
    /// Caller must:
    /// 1. Keep `ram` alive and unmoved until [`Self::unmap_ipa`] or [`Self::destroy`] succeeds
    ///    (calling [`AnonymousPrivateGuestRam::leak_on_teardown_failure`] if destroy fails).
    /// 2. Ensure no Rust slice borrows (`as_slice`/`as_mut_slice`) of `ram` overlap concurrent
    ///    guest vCPU execution (`HvVcpu::run`).
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vm_map C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vm_map C fn pointer")]
    pub unsafe fn map_ipa(
        &self,
        ram: &AnonymousPrivateGuestRam,
        host_offset: usize,
        guest_ipa: u64,
        size_in_bytes: u64,
        access: HvMemoryAccess,
    ) -> Result<(), HvMacosError> {
        hv_validate_gpa_mapping(ram.len(), host_offset, guest_ipa, size_in_bytes, HV_PAGE_SIZE_16K)
            .map_err(HvMacosError::Range)?;
        let size_usize = usize::from_ne_bytes(size_in_bytes.to_ne_bytes());
        let src = ram.base.as_ptr().wrapping_add(host_offset);
        // SAFETY: validation bounds the 16 KiB-aligned byte range in private anonymous
        // RW RAM. The caller keeps it live and excludes host slices during guest runs.
        check_hv(unsafe { (self.api.vm_map)(src.cast(), guest_ipa, size_usize, access.bits()) })
    }

    /// Unmaps `[guest_ipa .. guest_ipa + size_in_bytes)` from stage-2 guest physical space.
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vm_unmap C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vm_unmap C fn pointer")]
    pub fn unmap_ipa(&self, guest_ipa: u64, size_in_bytes: u64) -> Result<(), HvMacosError> {
        let mask = HV_PAGE_SIZE_16K - 1;
        if size_in_bytes == 0 || (guest_ipa & mask) != 0 || (size_in_bytes & mask) != 0 {
            return Err(HvMacosError::Range(HvMapRangeError::Unaligned));
        }
        if guest_ipa.checked_add(size_in_bytes).is_none() {
            return Err(HvMacosError::Range(HvMapRangeError::OutOfBounds));
        }
        let size_usize = usize::from_ne_bytes(size_in_bytes.to_ne_bytes());
        // SAFETY: the VM is live and the nonempty IPA range is aligned and cannot wrap.
        check_hv(unsafe { (self.api.vm_unmap)(guest_ipa, size_usize) })
    }

    /// Updates stage-2 permissions on `[guest_ipa .. guest_ipa + size_in_bytes)` (e.g., W^X JIT).
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vm_protect C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vm_protect C fn pointer")]
    pub fn protect_ipa(
        &self,
        guest_ipa: u64,
        size_in_bytes: u64,
        access: HvMemoryAccess,
    ) -> Result<(), HvMacosError> {
        let mask = HV_PAGE_SIZE_16K - 1;
        if size_in_bytes == 0 || (guest_ipa & mask) != 0 || (size_in_bytes & mask) != 0 {
            return Err(HvMacosError::Range(HvMapRangeError::Unaligned));
        }
        if guest_ipa.checked_add(size_in_bytes).is_none() {
            return Err(HvMacosError::Range(HvMapRangeError::OutOfBounds));
        }
        let size_usize = usize::from_ne_bytes(size_in_bytes.to_ne_bytes());
        // SAFETY: the VM is live and the nonempty IPA range is aligned and cannot wrap.
        check_hv(unsafe { (self.api.vm_protect)(guest_ipa, size_usize, access.bits()) })
    }

    /// Creates one vCPU on the calling thread scoped to `&self` so it always drops before `hv_vm_destroy`.
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_create C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_create C fn pointer")]
    pub fn create_vcpu(&self) -> Result<HvVcpu<'_>, HvMacosError> {
        let mut id: HvVcpuId = 0;
        let mut exit_ptr: *mut HvVcpuExit = core::ptr::null_mut();
        // SAFETY: `id` and `exit_ptr` are live output slots; `NULL` config selects defaults.
        check_hv(unsafe {
            (self.api.vcpu_create)(addr_of_mut!(id), addr_of_mut!(exit_ptr), core::ptr::null_mut())
        })?;
        let Some(exit) = NonNull::new(exit_ptr) else {
            // SAFETY: Clean up the created vCPU if the framework returned a null exit pointer.
            check_hv(unsafe { (self.api.vcpu_destroy)(id) })?;
            return Err(HvMacosError::NullExitPointer);
        };
        Ok(HvVcpu { vm: self, id, exit })
    }
}

impl Drop for HvVm {
    fn drop(&mut self) {
        if !self.destroyed {
            // SAFETY: no usable vCPU borrow remains. The framework may reject
            // teardown if a forgotten vCPU is still attached.
            if unsafe { (self.api.vm_destroy)() } != HV_SUCCESS {
                // Drop cannot detach a leaked vCPU. Explicit destroy reports the failure.
            }
        }
    }
}

/// Scoped `Hypervisor.framework` vCPU bound to the calling thread (`hv_vcpu_destroy` on Drop).
pub struct HvVcpu<'v> {
    vm: &'v HvVm,
    id: HvVcpuId,
    exit: NonNull<HvVcpuExit>,
}

impl HvVcpu<'_> {
    /// Runs the vCPU until the next VM exit and returns the normalized [`HvExit`].
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_run C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_run C fn pointer")]
    pub fn run(&mut self) -> Result<HvExit, HvMacosError> {
        // SAFETY: `self.id` is a live vCPU owned by this thread on the live VM `self.vm`.
        check_hv(unsafe { (self.vm.api.vcpu_run)(self.id) })?;
        let ptr = self.exit.as_ptr();
        // SAFETY: `hv_vcpu_create` populated `self.exit` with a kernel-mapped `hv_vcpu_exit_t`;
        // read `reason` field directly (never reading implicit struct padding) and read
        // `exception` fields only when `reason == HV_EXIT_REASON_EXCEPTION`.
        let reason = unsafe { core::ptr::read_volatile(addr_of!((*ptr).reason)) };
        Ok(match reason {
            HV_EXIT_REASON_EXCEPTION => {
                // SAFETY: Kernel populates `exception` whenever `reason == HV_EXIT_REASON_EXCEPTION`.
                let (syndrome, virtual_address, physical_address) = unsafe {
                    (
                        core::ptr::read_volatile(addr_of!((*ptr).exception.syndrome)),
                        core::ptr::read_volatile(addr_of!((*ptr).exception.virtual_address)),
                        core::ptr::read_volatile(addr_of!((*ptr).exception.physical_address)),
                    )
                };
                HvExit::Exception { syndrome, virtual_address, physical_address }
            }
            HV_EXIT_REASON_VTIMER_ACTIVATED => HvExit::VTimer,
            HV_EXIT_REASON_CANCELED => HvExit::Interrupted,
            other => HvExit::Unknown { code: other },
        })
    }

    /// Sets or clears the virtual timer interrupt mask (`hv_vcpu_set_vtimer_mask`).
    ///
    /// Hypervisor.framework automatically masks the vtimer on [`HvExit::VTimer`]; call
    /// `set_vtimer_mask(false)` to re-arm subsequent timer exits.
    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_set_vtimer_mask C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_set_vtimer_mask C fn pointer")]
    pub fn set_vtimer_mask(&mut self, masked: bool) -> Result<(), HvMacosError> {
        // SAFETY: `self.id` is a live vCPU owned by this thread.
        check_hv(unsafe { (self.vm.api.vcpu_set_vtimer_mask)(self.id, masked) })
    }

    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_get_reg C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_get_reg C fn pointer")]
    pub fn get_reg(&self, reg: HvReg) -> Result<u64, HvMacosError> {
        let mut val = 0u64;
        // SAFETY: `self.id` is live and `val` is a writable stack slot.
        check_hv(unsafe { (self.vm.api.vcpu_get_reg)(self.id, reg, addr_of_mut!(val)) })?;
        Ok(val)
    }

    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_set_reg C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_set_reg C fn pointer")]
    pub fn set_reg(&mut self, reg: HvReg, val: u64) -> Result<(), HvMacosError> {
        // SAFETY: `self.id` is live and `set_reg` modifies only guest architectural state.
        check_hv(unsafe { (self.vm.api.vcpu_set_reg)(self.id, reg, val) })
    }

    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_get_sys_reg C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_get_sys_reg C fn pointer")]
    pub fn get_sys_reg(&self, reg: HvSysReg) -> Result<u64, HvMacosError> {
        let mut val = 0u64;
        // SAFETY: `self.id` is live and `val` is a writable stack slot.
        check_hv(unsafe { (self.vm.api.vcpu_get_sys_reg)(self.id, reg, addr_of_mut!(val)) })?;
        Ok(val)
    }

    #[blaze::noalloc(trusted = "Hypervisor.framework hv_vcpu_set_sys_reg C fn pointer")]
    #[blaze::nopanic(trusted = "Hypervisor.framework hv_vcpu_set_sys_reg C fn pointer")]
    pub fn set_sys_reg(&mut self, reg: HvSysReg, val: u64) -> Result<(), HvMacosError> {
        // SAFETY: `self.id` is live and `set_sys_reg` modifies only guest system registers.
        check_hv(unsafe { (self.vm.api.vcpu_set_sys_reg)(self.id, reg, val) })
    }

    /// Reads the complete EL0/EL1 register snapshot needed by `LinuxSentry::step`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn read_regs(&self) -> Result<HvAarch64Regs, HvMacosError> {
        let mut regs = HvAarch64Regs::default();
        let mut reg = HV_REG_X0;
        for slot in &mut regs.x {
            *slot = self.get_reg(reg)?;
            reg = reg.wrapping_add(1);
        }
        regs.pc = self.get_reg(HV_REG_PC)?;
        regs.pstate = self.get_reg(HV_REG_CPSR)?;
        regs.sp_el0 = self.get_sys_reg(HV_SYS_REG_SP_EL0)?;
        regs.tpidr_el0 = self.get_sys_reg(HV_SYS_REG_TPIDR_EL0)?;
        regs.esr_el1 = self.get_sys_reg(HV_SYS_REG_ESR_EL1)?;
        regs.far_el1 = self.get_sys_reg(HV_SYS_REG_FAR_EL1)?;
        regs.elr_el1 = self.get_sys_reg(HV_SYS_REG_ELR_EL1)?;
        regs.spsr_el1 = self.get_sys_reg(HV_SYS_REG_SPSR_EL1)?;
        Ok(regs)
    }

    /// Writes updated mutable EL0/EL1 execution registers (`x0..x30`, `pc`, `pstate`, `sp_el0`,
    /// `tpidr_el0`, `elr_el1`, `spsr_el1`) back into the vCPU before resuming execution.
    /// Read-only exception syndrome registers (`esr_el1`, `far_el1`) are left untouched.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn write_regs(&mut self, regs: &HvAarch64Regs) -> Result<(), HvMacosError> {
        let mut reg = HV_REG_X0;
        for &val in &regs.x {
            self.set_reg(reg, val)?;
            reg = reg.wrapping_add(1);
        }
        self.set_reg(HV_REG_PC, regs.pc)?;
        self.set_reg(HV_REG_CPSR, regs.pstate)?;
        self.set_sys_reg(HV_SYS_REG_SP_EL0, regs.sp_el0)?;
        self.set_sys_reg(HV_SYS_REG_TPIDR_EL0, regs.tpidr_el0)?;
        self.set_sys_reg(HV_SYS_REG_ELR_EL1, regs.elr_el1)?;
        self.set_sys_reg(HV_SYS_REG_SPSR_EL1, regs.spsr_el1)?;
        Ok(())
    }

    /// Bounded vCPU execution loop driving any sans-IO `LinuxSentry::step` callback.
    pub fn drive_loop<F>(
        &mut self,
        max_exits: u64,
        mut on_exit: F,
    ) -> Result<i32, HvMacosError>
    where
        F: FnMut(HvExit, &mut HvAarch64Regs) -> HvStepControl,
    {
        for _ in 0..max_exits {
            let exit = self.run()?;
            let mut regs = self.read_regs()?;
            match on_exit(exit, &mut regs) {
                HvStepControl::Continue => self.write_regs(&regs)?,
                HvStepControl::Stop(code) => return Ok(code),
            }
        }
        Err(HvMacosError::ExitLimitExceeded)
    }
}

impl Drop for HvVcpu<'_> {
    fn drop(&mut self) {
        // SAFETY: `self` uniquely owns this vCPU on the live VM `self.vm`.
        if unsafe { (self.vm.api.vcpu_destroy)(self.id) } != HV_SUCCESS {
            // Drop cannot report the failure or safely retry a possibly recycled ID.
        }
    }
}
