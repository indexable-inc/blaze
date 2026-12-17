//! Linux ARM64 `/dev/kvm` thin hypervisor driver with anonymous-private
//! [`AnonymousPrivateGuestRam`] proof enforcement (`#![no_std]`, zero libc, raw syscalls only).
//!
//! Drives the exact same sans-IO `LinuxSentry::step` callback shape as `crate::hv_macos` and
//! `crate::hv_windows_whpx`:
//! - Opens `/dev/kvm` via `crate::linux::openat`, verifies `KVM_GET_API_VERSION == 12`, creates
//!   a VM (`KVM_CREATE_VM`), maps only validated [`AnonymousPrivateGuestRam`] regions via
//!   `KVM_SET_USER_MEMORY_REGION`, initializes an ARM64 vCPU via `KVM_ARM_PREFERRED_TARGET` +
//!   `KVM_ARM_VCPU_INIT`, maps `struct kvm_run`, and runs `KVM_RUN` in a bounded loop.

use core::ffi::{c_ulong, c_void};
use core::mem::{align_of, size_of};
use core::ptr::{NonNull, addr_of, addr_of_mut};

use crate::hv_pure::{
    HV_PAGE_SIZE_4K, HvAarch64Regs, HvExit, HvMapRangeError, HvMemoryAccess, HvStepControl,
    hv_validate_gpa_mapping,
};
use crate::linux::fdctl::ioctl;
use crate::linux::{CWD, MapFlags, OpenFlags, OwnedFd, Prot, mmap, munmap, openat};
use crate::{Errno, Path};

// ---- Linux `/dev/kvm` ARM64 UAPI Constants (`linux/kvm.h`, `asm/kvm.h`) ----------------------

pub const KVM_API_VERSION: i32 = 12;

pub const KVM_GET_API_VERSION: c_ulong = 0xAE00;
pub const KVM_CREATE_VM: c_ulong = 0xAE01;
pub const KVM_GET_VCPU_MMAP_SIZE: c_ulong = 0xAE04;
pub const KVM_CREATE_VCPU: c_ulong = 0xAE41;
pub const KVM_RUN: c_ulong = 0xAE80;
/// `_IOW(0xAE, 0x46, struct kvm_userspace_memory_region)` (32 bytes).
pub const KVM_SET_USER_MEMORY_REGION: c_ulong = 0x4020_AE46;
/// `_IOW(0xAE, 0xAB, struct kvm_one_reg)` (16 bytes).
pub const KVM_GET_ONE_REG: c_ulong = 0x4010_AEAB;
/// `_IOW(0xAE, 0xAC, struct kvm_one_reg)` (16 bytes).
pub const KVM_SET_ONE_REG: c_ulong = 0x4010_AEAC;
/// `_IOW(0xAE, 0xAE, struct kvm_vcpu_init)` (32 bytes).
pub const KVM_ARM_VCPU_INIT: c_ulong = 0x4020_AEAE;
/// `_IOR(0xAE, 0xAF, struct kvm_vcpu_init)` (32 bytes).
pub const KVM_ARM_PREFERRED_TARGET: c_ulong = 0x8020_AEAF;

pub const KVM_MEM_READONLY: u32 = 1 << 1;

pub const KVM_EXIT_UNKNOWN: u32 = 0;
pub const KVM_EXIT_EXCEPTION: u32 = 1;
pub const KVM_EXIT_HYPERCALL: u32 = 3;
pub const KVM_EXIT_MMIO: u32 = 6;
pub const KVM_EXIT_SHUTDOWN: u32 = 8;
pub const KVM_EXIT_INTR: u32 = 10;
pub const KVM_EXIT_SYSTEM_EVENT: u32 = 24;
pub const KVM_SYSTEM_EVENT_SHUTDOWN: u32 = 1;

/// ARM64 `KVM_GET_ONE_REG` / `KVM_SET_ONE_REG` register ID builders (`asm/kvm.h`).
pub const KVM_REG_ARM64: u64 = 0x6000_0000_0000_0000;
pub const KVM_REG_SIZE_MASK: u64 = 0x00F0_0000_0000_0000;
pub const KVM_REG_SIZE_U64: u64 = 0x0030_0000_0000_0000;
pub const KVM_REG_ARM_CORE: u64 = 0x0010_0000;
pub const KVM_REG_ARM64_SYSREG: u64 = 0x0013_0000;

/// Core GP register ID for `x0..=x30` (word index `2 * reg` in `struct user_pt_regs`).
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn kvm_arm64_core_reg_x(idx: u64) -> u64 {
    KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | ((idx & 0x1F) << 1)
}

pub const KVM_REG_ARM64_SP_EL0: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 62;
pub const KVM_REG_ARM64_PC: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 64;
pub const KVM_REG_ARM64_PSTATE: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 66;
pub const KVM_REG_ARM64_SP_EL1: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 68;
pub const KVM_REG_ARM64_ELR_EL1: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 70;
pub const KVM_REG_ARM64_SPSR_EL1: u64 = KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | 72;

/// Architectural system register ID (`(op0 << 14) | (op1 << 11) | (crn << 7) | (crm << 3) | op2`).
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn kvm_arm64_sysreg(op0: u64, op1: u64, crn: u64, crm: u64, op2: u64) -> u64 {
    KVM_REG_ARM64
        | KVM_REG_SIZE_U64
        | KVM_REG_ARM64_SYSREG
        | ((op0 & 0x3) << 14)
        | ((op1 & 0x7) << 11)
        | ((crn & 0xF) << 7)
        | ((crm & 0xF) << 3)
        | (op2 & 0x7)
}

pub const KVM_SYSREG_ESR_EL1: u64 = kvm_arm64_sysreg(3, 0, 5, 2, 0);
pub const KVM_SYSREG_FAR_EL1: u64 = kvm_arm64_sysreg(3, 0, 6, 0, 0);
pub const KVM_SYSREG_VBAR_EL1: u64 = kvm_arm64_sysreg(3, 0, 12, 0, 0);
pub const KVM_SYSREG_TPIDR_EL0: u64 = kvm_arm64_sysreg(3, 3, 13, 0, 2);

// ---- Linux KVM ABI Structs -------------------------------------------------------------------

/// `struct kvm_userspace_memory_region` (`linux/kvm.h`): 32 bytes.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct KvmUserspaceMemoryRegion {
    pub slot: u32,
    pub flags: u32,
    pub guest_phys_addr: u64,
    pub memory_size: u64,
    pub userspace_addr: u64,
}

/// `struct kvm_vcpu_init` (`asm/kvm.h`): 32 bytes.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct KvmVcpuInit {
    pub target: u32,
    pub features: [u32; 7],
}

/// `struct kvm_one_reg` (`linux/kvm.h`): 16 bytes.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct KvmOneReg {
    pub id: u64,
    pub addr: u64,
}

/// Prefix of `struct kvm_run` (`linux/kvm.h`) covering `exit_reason` and MMIO payload.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct KvmRunMmio {
    pub phys_addr: u64,
    pub data: [u8; 8],
    pub len: u32,
    pub is_write: u8,
    pub _pad: [u8; 3],
}

#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct KvmRunHeader {
    pub request_interrupt_window: u8,
    pub immediate_exit: u8,
    pub padding1: [u8; 6],
    pub exit_reason: u32,
    pub ready_for_interrupt_injection: u8,
    pub if_flag: u8,
    pub flags: u16,
    pub cr8: u64,
    pub apic_base: u64,
    pub mmio: KvmRunMmio,
}

const _: () = {
    assert!(size_of::<KvmUserspaceMemoryRegion>() == 32 && align_of::<KvmUserspaceMemoryRegion>() == 8);
    assert!(size_of::<KvmVcpuInit>() == 32);
    assert!(size_of::<KvmOneReg>() == 16);
    assert!(core::mem::offset_of!(KvmRunHeader, exit_reason) == 8);
    assert!(core::mem::offset_of!(KvmRunHeader, mmio) == 32);
    assert!(core::mem::offset_of!(KvmRunMmio, phys_addr) == 0);
    assert!(core::mem::offset_of!(KvmRunMmio, data) == 8);
    assert!(core::mem::offset_of!(KvmRunMmio, len) == 16);
    assert!(core::mem::offset_of!(KvmRunMmio, is_write) == 20);
};

// ---- Typed Errors & `AnonymousPrivateGuestRam` Proof Type ------------------------------------

/// Typed failure returned by the Linux `/dev/kvm` driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KvmError {
    Os(Errno),
    UnsupportedApiVersion(i32),
    Range(HvMapRangeError),
    InvalidMmapSize(i32),
    InvalidRegisterSize,
    ExitLimitExceeded,
}

include!("hv_guest_ram.rs");

impl AnonymousPrivateGuestRam {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn allocate(bytes: usize) -> Result<AnonymousPrivateGuestRam, KvmError> {
        let mask = HV_PAGE_SIZE_4K - 1;
        if bytes == 0 || (crate::usize_to_u64(bytes) & mask) != 0 {
            return Err(KvmError::Range(HvMapRangeError::Unaligned));
        }
        Self::map_pages(bytes).map_err(KvmError::Os)
    }
}

// ---- Owned KVM VM & Scoped vCPU Wrappers -----------------------------------------------------

/// Owned Linux `/dev/kvm` VM (`KVM_CREATE_VM`).
pub struct KvmVm {
    _kvm_fd: OwnedFd,
    vm_fd: OwnedFd,
    vcpu_mmap_size: usize,
}

impl KvmVm {
    /// Opens `/dev/kvm`, checks `KVM_GET_API_VERSION == 12`, and creates one VM.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create() -> Result<KvmVm, KvmError> {
        let path = Path::from_bytes_with_nul(b"/dev/kvm\0").ok_or(KvmError::Os(Errno::Inval))?;
        let kvm_fd = openat(CWD, path, OpenFlags::READ_WRITE.with(OpenFlags::CLOSE_ON_EXEC), 0)
            .map_err(KvmError::Os)?;
        // SAFETY: `KVM_GET_API_VERSION` takes no pointer argument.
        let version = unsafe { ioctl(kvm_fd.fd(), KVM_GET_API_VERSION, core::ptr::null_mut()) }
            .map_err(KvmError::Os)?;
        if version != KVM_API_VERSION {
            return Err(KvmError::UnsupportedApiVersion(version));
        }
        // SAFETY: `KVM_GET_VCPU_MMAP_SIZE` takes no pointer argument.
        let mmap_raw = unsafe { ioctl(kvm_fd.fd(), KVM_GET_VCPU_MMAP_SIZE, core::ptr::null_mut()) }
            .map_err(KvmError::Os)?;
        let Ok(vcpu_mmap_size) = usize::try_from(mmap_raw) else {
            return Err(KvmError::InvalidMmapSize(mmap_raw));
        };
        if vcpu_mmap_size < size_of::<KvmRunHeader>() {
            return Err(KvmError::InvalidMmapSize(mmap_raw));
        }
        // SAFETY: `KVM_CREATE_VM` with arg 0 creates a new VM fd owned by this process.
        let vm_raw = unsafe { ioctl(kvm_fd.fd(), KVM_CREATE_VM, core::ptr::null_mut()) }
            .map_err(KvmError::Os)?;
        // SAFETY: `vm_raw` is a fresh open file descriptor returned by `KVM_CREATE_VM`.
        let vm_fd = unsafe { OwnedFd::from_raw(vm_raw) };
        Ok(KvmVm { _kvm_fd: kvm_fd, vm_fd, vcpu_mmap_size })
    }

    /// Maps `[host_offset .. host_offset + size_in_bytes)` of an [`AnonymousPrivateGuestRam`]
    /// into guest physical slot `slot` (validating alignment against `host_page_size`, e.g. 4 KiB
    /// or 64 KiB on ARM64 Linux kernels).
    ///
    /// # Safety
    ///
    /// Caller must:
    /// 1. Keep `ram` alive and unmoved until this slot is cleared (`memory_size = 0`) or `self` drops.
    /// 2. Ensure no Rust slice borrows (`as_slice`/`as_mut_slice`) of `ram` overlap concurrent
    ///    guest vCPU execution (`KvmVcpu::run`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn set_user_memory_region(
        &self,
        slot: u32,
        ram: &AnonymousPrivateGuestRam,
        host_offset: usize,
        guest_phys_addr: u64,
        size_in_bytes: u64,
        access: HvMemoryAccess,
    ) -> Result<(), KvmError> {
        // SAFETY: forwards caller's identical safety contract with standard 4 KiB page granularity.
        unsafe {
            self.set_user_memory_region_aligned(
                slot,
                ram,
                host_offset,
                guest_phys_addr,
                size_in_bytes,
                HV_PAGE_SIZE_4K,
                access,
            )
        }
    }

    /// Maps an [`AnonymousPrivateGuestRam`] range with explicit host page-size alignment validation.
    ///
    /// # Safety
    ///
    /// Same safety contract as [`Self::set_user_memory_region`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn set_user_memory_region_aligned(
        &self,
        slot: u32,
        ram: &AnonymousPrivateGuestRam,
        host_offset: usize,
        guest_phys_addr: u64,
        size_in_bytes: u64,
        host_page_size: u64,
        access: HvMemoryAccess,
    ) -> Result<(), KvmError> {
        hv_validate_gpa_mapping(ram.len(), host_offset, guest_phys_addr, size_in_bytes, host_page_size)
            .map_err(KvmError::Range)?;
        let src = ram.base.as_ptr().wrapping_add(host_offset);
        let flags = if (access.bits() & HvMemoryAccess::WRITE.bits()) == 0 {
            KVM_MEM_READONLY
        } else {
            0
        };
        let mut region = KvmUserspaceMemoryRegion {
            slot,
            flags,
            guest_phys_addr,
            memory_size: size_in_bytes,
            userspace_addr: crate::usize_to_u64(src.expose_provenance()),
        };
        // SAFETY: KVM copies the live repr(C) descriptor synchronously. Validation
        // bounds the backing range, which the caller keeps live and free of host
        // borrows during guest execution until the slot is cleared or the VM dies.
        unsafe { ioctl(self.vm_fd.fd(), KVM_SET_USER_MEMORY_REGION, addr_of_mut!(region).cast()) }
            .map_err(KvmError::Os)?;
        Ok(())
    }

    /// Clears a previously mapped KVM guest physical memory slot (`memory_size = 0`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn clear_user_memory_region(&self, slot: u32, guest_phys_addr: u64) -> Result<(), KvmError> {
        let mut region = KvmUserspaceMemoryRegion {
            slot,
            flags: 0,
            guest_phys_addr,
            memory_size: 0,
            userspace_addr: 0,
        };
        // SAFETY: `memory_size = 0` instructs KVM to delete `slot` without referencing host RAM.
        unsafe { ioctl(self.vm_fd.fd(), KVM_SET_USER_MEMORY_REGION, addr_of_mut!(region).cast()) }
            .map_err(KvmError::Os)?;
        Ok(())
    }

    /// Creates and initializes one ARM64 KVM vCPU scoped to `&self`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_vcpu(&self, vcpu_id: u32) -> Result<KvmVcpu<'_>, KvmError> {
        // SAFETY: `KVM_CREATE_VCPU` takes the vCPU index as an integer argument.
        let vcpu_raw = unsafe {
            ioctl(self.vm_fd.fd(), KVM_CREATE_VCPU, core::ptr::without_provenance_mut(crate::u32_to_usize(vcpu_id)))
        }
        .map_err(KvmError::Os)?;
        // SAFETY: `vcpu_raw` is a fresh open vCPU descriptor returned by `KVM_CREATE_VCPU`.
        let vcpu_fd = unsafe { OwnedFd::from_raw(vcpu_raw) };

        let mut init = KvmVcpuInit::default();
        // SAFETY: `init` is a live output `KvmVcpuInit` for `KVM_ARM_PREFERRED_TARGET`.
        unsafe { ioctl(self.vm_fd.fd(), KVM_ARM_PREFERRED_TARGET, addr_of_mut!(init).cast()) }
            .map_err(KvmError::Os)?;
        // SAFETY: `init` carries the kernel's preferred ARM64 target for `KVM_ARM_VCPU_INIT`.
        unsafe { ioctl(vcpu_fd.fd(), KVM_ARM_VCPU_INIT, addr_of_mut!(init).cast()) }
            .map_err(KvmError::Os)?;

        // SAFETY: Maps the kernel-owned `kvm_run` shared page for `vcpu_fd` (`PROT_READ | PROT_WRITE`, `MAP_SHARED`).
        let run_ptr = unsafe {
            mmap(
                None,
                self.vcpu_mmap_size,
                Prot::READ.with(Prot::WRITE),
                MapFlags::SHARED,
                Some(vcpu_fd.fd()),
                0,
            )
        }
        .map_err(KvmError::Os)?;

        Ok(KvmVcpu { _vm: self, vcpu_fd, run_ptr, run_len: self.vcpu_mmap_size })
    }
}

/// Scoped Linux ARM64 KVM vCPU (`munmap(kvm_run)` + `close(vcpu_fd)` on Drop).
pub struct KvmVcpu<'v> {
    _vm: &'v KvmVm,
    vcpu_fd: OwnedFd,
    run_ptr: NonNull<u8>,
    run_len: usize,
}

impl KvmVcpu<'_> {
    /// Runs `KVM_RUN` until the next exit and returns the normalized [`HvExit`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn run(&mut self) -> Result<HvExit, KvmError> {
        // SAFETY: KVM_RUN has no pointer argument. This exclusive vCPU owns a live
        // run mapping, and slot installers must exclude host borrows during the call.
        let res = unsafe { ioctl(self.vcpu_fd.fd(), KVM_RUN, core::ptr::null_mut()) };
        if let Err(Errno::Intr) = res {
            return Ok(HvExit::Interrupted);
        }
        res.map_err(KvmError::Os)?;
        let hdr_ptr = self.run_ptr.as_ptr().cast::<KvmRunHeader>();
        // SAFETY: `self.run_ptr` is mapped for at least `size_of::<KvmRunHeader>()` bytes by `create_vcpu`;
        // read `exit_reason` first and inspect payload fields only for the active exit variant.
        let exit_reason = unsafe { core::ptr::read_volatile(addr_of!((*hdr_ptr).exit_reason)) };
        Ok(match exit_reason {
            KVM_EXIT_MMIO => {
                // SAFETY: this successful MMIO exit initializes the metadata in
                // the page-aligned run mapping. No new run can overlap this borrow.
                let (phys_addr, len, is_write) = unsafe {
                    (
                        core::ptr::read_volatile(addr_of!((*hdr_ptr).mmio.phys_addr)),
                        core::ptr::read_volatile(addr_of!((*hdr_ptr).mmio.len)),
                        core::ptr::read_volatile(addr_of!((*hdr_ptr).mmio.is_write)),
                    )
                };
                let mut data = [0u8; 8];
                let count = crate::u32_to_usize(len);
                if len == 0 || count > data.len() {
                    return Err(KvmError::Os(Errno::Inval));
                }
                // A read exit requests a response; only writes supply data, and
                // bytes past len may still belong to a previous union variant.
                if is_write != 0 {
                    let mut index = 0usize;
                    while index < count {
                        let byte = data.get_mut(index).ok_or(KvmError::Os(Errno::Inval))?;
                        // SAFETY: KVM initialized this write's first len bytes,
                        // index < len <= 8, and the vCPU is still stopped.
                        *byte = unsafe {
                            core::ptr::read_volatile(addr_of!((*hdr_ptr).mmio.data).cast::<u8>().add(index))
                        };
                        index = index.wrapping_add(1);
                    }
                }
                HvExit::Mmio { phys_addr, data, len, is_write: is_write != 0 }
            }
            KVM_EXIT_INTR => HvExit::Interrupted,
            KVM_EXIT_SHUTDOWN => HvExit::Shutdown,
            KVM_EXIT_SYSTEM_EVENT => {
                // SAFETY: `kvm_run.system_event.type` (`u32`) starts at union offset 32 (same as `mmio`).
                let event_type = unsafe {
                    core::ptr::read_volatile(self.run_ptr.as_ptr().add(32).cast::<u32>())
                };
                if event_type == KVM_SYSTEM_EVENT_SHUTDOWN {
                    HvExit::Shutdown
                } else {
                    HvExit::Unknown { code: KVM_EXIT_SYSTEM_EVENT }
                }
            }
            KVM_EXIT_EXCEPTION | KVM_EXIT_HYPERCALL => HvExit::Exception {
                syndrome: self.get_one_reg(KVM_SYSREG_ESR_EL1)?,
                virtual_address: self.get_one_reg(KVM_SYSREG_FAR_EL1)?,
                physical_address: 0,
            },
            other => HvExit::Unknown { code: other },
        })
    }

    /// Writes MMIO read response bytes into `kvm_run.mmio.data` before resuming after an MMIO read exit.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn write_mmio_read_result(&mut self, data: [u8; 8]) {
        let hdr_ptr = self.run_ptr.as_ptr().cast::<KvmRunHeader>();
        // SAFETY: `self.run_ptr` is uniquely mapped RW for this vCPU and covers `KvmRunHeader`.
        unsafe { core::ptr::write_volatile(addr_of_mut!((*hdr_ptr).mmio.data), data) };
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn get_one_reg(&self, id: u64) -> Result<u64, KvmError> {
        if (id & KVM_REG_SIZE_MASK) != KVM_REG_SIZE_U64 {
            return Err(KvmError::InvalidRegisterSize);
        }
        let mut val = 0u64;
        let mut req = KvmOneReg { id, addr: crate::usize_to_u64(addr_of_mut!(val).expose_provenance()) };
        // SAFETY: `id` was verified to carry `KVM_REG_SIZE_U64`, so the kernel writes at most 8
        // bytes into live stack storage `val`.
        unsafe { ioctl(self.vcpu_fd.fd(), KVM_GET_ONE_REG, addr_of_mut!(req).cast::<c_void>()) }
            .map_err(KvmError::Os)?;
        Ok(val)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_one_reg(&mut self, id: u64, val: u64) -> Result<(), KvmError> {
        if (id & KVM_REG_SIZE_MASK) != KVM_REG_SIZE_U64 {
            return Err(KvmError::InvalidRegisterSize);
        }
        let mut copy = val;
        let mut req = KvmOneReg { id, addr: crate::usize_to_u64(addr_of_mut!(copy).expose_provenance()) };
        // SAFETY: `id` was verified to carry `KVM_REG_SIZE_U64`, so the kernel reads exactly 8
        // bytes from live stack storage `copy`.
        unsafe { ioctl(self.vcpu_fd.fd(), KVM_SET_ONE_REG, addr_of_mut!(req).cast::<c_void>()) }
            .map_err(KvmError::Os)?;
        core::hint::black_box(&mut copy);
        Ok(())
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn read_regs(&self) -> Result<HvAarch64Regs, KvmError> {
        let mut regs = HvAarch64Regs::default();
        let mut idx = 0u64;
        for slot in &mut regs.x {
            *slot = self.get_one_reg(kvm_arm64_core_reg_x(idx))?;
            idx = idx.wrapping_add(1);
        }
        regs.pc = self.get_one_reg(KVM_REG_ARM64_PC)?;
        regs.pstate = self.get_one_reg(KVM_REG_ARM64_PSTATE)?;
        regs.sp_el0 = self.get_one_reg(KVM_REG_ARM64_SP_EL0)?;
        regs.tpidr_el0 = self.get_one_reg(KVM_SYSREG_TPIDR_EL0)?;
        regs.esr_el1 = self.get_one_reg(KVM_SYSREG_ESR_EL1)?;
        regs.far_el1 = self.get_one_reg(KVM_SYSREG_FAR_EL1)?;
        regs.elr_el1 = self.get_one_reg(KVM_REG_ARM64_ELR_EL1)?;
        regs.spsr_el1 = self.get_one_reg(KVM_REG_ARM64_SPSR_EL1)?;
        Ok(regs)
    }

    /// Writes updated mutable EL0/EL1 execution registers (`x0..x30`, `pc`, `pstate`, `sp_el0`,
    /// `tpidr_el0`, `elr_el1`, `spsr_el1`) back into the KVM vCPU before resuming execution.
    /// Read-only exception syndrome registers (`esr_el1`, `far_el1`) are left untouched.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn write_regs(&mut self, regs: &HvAarch64Regs) -> Result<(), KvmError> {
        let mut idx = 0u64;
        for &val in &regs.x {
            self.set_one_reg(kvm_arm64_core_reg_x(idx), val)?;
            idx = idx.wrapping_add(1);
        }
        self.set_one_reg(KVM_REG_ARM64_PC, regs.pc)?;
        self.set_one_reg(KVM_REG_ARM64_PSTATE, regs.pstate)?;
        self.set_one_reg(KVM_REG_ARM64_SP_EL0, regs.sp_el0)?;
        self.set_one_reg(KVM_SYSREG_TPIDR_EL0, regs.tpidr_el0)?;
        self.set_one_reg(KVM_REG_ARM64_ELR_EL1, regs.elr_el1)?;
        self.set_one_reg(KVM_REG_ARM64_SPSR_EL1, regs.spsr_el1)?;
        Ok(())
    }

    /// Bounded KVM vCPU execution loop driving any sans-IO `LinuxSentry::step` callback.
    pub fn drive_loop<F>(&mut self, max_exits: u64, mut on_exit: F) -> Result<i32, KvmError>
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
        Err(KvmError::ExitLimitExceeded)
    }
}

impl Drop for KvmVcpu<'_> {
    fn drop(&mut self) {
        // SAFETY: `self.run_ptr` and `self.run_len` were mapped exclusively for this `KvmVcpu`.
        if unsafe { munmap(self.run_ptr, self.run_len) }.is_err() {}
    }
}
