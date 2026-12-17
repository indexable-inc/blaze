//! Windows Hypervisor Platform (`WinHvPlatform.dll`) normalized AArch64 driver adapter over
//! [`crate::windows::whpx`] (`WhvPartition`, `WhvVirtualProcessor`, [`AnonymousPrivateGuestRam`])
//! (`#![no_std]`).
//!
//! Exposes the exact same [`HvExit`] / [`HvAarch64Regs`] / [`HvStepControl`] / `drive_loop` seam
//! as `crate::hv_macos` and `crate::hv_linux_kvm`, enabling Blaze's kernel-less EL0
//! `LinuxSentry` to run identically on macOS (`HVF`), Linux (`KVM`), and Windows (`WHPX`).
//!
//! Memory safety contract (`hvbox.md`):
//! - Only [`AnonymousPrivateGuestRam`] (`VirtualAlloc(MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)`)
//!   may be mapped into GPA space; host pages remain strictly non-executable, private, and
//!   anonymous.
//! - [`WhpxGuestMemoryVm`] owns `vm: WhpxVm` before `ram: AnonymousPrivateGuestRam` so Rust's
//!   field drop order guarantees `WHvDeletePartition` completes before `VirtualFree`, and
//!   borrowing `&mut self` for every host RAM view statically prevents aliasing live `WhpxVcpu<'_>`
//!   execution.

use crate::hv_pure::{
    HvAarch64Regs, HvExit, HvMemoryAccess, HvStepControl,
};
use crate::windows::whpx::{
    self, AnonymousPrivateGuestRam, WHV_REGISTER_NAME, WHV_REGISTER_VALUE, WHV_UINT128,
    WHV_RUN_VP_EXIT_CONTEXT, WhvError, WhvMapGpaRangeFlags, WhvPartition,
    WhvVirtualProcessor,
};

pub use crate::windows::whpx::AnonymousPrivateGuestRam as WhpxGuestRam;

// ---- Windows SDK ARM64 `WHV_REGISTER_NAME` Constants (`WinHvPlatformDefs.h`) -----------------

/// Base ARM64 general-purpose register ID (`WHvArm64RegisterX0` .. `WHvArm64RegisterX28`).
pub const WHV_ARM64_REG_X0: WHV_REGISTER_NAME = 0x0002_0000;
/// `WHvArm64RegisterFp` (`x29`).
pub const WHV_ARM64_REG_FP: WHV_REGISTER_NAME = 0x0002_001D;
/// `WHvArm64RegisterLr` (`x30`).
pub const WHV_ARM64_REG_LR: WHV_REGISTER_NAME = 0x0002_001E;
/// `WHvArm64RegisterSpEl0`.
pub const WHV_ARM64_REG_SP_EL0: WHV_REGISTER_NAME = 0x0002_0020;
/// `WHvArm64RegisterSpEl1`.
pub const WHV_ARM64_REG_SP_EL1: WHV_REGISTER_NAME = 0x0002_0021;
/// `WHvArm64RegisterPc`.
pub const WHV_ARM64_REG_PC: WHV_REGISTER_NAME = 0x0002_0022;
/// `WHvArm64RegisterPstate`.
pub const WHV_ARM64_REG_PSTATE: WHV_REGISTER_NAME = 0x0002_0023;
/// `WHvArm64RegisterEsrEl1`.
pub const WHV_ARM64_REG_ESR_EL1: WHV_REGISTER_NAME = 0x0004_0008;
/// `WHvArm64RegisterFarEl1`.
pub const WHV_ARM64_REG_FAR_EL1: WHV_REGISTER_NAME = 0x0004_0009;
/// `WHvArm64RegisterVbarEl1`.
pub const WHV_ARM64_REG_VBAR_EL1: WHV_REGISTER_NAME = 0x0004_000C;
/// `WHvArm64RegisterTpidrEl0`.
pub const WHV_ARM64_REG_TPIDR_EL0: WHV_REGISTER_NAME = 0x0004_0011;
/// `WHvArm64RegisterSpsrEl1`.
pub const WHV_ARM64_REG_SPSR_EL1: WHV_REGISTER_NAME = 0x0004_0014;
/// `WHvArm64RegisterElrEl1`.
pub const WHV_ARM64_REG_ELR_EL1: WHV_REGISTER_NAME = 0x0004_0015;

/// Batched ARM64 register list read on every VM exit (31 GPRs + 8 EL0/EL1 control/trap regs).
const READ_REG_NAMES: [WHV_REGISTER_NAME; 39] = [
    WHV_ARM64_REG_X0,
    WHV_ARM64_REG_X0 + 1,
    WHV_ARM64_REG_X0 + 2,
    WHV_ARM64_REG_X0 + 3,
    WHV_ARM64_REG_X0 + 4,
    WHV_ARM64_REG_X0 + 5,
    WHV_ARM64_REG_X0 + 6,
    WHV_ARM64_REG_X0 + 7,
    WHV_ARM64_REG_X0 + 8,
    WHV_ARM64_REG_X0 + 9,
    WHV_ARM64_REG_X0 + 10,
    WHV_ARM64_REG_X0 + 11,
    WHV_ARM64_REG_X0 + 12,
    WHV_ARM64_REG_X0 + 13,
    WHV_ARM64_REG_X0 + 14,
    WHV_ARM64_REG_X0 + 15,
    WHV_ARM64_REG_X0 + 16,
    WHV_ARM64_REG_X0 + 17,
    WHV_ARM64_REG_X0 + 18,
    WHV_ARM64_REG_X0 + 19,
    WHV_ARM64_REG_X0 + 20,
    WHV_ARM64_REG_X0 + 21,
    WHV_ARM64_REG_X0 + 22,
    WHV_ARM64_REG_X0 + 23,
    WHV_ARM64_REG_X0 + 24,
    WHV_ARM64_REG_X0 + 25,
    WHV_ARM64_REG_X0 + 26,
    WHV_ARM64_REG_X0 + 27,
    WHV_ARM64_REG_X0 + 28,
    WHV_ARM64_REG_FP,
    WHV_ARM64_REG_LR,
    WHV_ARM64_REG_PC,
    WHV_ARM64_REG_PSTATE,
    WHV_ARM64_REG_SP_EL0,
    WHV_ARM64_REG_TPIDR_EL0,
    WHV_ARM64_REG_ELR_EL1,
    WHV_ARM64_REG_SPSR_EL1,
    WHV_ARM64_REG_ESR_EL1,
    WHV_ARM64_REG_FAR_EL1,
];

/// The writable prefix excludes the two read-only trap registers.
const WRITE_REG_NAMES: [WHV_REGISTER_NAME; 37] = {
    let [names @ .., _, _] = READ_REG_NAMES;
    names
};

// ---- Typed Errors & Flag Conversion ----------------------------------------------------------

/// Typed failure returned by the Windows WHPX normalized hypervisor driver.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WhpxError {
    /// Windows Hypervisor Platform is not enabled on this machine.
    HypervisorUnavailable,
    /// Underlying `WinHvPlatform.dll` or `VirtualAlloc` error.
    Whv(WhvError),
    /// Run loop reached the caller-supplied maximum exit budget without stopping.
    ExitLimitExceeded,
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn hv_access_to_whpx(access: HvMemoryAccess) -> WhvMapGpaRangeFlags {
    let mut flags = WhvMapGpaRangeFlags::NONE;
    if (access.bits() & HvMemoryAccess::READ.bits()) != 0 {
        flags = flags.with(WhvMapGpaRangeFlags::READ);
    }
    if (access.bits() & HvMemoryAccess::WRITE.bits()) != 0 {
        flags = flags.with(WhvMapGpaRangeFlags::WRITE);
    }
    if (access.bits() & HvMemoryAccess::EXEC.bits()) != 0 {
        flags = flags.with(WhvMapGpaRangeFlags::EXECUTE);
    }
    flags
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn reg64_value(val: u64) -> WHV_REGISTER_VALUE {
    // A caller-supplied register ID can select a full-width register. Initialize
    // all 16 bytes of the SDK union even when writing a scalar.
    WHV_REGISTER_VALUE { Reg128: WHV_UINT128 { Low64: val, High64: 0 } }
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn read_reg64(val: WHV_REGISTER_VALUE) -> u64 {
    // SAFETY: Every `WHV_REGISTER_VALUE` populated by `WHvGetVirtualProcessorRegisters` for a
    // 64-bit ARM64 register writes its 64-bit value into `Reg64` (zero-initialized before call).
    unsafe { val.Reg64 }
}

// ---- Owned WHPX Partition & Scoped vCPU Wrappers ---------------------------------------------

/// Owned Windows Hypervisor Platform VM configured and ready for GPA mappings and vCPUs.
pub struct WhpxVm {
    partition: WhvPartition,
}

impl WhpxVm {
    /// Verifies WHPX is present, creates a partition with `processor_count` VPs, and calls `setup`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create(processor_count: u32) -> Result<WhpxVm, WhpxError> {
        let present = whpx::hypervisor_present().map_err(WhpxError::Whv)?;
        if !present {
            return Err(WhpxError::HypervisorUnavailable);
        }
        let partition = WhvPartition::create().map_err(WhpxError::Whv)?;
        partition.set_processor_count(processor_count).map_err(WhpxError::Whv)?;
        partition.setup().map_err(WhpxError::Whv)?;
        Ok(WhpxVm { partition })
    }

    /// Maps `[host_offset .. host_offset + size_in_bytes)` of an [`AnonymousPrivateGuestRam`]
    /// into guest physical address `guest_gpa` with stage-2 `access`.
    ///
    /// # Safety
    ///
    /// Caller must:
    /// 1. Keep the backing allocation live until successful unmap or partition deletion,
    ///    including when a partition handle is forgotten.
    /// 2. Exclude host slice borrows of the mapped bytes throughout guest execution
    ///    on every vCPU and through every mapping alias.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn map_gpa(
        &self,
        ram: &AnonymousPrivateGuestRam,
        host_offset: usize,
        guest_gpa: u64,
        size_in_bytes: u64,
        access: HvMemoryAccess,
    ) -> Result<(), WhpxError> {
        // SAFETY: forwards caller's identical lifetime and non-aliasing safety contract.
        unsafe {
            self.partition
                .map_gpa_range(ram, host_offset, guest_gpa, size_in_bytes, hv_access_to_whpx(access))
        }
        .map_err(WhpxError::Whv)
    }

    /// Unmaps `[guest_gpa .. guest_gpa + size_in_bytes)` from the partition's GPA space.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn unmap_gpa(&self, guest_gpa: u64, size_in_bytes: u64) -> Result<(), WhpxError> {
        self.partition.unmap_gpa_range(guest_gpa, size_in_bytes).map_err(WhpxError::Whv)
    }

    /// Creates virtual processor `vp_index` scoped to `&self`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_vcpu(&self, vp_index: u32) -> Result<WhpxVcpu<'_>, WhpxError> {
        let vp = self.partition.create_virtual_processor(vp_index).map_err(WhpxError::Whv)?;
        Ok(WhpxVcpu { vp })
    }
}

/// Safe bundle owning a [`WhpxVm`] together with its [`AnonymousPrivateGuestRam`].
///
/// Field declaration order guarantees `vm` (`WHvDeletePartition`) ALWAYS drops before `ram`
/// (`VirtualFree`), and `&mut self` on both host views prevents host RAM access
/// while any [`WhpxVcpu<'_>`] borrows `&self`.
pub struct WhpxGuestMemoryVm {
    vm: WhpxVm,
    ram: AnonymousPrivateGuestRam,
}

impl WhpxGuestMemoryVm {
    /// Allocates `ram_bytes` (4 KiB aligned) of anonymous private non-executable RAM and creates
    /// a WHPX VM configured with `processor_count` virtual processors.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create(ram_bytes: usize, processor_count: u32) -> Result<WhpxGuestMemoryVm, WhpxError> {
        let ram = AnonymousPrivateGuestRam::allocate(ram_bytes).map_err(WhpxError::Whv)?;
        let vm = WhpxVm::create(processor_count)?;
        Ok(WhpxGuestMemoryVm { vm, ram })
    }

    /// Maps `[host_offset .. host_offset + size_in_bytes)` of the owned guest RAM at `guest_gpa`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn map_guest_ram(
        &mut self,
        host_offset: usize,
        guest_gpa: u64,
        size_in_bytes: u64,
        access: HvMemoryAccess,
    ) -> Result<(), WhpxError> {
        // SAFETY: field drop order keeps the allocation live through partition deletion,
        // and both host views require an exclusive borrow that excludes every vCPU.
        unsafe { self.vm.map_gpa(&self.ram, host_offset, guest_gpa, size_in_bytes, access) }
    }

    /// Unmaps `[guest_gpa .. guest_gpa + size_in_bytes)` from the partition's GPA space.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn unmap_guest_ram(&mut self, guest_gpa: u64, size_in_bytes: u64) -> Result<(), WhpxError> {
        self.vm.unmap_gpa(guest_gpa, size_in_bytes)
    }

    /// Even a read-only host view must exclude vCPUs because the guest can write.
    ///
    /// ```compile_fail
    /// use blaze_sys::hv_windows_whpx::WhpxGuestMemoryVm;
    /// fn overlap(vm: &mut WhpxGuestMemoryVm) -> usize {
    ///     let bytes = vm.ram();
    ///     let _vp = vm.create_vcpu(0);
    ///     bytes.len()
    /// }
    /// ```
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn ram(&mut self) -> &[u8] {
        self.ram.as_slice()
    }

    /// Borrows the host view of guest RAM mutably (requires `&mut self`, proving no vCPU is active).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn ram_mut(&mut self) -> &mut [u8] {
        self.ram.as_mut_slice()
    }

    /// Creates one scoped virtual processor borrowing `&self`.
    /// Multiple vCPUs may coexist, excluding both host RAM views.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn create_vcpu(&self, vp_index: u32) -> Result<WhpxVcpu<'_>, WhpxError> {
        self.vm.create_vcpu(vp_index)
    }
}

#[cfg(test)]
#[test]
fn both_host_views_require_exclusive_vm_access() {
    let _: fn(&mut WhpxGuestMemoryVm) -> &[u8] = WhpxGuestMemoryVm::ram;
    let _: fn(&mut WhpxGuestMemoryVm) -> &mut [u8] = WhpxGuestMemoryVm::ram_mut;
}

/// Scoped Windows Hypervisor Platform virtual processor (`WHvDeleteVirtualProcessor` on Drop).
pub struct WhpxVcpu<'v> {
    vp: WhvVirtualProcessor<'v>,
}

impl WhpxVcpu<'_> {
    /// Runs the virtual processor until the next VM exit and returns the normalized [`HvExit`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn run(&mut self) -> Result<HvExit, WhpxError> {
        let mut ctx = WHV_RUN_VP_EXIT_CONTEXT::default();
        self.vp.run(&mut ctx).map_err(WhpxError::Whv)?;
        Ok(match ctx.ExitReason {
            #[cfg(target_arch = "x86_64")]
            whpx::WHvRunVpExitReasonException => self.exception_exit(0)?,
            whpx::WHvRunVpExitReasonHypercall => self.exception_exit(0)?,
            #[cfg(target_arch = "aarch64")]
            whpx::WHvRunVpExitReasonGpaIntercept | whpx::WHvRunVpExitReasonUnmappedGpa => {
                // Payload[0] is Reserved1. WHV_MEMORY_ACCESS_CONTEXT starts at
                // byte 16, with Gva, Gpa and Syndrome at offsets 40, 48 and 56.
                // ARM64 AccessInfo is byte 29 of the context (Payload[4], byte 5).
                // GvaValid is bit 0 of that byte in WinHvPlatformDefs.h.
                let [_, _, _, _, access, _, gva, gpa, syndrome, ..] = ctx.Payload;
                let gva_valid = access & (1_u64 << 40) != 0;
                HvExit::Exception {
                    syndrome,
                    virtual_address: if gva_valid { gva } else { 0 },
                    physical_address: gpa,
                }
            }
            // x64 has a 40-byte VP context and Gpa is 24 bytes into the union.
            #[cfg(target_arch = "x86_64")]
            whpx::WHvRunVpExitReasonMemoryAccess => {
                let [_, _, _, _, _, _, _, _, gpa, ..] = ctx.Payload;
                self.exception_exit(gpa)?
            }
            whpx::WHvRunVpExitReasonCanceled => HvExit::Interrupted,
            whpx::WHvRunVpExitReasonUnrecoverableException => HvExit::Shutdown,
            other => HvExit::Unknown { code: other },
        })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn exception_exit(&self, physical_address: u64) -> Result<HvExit, WhpxError> {
        let names = [WHV_ARM64_REG_ESR_EL1, WHV_ARM64_REG_FAR_EL1];
        let mut vals = [WHV_REGISTER_VALUE::default(); 2];
        self.vp.get_registers(&names, &mut vals).map_err(WhpxError::Whv)?;
        let [esr, far] = vals;
        Ok(HvExit::Exception {
            syndrome: read_reg64(esr),
            virtual_address: read_reg64(far),
            physical_address,
        })
    }

    /// Reads the complete EL0/EL1 register snapshot in one batched `WHvGetVirtualProcessorRegisters` call.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn read_regs(&self) -> Result<HvAarch64Regs, WhpxError> {
        let mut vals = [WHV_REGISTER_VALUE::default(); 39];
        self.vp.get_registers(&READ_REG_NAMES, &mut vals).map_err(WhpxError::Whv)?;
        let [x @ .., pc, pstate, sp_el0, tpidr_el0, elr_el1, spsr_el1, esr_el1, far_el1] =
            vals.map(read_reg64);
        Ok(HvAarch64Regs { x, pc, pstate, sp_el0, tpidr_el0, elr_el1, spsr_el1, esr_el1, far_el1 })
    }

    /// Writes updated mutable EL0/EL1 execution registers in one batched `WHvSetVirtualProcessorRegisters` call.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn write_regs(&mut self, regs: &HvAarch64Regs) -> Result<(), WhpxError> {
        let mut vals = [WHV_REGISTER_VALUE::default(); 37];
        let [x @ .., pc, pstate, sp, tpidr, elr, spsr] = &mut vals;
        *x = regs.x.map(reg64_value);
        *pc = reg64_value(regs.pc);
        *pstate = reg64_value(regs.pstate);
        *sp = reg64_value(regs.sp_el0);
        *tpidr = reg64_value(regs.tpidr_el0);
        *elr = reg64_value(regs.elr_el1);
        *spsr = reg64_value(regs.spsr_el1);
        self.vp.set_registers(&WRITE_REG_NAMES, &vals).map_err(WhpxError::Whv)
    }

    /// Writes a single 64-bit ARM64 register by `WHV_REGISTER_NAME` (e.g., `WHV_ARM64_REG_VBAR_EL1`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn set_reg(&mut self, name: WHV_REGISTER_NAME, value: u64) -> Result<(), WhpxError> {
        let names = [name];
        let vals = [reg64_value(value)];
        self.vp.set_registers(&names, &vals).map_err(WhpxError::Whv)
    }

    /// Bounded WHPX vCPU execution loop driving any sans-IO `LinuxSentry::step` callback.
    pub fn drive_loop<F>(&mut self, max_exits: u64, mut on_exit: F) -> Result<i32, WhpxError>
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
        Err(WhpxError::ExitLimitExceeded)
    }
}
