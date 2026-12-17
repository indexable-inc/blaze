//! Thin Windows Hypervisor Platform (`WHPX`) driver for [`crate::linux_sentry::LinuxSentry`]
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, `#[cfg(target_os = "windows")]`).
//!
//! Connects Blaze's existing [`blaze_sys::windows::whpx`] (`WhvPartition` +
//! `AnonymousPrivateGuestRam`) via [`blaze_sys::hv_windows_whpx::WhpxGuestMemoryVm`] directly to
//! the sans-IO [`LinuxSentry::step`] state machine. This driver supports one identity-mapped
//! AArch64 address space. It refuses entry points and stacks requiring stage-1 translation.
//! In particular, the Linux loader's [default high stack](crate::elf64::DEFAULT_USER_STACK_TOP)
//! lies outside the 8 GiB guest physical range of [`MACHINE_V1`], so that layout cannot boot here.
//!
//! Safety invariants enforced by construction:
//! - Zero `unsafe` code in this module (`#![forbid(unsafe_code)]`).
//! - Every guest RAM mapping is validated by the 4 KiB WHPX [`HypervisorMemoryPolicy`] and
//!   backed exclusively by `AnonymousPrivateGuestRam` (`VirtualAlloc(..., PAGE_READWRITE)`).
//! - [`WhpxGuestMemoryVm`] drops `WhvPartition` strictly before `VirtualFree`.

#![forbid(unsafe_code)]

use core::cell::Cell;

use blaze_sys::hv_pure::{
    HV_PAGE_SIZE_4K, HvAarch64Regs, HvExit, HvMemoryAccess, HvStepControl,
};
use blaze_sys::hv_windows_whpx::{WHV_ARM64_REG_VBAR_EL1, WhpxError, WhpxGuestMemoryVm};
use blaze_sys::windows::whpx::WhvError;

use crate::el1_stub::{
    EL1_STUB_GPA, EL1_STUB_PAGE_SIZE, VEC_EL0_64_SYNC, El1BootRegisters, build_el1_stub_page,
};
use crate::linux_sentry::{LinuxSentry, SentryEffect, TrapInput};
use crate::linux_vm::{Aarch64Regs, NetOp, NetReply};
use crate::request::{MACHINE_V1, Machine};
use crate::sentry::{
    GuestRegionRequest, GuestStage2Access, HostBackingSource, HostPageProt,
    HypervisorMemoryPolicy, MemoryPolicyError, VerifiedGuestMemoryRegion,
};

/// Initial ARMv8-A `PSTATE` for executing the EL1 boot trampoline: EL1h (`0b0101`) with DAIF masked.
pub const PSTATE_EL1H_MASKED: u64 = 0x3C5;
const EL1_VECTOR_STRIDE_U64: u64 = 128;
const EL1_VECTOR_TABLE_LEN_U64: u64 = 16 * EL1_VECTOR_STRIDE_U64;
const MAX_REGIONS: usize = 256;

/// Typed failure returned by [`WhpxLinuxDriver`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhpxDriverError {
    /// Invalid RAM extent, mapping range, or reserved EL1 page.
    InvalidRamSize,
    /// [`HypervisorMemoryPolicy`] refused the requested GPA mapping.
    Policy(MemoryPolicyError),
    /// Windows Hypervisor Platform (`WHPX`) is unavailable on this host.
    HypervisorUnavailable,
    /// Platform failure or unsupported virtual processor exit.
    WhpxFailed,
    /// Run loop exhausted `max_exits` without guest exit or fault.
    ExitLimitExceeded,
    /// [`LinuxSentry`] has no active runnable thread to launch.
    NoActiveThread,
}

impl From<WhpxError> for WhpxDriverError {
    fn from(err: WhpxError) -> WhpxDriverError {
        match err {
            WhpxError::HypervisorUnavailable => WhpxDriverError::HypervisorUnavailable,
            WhpxError::Whv(WhvError::Range(_)) => WhpxDriverError::InvalidRamSize,
            WhpxError::Whv(WhvError::HResult(_) | WhvError::InvalidArgs | WhvError::Os(_)) => {
                WhpxDriverError::WhpxFailed
            }
            WhpxError::ExitLimitExceeded => WhpxDriverError::ExitLimitExceeded,
        }
    }
}

/// Terminal outcome of driving [`LinuxSentry`] on a Windows WHPX virtual processor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhpxRunOutcome {
    /// Root guest process exited cleanly (or via fatal signal).
    Exited { pid: u32, exit_code: i32, signal: Option<u32> },
    /// Unrecoverable guest fault (`SIGSEGV`, `SIGILL`, OOM, etc.).
    Fault { tid: u32, signal: u32, addr: u64, reason: &'static str },
    /// Hypervisor reported unrecoverable VM shutdown.
    Shutdown,
    /// Hypervisor reported an unhandled WHPX exit code.
    UnknownExit { code: u32 },
}

/// Thin Windows WHPX driver owning an `AnonymousPrivateGuestRam`-backed WHPX VM and EL1 stub.
pub struct WhpxLinuxDriver {
    vm: WhpxGuestMemoryVm,
    policy: HypervisorMemoryPolicy,
    // The driver has no allocator. Retain proofs for every live mapping, including slot zero.
    regions: [Option<VerifiedGuestMemoryRegion>; MAX_REGIONS],
    host_view: Cell<bool>,
}

impl WhpxLinuxDriver {
    /// Allocates `ram_bytes` (4 KiB aligned, from 4 KiB to the machine memory limit) of private anonymous
    /// non-executable host RAM, creates a WHPX partition, installs the 4 KiB kernel-less EL1
    /// vector + boot trampoline page at [`EL1_STUB_GPA`], and maps it `R+X` in guest GPA space.
    pub fn new(ram_bytes: usize) -> Result<WhpxLinuxDriver, WhpxDriverError> {
        if !cfg!(target_arch = "aarch64") {
            return Err(WhpxDriverError::HypervisorUnavailable);
        }
        let mask = usize::try_from(HV_PAGE_SIZE_4K - 1).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        // Stage-2 mappings use WHPX's 4 KiB granule, including the single-page
        // EL1 stub. The guest-visible machine still advertises its own page size.
        let page = u32::try_from(HV_PAGE_SIZE_4K).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let policy = HypervisorMemoryPolicy::new(
            HypervisorMemoryPolicy::windows_whpx_v1().backend(),
            Machine { page, ..MACHINE_V1 },
        );
        let ram_len = u64::try_from(ram_bytes).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        if ram_bytes < EL1_STUB_PAGE_SIZE
            || (ram_bytes & mask) != 0
            || isize::try_from(ram_bytes).is_err()
            || ram_len > policy.machine().memory
        {
            return Err(WhpxDriverError::InvalidRamSize);
        }
        let stub_len = u64::try_from(EL1_STUB_PAGE_SIZE).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let mut vm = WhpxGuestMemoryVm::create(ram_bytes, 1)?;
        let stub_page = build_el1_stub_page();
        let Some(dst) = vm.ram_mut().get_mut(..EL1_STUB_PAGE_SIZE) else {
            return Err(WhpxDriverError::InvalidRamSize);
        };
        dst.copy_from_slice(&stub_page);
        let mut driver = WhpxLinuxDriver {
            vm,
            policy,
            regions: [None; MAX_REGIONS],
            host_view: Cell::new(false),
        };
        driver.map_guest_region(0, 0, EL1_STUB_GPA, stub_len, GuestStage2Access::ReadExec)?;
        Ok(driver)
    }

    /// Maps up to 255 additional disjoint anonymous-private RAM slices, each with a unique slot.
    pub fn map_guest_region(
        &mut self,
        slot_id: u32,
        host_offset: usize,
        guest_gpa: u64,
        size_bytes: u64,
        stage2_access: GuestStage2Access,
    ) -> Result<(), WhpxDriverError> {
        let backing_offset = u64::try_from(host_offset).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let proof = self
            .policy
            .verify_region(GuestRegionRequest {
                slot_id,
                guest_phys_addr: guest_gpa,
                size_bytes,
                backing_offset,
                source: HostBackingSource::AnonymousPrivate,
                host_prot: HostPageProt::ReadWrite,
                stage2_access,
            })
            .map_err(WhpxDriverError::Policy)?;

        // The allocation may be smaller than the policy's memory limit.
        let ram_len = u64::try_from(self.vm.ram().len()).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let host_end = backing_offset.checked_add(size_bytes).ok_or(WhpxDriverError::InvalidRamSize)?;
        let end = guest_gpa.checked_add(size_bytes).ok_or(WhpxDriverError::InvalidRamSize)?;
        if host_end > ram_len {
            return Err(WhpxDriverError::InvalidRamSize);
        }
        for region in self.regions.iter().flatten() {
            let prev = region.kvm_region();
            let prev_end = prev.guest_phys_addr.checked_add(prev.memory_size)
                .ok_or(WhpxDriverError::InvalidRamSize)?;
            let prev_host_end = prev.backing_offset.checked_add(prev.memory_size)
                .ok_or(WhpxDriverError::InvalidRamSize)?;
            if slot_id == prev.slot
                || (guest_gpa < prev_end && prev.guest_phys_addr < end)
                || (backing_offset < prev_host_end && prev.backing_offset < host_end)
            {
                return Err(WhpxDriverError::InvalidRamSize);
            }
        }
        let slot = self.regions.iter_mut().find(|entry| entry.is_none())
            .ok_or(WhpxDriverError::InvalidRamSize)?;

        let access = match stage2_access {
            GuestStage2Access::ReadOnly => HvMemoryAccess::READ,
            GuestStage2Access::ReadWrite => HvMemoryAccess::READ.with(HvMemoryAccess::WRITE),
            GuestStage2Access::ReadExec => HvMemoryAccess::READ.with(HvMemoryAccess::EXEC),
            GuestStage2Access::ReadWriteExec => {
                HvMemoryAccess::READ.with(HvMemoryAccess::WRITE).with(HvMemoryAccess::EXEC)
            }
        };
        self.vm.map_guest_ram(host_offset, guest_gpa, size_bytes, access)?;
        *slot = Some(proof);
        self.host_view.set(false);
        Ok(())
    }

    /// Borrows the host view of guest RAM mutably for populating ELF segments / initial stack
    /// before calling [`Self::run`]. The first page is reserved for the EL1 stub.
    pub fn ram_mut(&mut self) -> &mut [u8] {
        self.host_view.set(false);
        self.vm.ram_mut()
    }

    /// Borrows the host view of guest RAM read-only. Before running again, call
    /// `ram_mut()` to prove that every shared view has expired.
    pub fn ram(&self) -> &[u8] {
        self.host_view.set(true);
        self.vm.ram()
    }

    // The trampoline uses identity translation. Both entry addresses need actual
    // stage-2 mappings, not just pages in the sentry's software address space.
    fn mapped_entry(&self, regs: &Aarch64Regs) -> bool {
        let Some(stack_byte) = regs.sp.checked_sub(1) else {
            return false;
        };
        let Some(argc_end) = regs.sp.checked_add(8) else {
            return false;
        };
        let mut executable = false;
        let mut writable = false;
        let mut stack_data = false;
        for region in self.regions.iter().flatten().filter(|region| region.slot_id() != 0) {
            let start = region.guest_phys_addr();
            let Some(end) = start.checked_add(region.size_bytes()) else {
                return false;
            };
            let range = start..end;
            if range.contains(&regs.pc) {
                executable = matches!(region.stage2_access(),
                    GuestStage2Access::ReadExec | GuestStage2Access::ReadWriteExec);
            }
            if matches!(region.stage2_access(),
                GuestStage2Access::ReadWrite | GuestStage2Access::ReadWriteExec)
            {
                writable |= range.contains(&stack_byte);
                // Linux stores argc at SP, above the first downward-growing stack byte.
                stack_data |= range.contains(&regs.sp) && argc_end <= end;
            }
        }
        executable && writable && stack_data
    }

    /// Boots the EL1 trampoline into EL0 and drives [`LinuxSentry::step`] until guest exit,
    /// fault, shutdown, or `max_exits`.
    pub fn run<'a, N>(
        &self,
        sentry: &mut LinuxSentry<'a>,
        max_exits: u64,
        mut on_net: N,
    ) -> Result<WhpxRunOutcome, WhpxDriverError>
    where
        N: FnMut(u32, NetOp<'a>) -> NetReply<'a>,
    {
        let initial_el0 = sentry.active_regs().ok_or(WhpxDriverError::NoActiveThread)?;
        if max_exits == 0 {
            return Err(WhpxDriverError::ExitLimitExceeded);
        }
        // ram_mut exposes the full backing, including the boot instructions.
        if self.host_view.get() {
            return Err(WhpxDriverError::WhpxFailed);
        }
        if !self.mapped_entry(&initial_el0)
            || self.vm.ram().get(..EL1_STUB_PAGE_SIZE) != Some(build_el1_stub_page().as_slice())
        {
            return Err(WhpxDriverError::InvalidRamSize);
        }
        let boot = El1BootRegisters::try_for_el0_entry(EL1_STUB_GPA, 0, initial_el0.pc, initial_el0.sp)
            .map_err(|_| WhpxDriverError::InvalidRamSize)?;

        let mut vcpu = self.vm.create_vcpu(0)?;
        vcpu.set_reg(WHV_ARM64_REG_VBAR_EL1, boot.vbar_el1)?;

        // Seed EL1 boot trampoline handoff registers (`x0..x9`) per `EL1_BOOT_TRAMPOLINE_WORDS`.
        let mut boot_regs = HvAarch64Regs::default();
        let handoff = [
            boot.vbar_el1, boot.mair_el1, boot.tcr_el1, boot.ttbr0_el1, boot.cpacr_el1,
            boot.cntkctl_el1, boot.sctlr_el1, boot.sp_el0, boot.elr_el1, boot.spsr_el1,
        ];
        boot_regs.x.get_mut(..handoff.len()).ok_or(WhpxDriverError::WhpxFailed)?
            .copy_from_slice(&handoff);
        boot_regs.pc = boot.pc;
        boot_regs.pstate = PSTATE_EL1H_MASKED;
        boot_regs.sp_el0 = boot.sp_el0;
        boot_regs.elr_el1 = boot.elr_el1;
        boot_regs.spsr_el1 = boot.spsr_el1;
        boot_regs.tpidr_el0 = initial_el0.tpidr_el0;
        vcpu.write_regs(&boot_regs)?;

        let sync_vector = u64::from(VEC_EL0_64_SYNC).checked_mul(EL1_VECTOR_STRIDE_U64)
            .and_then(|offset| EL1_STUB_GPA.checked_add(offset))
            .ok_or(WhpxDriverError::InvalidRamSize)?;
        let mut outcome: Option<WhpxRunOutcome> = None;

        let _status = vcpu.drive_loop(max_exits, |exit, hv_regs| match exit {
            HvExit::Exception { syndrome, virtual_address, physical_address } => {
                // A direct stage-2 fault has no EL0 register handoff. Never dispatch
                // stale ESR/FAR values as a second syscall or resume the wrong EL.
                if physical_address != 0 || hv_regs.pc != sync_vector
                    || hv_regs.pstate & 0x1f != PSTATE_EL1H_MASKED & 0x1f
                    || hv_regs.spsr_el1 & 0x1f != 0
                    || syndrome != hv_regs.esr_el1 || virtual_address != hv_regs.far_el1
                {
                    return HvStepControl::Stop(-1);
                }
                let trap = TrapInput::El1Exception {
                    regs: hv_to_el0_regs(hv_regs),
                    esr_el1: syndrome,
                    far_el1: virtual_address,
                };
                let mut effect = sentry.step(&trap);
                loop {
                    match effect {
                        SentryEffect::Resume { regs, .. } => {
                            if regs.pstate & 0x1f != 0 {
                                return HvStepControl::Stop(-1);
                            }
                            apply_el0_to_hv_regs(regs.as_ref(), hv_regs, EL1_STUB_GPA);
                            return HvStepControl::Continue;
                        }
                        // No live GPA remapping or address-space switch is installed.
                        SentryEffect::PageFaultResolved { .. } | SentryEffect::SwitchThread { .. } => {
                            return HvStepControl::Stop(-1);
                        }
                        SentryEffect::Net { tid, op } => {
                            let reply = on_net(tid, op);
                            // The callback can borrow ram() via another shared driver reference.
                            if self.host_view.get() {
                                return HvStepControl::Stop(-1);
                            }
                            effect = sentry.complete_net_op(tid, reply);
                        }
                        SentryEffect::Exited { pid, exit_code, signal } => {
                            outcome = Some(WhpxRunOutcome::Exited { pid, exit_code, signal });
                            return HvStepControl::Stop(exit_code);
                        }
                        SentryEffect::Fault { tid, signal, addr, reason } => {
                            outcome = Some(WhpxRunOutcome::Fault { tid, signal, addr, reason });
                            return HvStepControl::Stop(-1);
                        }
                    }
                }
            }
            HvExit::Interrupted => HvStepControl::Continue,
            // No device emulation or timer acknowledgement is installed. Retrying
            // unchanged registers would consume the exit budget without progress.
            HvExit::VTimer | HvExit::Mmio { .. } => HvStepControl::Stop(-1),
            HvExit::Shutdown => {
                outcome = Some(WhpxRunOutcome::Shutdown);
                HvStepControl::Stop(0)
            }
            HvExit::Unknown { code } => {
                outcome = Some(WhpxRunOutcome::UnknownExit { code });
                HvStepControl::Stop(-1)
            }
        })?;

        outcome.ok_or(WhpxDriverError::WhpxFailed)
    }
}

/// Converts a hypervisor register snapshot (captured at EL1 stub `HVC #slot`) into the EL0
/// [`Aarch64Regs`] view consumed by [`LinuxSentry::step`].
pub const fn hv_to_el0_regs(hv: &HvAarch64Regs) -> Aarch64Regs {
    Aarch64Regs {
        x: hv.x,
        sp: hv.sp_el0,
        pc: hv.elr_el1,
        pstate: hv.spsr_el1,
        tpidr_el0: hv.tpidr_el0,
    }
}

/// Writes updated EL0 registers back into `hv` and advances `hv.pc` from the EL1 stub's
/// `HVC #slot` instruction (`stub_gpa + slot * 128`) onto the following `ERET` (`+ 4`).
pub const fn apply_el0_to_hv_regs(el0: &Aarch64Regs, hv: &mut HvAarch64Regs, stub_gpa: u64) {
    hv.x = el0.x;
    hv.sp_el0 = el0.sp;
    hv.elr_el1 = el0.pc;
    hv.spsr_el1 = el0.pstate;
    hv.tpidr_el0 = el0.tpidr_el0;

    if let Some(rel) = hv.pc.checked_sub(stub_gpa) {
        if rel < EL1_VECTOR_TABLE_LEN_U64 && (rel & (EL1_VECTOR_STRIDE_U64 - 1)) == 0 {
            if let Some(eret) = hv.pc.checked_add(4) {
                hv.pc = eret;
            }
        }
    }
}
