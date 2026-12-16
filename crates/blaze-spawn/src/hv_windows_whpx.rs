//! Thin Windows Hypervisor Platform (`WHPX`) driver for [`crate::linux_sentry::LinuxSentry`]
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, `#[cfg(target_os = "windows")]`).
//!
//! Connects Blaze's existing [`blaze_sys::windows::whpx`] (`WhvPartition` +
//! `AnonymousPrivateGuestRam`) via [`blaze_sys::hv_windows_whpx::WhpxGuestMemoryVm`] directly to
//! the sans-IO [`LinuxSentry::step`] state machine so kernel-less EL0 Linux AArch64 execution
//! runs identically across macOS (`HVF`), Linux (`KVM`), and Windows (`WHPX`).
//!
//! Safety invariants enforced by construction:
//! - Zero `unsafe` code in this module (`#![forbid(unsafe_code)]`).
//! - Every guest RAM mapping is validated by the 4 KiB WHPX [`HypervisorMemoryPolicy`] and
//!   backed exclusively by `AnonymousPrivateGuestRam` (`VirtualAlloc(..., PAGE_READWRITE)`).
//! - [`WhpxGuestMemoryVm`] drops `WhvPartition` strictly before `VirtualFree`.

#![forbid(unsafe_code)]

use blaze_sys::hv_pure::{
    HV_PAGE_SIZE_4K, HvAarch64Regs, HvExit, HvMemoryAccess, HvStepControl,
};
use blaze_sys::hv_windows_whpx::{WHV_ARM64_REG_VBAR_EL1, WhpxError, WhpxGuestMemoryVm};
use blaze_sys::windows::whpx::WhvError;

use crate::el1_stub::{
    EL1_STUB_GPA, EL1_STUB_PAGE_SIZE, El1BootRegisters, build_el1_stub_page,
};

/// Initial ARMv8-A `PSTATE` for executing the EL1 boot trampoline: EL1h (`0b0101`) with DAIF masked.
pub const PSTATE_EL1H_MASKED: u64 = 0x3C5;
const EL1_VECTOR_STRIDE_U64: u64 = 128;
const EL1_VECTOR_TABLE_LEN_U64: u64 = 16 * EL1_VECTOR_STRIDE_U64;
use crate::linux_sentry::{LinuxSentry, SentryEffect, TrapInput};
use crate::linux_vm::{Aarch64Regs, NetOp, NetReply};
use crate::request::{MACHINE_V1, Machine};
use crate::sentry::{
    GuestRegionRequest, GuestStage2Access, HostBackingSource, HostPageProt,
    HypervisorMemoryPolicy, MemoryPolicyError,
};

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
    stub_gpa: u64,
}

impl WhpxLinuxDriver {
    /// Allocates `ram_bytes` (4 KiB aligned, from 4 KiB to the machine memory limit) of private anonymous
    /// non-executable host RAM, creates a WHPX partition, installs the 4 KiB kernel-less EL1
    /// vector + boot trampoline page at [`EL1_STUB_GPA`], and maps it `R+X` in guest GPA space.
    pub fn new(ram_bytes: usize) -> Result<WhpxLinuxDriver, WhpxDriverError> {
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
        let _proof = policy
            .verify_region(GuestRegionRequest {
                slot_id: 0,
                guest_phys_addr: EL1_STUB_GPA,
                size_bytes: stub_len,
                backing_offset: 0,
                source: HostBackingSource::AnonymousPrivate,
                host_prot: HostPageProt::ReadWrite,
                stage2_access: GuestStage2Access::ReadExec,
            })
            .map_err(WhpxDriverError::Policy)?;

        let mut vm = WhpxGuestMemoryVm::create(ram_bytes, 1)?;
        let stub_page = build_el1_stub_page();
        let Some(dst) = vm.ram_mut().get_mut(..EL1_STUB_PAGE_SIZE) else {
            return Err(WhpxDriverError::InvalidRamSize);
        };
        dst.copy_from_slice(&stub_page);
        vm.map_guest_ram(0, EL1_STUB_GPA, stub_len, HvMemoryAccess::READ.with(HvMemoryAccess::EXEC))?;

        Ok(WhpxLinuxDriver { vm, policy, stub_gpa: EL1_STUB_GPA })
    }

    /// Maps an additional validated anonymous-private RAM slice into guest GPA space.
    pub fn map_guest_region(
        &mut self,
        slot_id: u32,
        host_offset: usize,
        guest_gpa: u64,
        size_bytes: u64,
        stage2_access: GuestStage2Access,
    ) -> Result<(), WhpxDriverError> {
        let backing_offset = u64::try_from(host_offset).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let _proof = self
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

        // The allocation may be smaller than the policy's memory limit. Reserve
        // both sides of the stub mapping so a second GPA cannot alias it.
        let len = usize::try_from(size_bytes).map_err(|_| WhpxDriverError::InvalidRamSize)?;
        let host_end = host_offset.checked_add(len).ok_or(WhpxDriverError::InvalidRamSize)?;
        let end = guest_gpa.checked_add(size_bytes).ok_or(WhpxDriverError::InvalidRamSize)?;
        if host_offset < EL1_STUB_PAGE_SIZE
            || host_end > self.vm.ram().len()
            || (guest_gpa < EL1_STUB_GPA + HV_PAGE_SIZE_4K && end > EL1_STUB_GPA)
        {
            return Err(WhpxDriverError::InvalidRamSize);
        }

        let access = match stage2_access {
            GuestStage2Access::ReadOnly => HvMemoryAccess::READ,
            GuestStage2Access::ReadWrite => HvMemoryAccess::READ.with(HvMemoryAccess::WRITE),
            GuestStage2Access::ReadExec => HvMemoryAccess::READ.with(HvMemoryAccess::EXEC),
            GuestStage2Access::ReadWriteExec => {
                HvMemoryAccess::READ.with(HvMemoryAccess::WRITE).with(HvMemoryAccess::EXEC)
            }
        };
        self.vm.map_guest_ram(host_offset, guest_gpa, size_bytes, access)?;
        Ok(())
    }

    /// Borrows the host view of guest RAM mutably for populating ELF segments / initial stack
    /// before calling [`Self::run`]. The first page is reserved for the EL1 stub.
    pub fn ram_mut(&mut self) -> &mut [u8] {
        self.vm.ram_mut()
    }

    /// Borrows the host view of guest RAM read-only.
    pub fn ram(&self) -> &[u8] {
        self.vm.ram()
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
        if self.vm.ram().get(..EL1_STUB_PAGE_SIZE) != Some(&build_el1_stub_page()[..]) {
            return Err(WhpxDriverError::InvalidRamSize);
        }
        let boot = El1BootRegisters::for_el0_entry(self.stub_gpa, 0, initial_el0.pc, initial_el0.sp);

        let mut vcpu = self.vm.create_vcpu(0)?;
        vcpu.set_reg(WHV_ARM64_REG_VBAR_EL1, boot.vbar_el1)?;

        // Seed EL1 boot trampoline handoff registers (`x0..x9`) per `EL1_BOOT_TRAMPOLINE_WORDS`.
        let mut boot_regs = HvAarch64Regs::default();
        boot_regs.x[0] = boot.vbar_el1;
        boot_regs.x[1] = boot.mair_el1;
        boot_regs.x[2] = boot.tcr_el1;
        boot_regs.x[3] = boot.ttbr0_el1;
        boot_regs.x[4] = boot.cpacr_el1;
        boot_regs.x[5] = boot.cntkctl_el1;
        boot_regs.x[6] = boot.sctlr_el1;
        boot_regs.x[7] = boot.sp_el0;
        boot_regs.x[8] = boot.elr_el1;
        boot_regs.x[9] = boot.spsr_el1;
        boot_regs.pc = boot.pc;
        boot_regs.pstate = PSTATE_EL1H_MASKED;
        boot_regs.sp_el0 = boot.sp_el0;
        boot_regs.elr_el1 = boot.elr_el1;
        boot_regs.spsr_el1 = boot.spsr_el1;
        boot_regs.tpidr_el0 = initial_el0.tpidr_el0;
        vcpu.write_regs(&boot_regs)?;

        let stub_gpa = self.stub_gpa;
        let mut outcome: Option<WhpxRunOutcome> = None;

        let _status = vcpu.drive_loop(max_exits, |exit, hv_regs| match exit {
            HvExit::Exception { syndrome, virtual_address, .. } => {
                let esr_el1 = if hv_regs.esr_el1 != 0 { hv_regs.esr_el1 } else { syndrome };
                let far_el1 = if hv_regs.far_el1 != 0 { hv_regs.far_el1 } else { virtual_address };
                let trap = TrapInput::El1Exception {
                    regs: hv_to_el0_regs(hv_regs),
                    esr_el1,
                    far_el1,
                };
                let mut effect = sentry.step(&trap);
                loop {
                    match effect {
                        SentryEffect::Resume { regs, .. }
                        | SentryEffect::PageFaultResolved { regs, .. }
                        | SentryEffect::SwitchThread { regs, .. } => {
                            apply_el0_to_hv_regs(regs.as_ref(), hv_regs, stub_gpa);
                            return HvStepControl::Continue;
                        }
                        SentryEffect::Net { tid, op } => {
                            let reply = on_net(tid, op);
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
