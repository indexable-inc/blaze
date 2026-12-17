//! Compact kernel-less AArch64 EL1 boot trampoline and exception vector table
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`).
//!
//! Zero guest Linux kernel! The hypervisor maps one 4 KiB read-exec page containing:
//! - **EL1 Exception Vector Table** at offset `0x000` (2 KiB aligned, 16 vectors x 128 bytes):
//!   every EL0 synchronous/IRQ/FIQ/SError entry executes `HVC #vector_slot; ERET`, routing
//!   EL0 `SVC #0` (`ESR_EL1.EC == 0x15`), Data/Instruction Aborts (`EC == 0x24`/`0x20`), and
//!   trapped counter reads straight to the host `LinuxSentry` without corrupting any EL0 GPR!
//! - **Compact EL1 Boot Trampoline** at offset `0x800` (96 bytes / 24 AArch64 instructions):
//!   sets `VBAR_EL1`, `MAIR_EL1`, `TCR_EL1`, `TTBR0_EL1`, `CPACR_EL1` (enabling FP/SIMD/NEON for
//!   V8!), `CNTKCTL_EL1` (denying ambient EL0 `CNTVCT_EL0`/`CNTFRQ_EL0` reads for determinism),
//!   `SCTLR_EL1`, `SP_EL0`, `ELR_EL1`, `SPSR_EL1` (EL0t), clears `x0..x9` so no boot state leaks,
//!   and executes `ERET` straight into EL0 `_start`.
//!
//! Also provides pure AArch64 `ESR_EL1` syndrome decoding and Stage-1 4 KiB page-table descriptor
//! builders shared by the macOS `Hypervisor.framework` and Linux `KVM` drivers.

#![forbid(unsafe_code)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

// ---------------------------------------------------------------------------
// Guest Physical Layout of the Kernel-less EL1 Stub Page
// ---------------------------------------------------------------------------

/// Default guest physical address where the single 4 KiB EL1 stub page is mapped.
pub const EL1_STUB_GPA: u64 = 0x0000_0000_0010_0000;
/// Size of the EL1 stub page in bytes (4 KiB).
pub const EL1_STUB_PAGE_SIZE: usize = 4096;
/// Address bits of a 4 KiB page base with the stub's 48-bit IPA configuration.
const PAGE_GPA_MASK: u64 = 0x0000_FFFF_FFFF_F000;
/// Byte offset of the 2 KiB-aligned EL1 vector table (`VBAR_EL1 = EL1_STUB_GPA + 0x000`).
pub const EL1_VECTOR_TABLE_OFFSET: usize = 0x000;
/// Byte offset of the compact EL1 boot trampoline (`PC_init = EL1_STUB_GPA + 0x800`).
pub const EL1_BOOT_TRAMPOLINE_OFFSET: usize = 0x800;
/// 64-bit guest offset of the compact EL1 boot trampoline.
pub const EL1_BOOT_TRAMPOLINE_OFFSET_U64: u64 = 0x800;

/// Each AArch64 EL1 exception vector slot is 128 bytes (32 instructions).
pub const EL1_VECTOR_STRIDE: usize = 128;
/// Total AArch64 EL1 vector slots (4 exception types x 4 origin levels).
pub const EL1_VECTOR_COUNT: usize = 16;

/// Vector slot indices matching the ARMv8-A Architecture Reference Manual (Table D1-7).
pub const VEC_EL1T_SYNC: u16 = 0;
pub const VEC_EL1T_IRQ: u16 = 1;
pub const VEC_EL1T_FIQ: u16 = 2;
pub const VEC_EL1T_SERROR: u16 = 3;
pub const VEC_EL1H_SYNC: u16 = 4;
pub const VEC_EL1H_IRQ: u16 = 5;
pub const VEC_EL1H_FIQ: u16 = 6;
pub const VEC_EL1H_SERROR: u16 = 7;
pub const VEC_EL0_64_SYNC: u16 = 8;
pub const VEC_EL0_64_IRQ: u16 = 9;
pub const VEC_EL0_64_FIQ: u16 = 10;
pub const VEC_EL0_64_SERROR: u16 = 11;
pub const VEC_EL0_32_SYNC: u16 = 12;
pub const VEC_EL0_32_IRQ: u16 = 13;
pub const VEC_EL0_32_FIQ: u16 = 14;
pub const VEC_EL0_32_SERROR: u16 = 15;

// ---------------------------------------------------------------------------
// AArch64 Instruction Encodings (verified against ARMv8-A A64 ISA)
// ---------------------------------------------------------------------------

/// `HVC #imm16` (`1101_0100_000_imm16_00010`): hypervisor call trapping cleanly to EL2/host.
pub const fn insn_hvc(imm16: u16) -> u32 {
    let [lo, hi] = imm16.to_le_bytes();
    let imm = u32::from_le_bytes([lo, hi, 0, 0]);
    0xD400_0002 | (imm << 5)
}

/// `ERET` (`1101_0110_1001_1111_0000_0011_1110_0000`): exception return to EL0 (`ELR_EL1`/`SPSR_EL1`).
pub const INSN_ERET: u32 = 0xD69F_03E0;
/// `ISB SY` (`1101_0101_0000_0011_0011_1111_1101_1111`): instruction synchronization barrier.
pub const INSN_ISB: u32 = 0xD503_3FDF;
/// `DSB SY` (`1101_0101_0000_0011_0011_1111_1001_1111`): data synchronization barrier.
pub const INSN_DSB_SY: u32 = 0xD503_3F9F;
/// `NOP` (`1101_0101_0000_0011_0010_0000_0001_1111`).
pub const INSN_NOP: u32 = 0xD503_201F;
/// `SVC #0` (`1101_0100_0000_0000_0000_0000_0000_0001`): EL0 Linux syscall instruction.
pub const INSN_SVC_0: u32 = 0xD400_0001;

/// `MSR <sysreg>, X<rt>`: `0xD510_0000 | (op0_low << 19) | (op1 << 16) | (crn << 12) | (crm << 8) | (op2 << 5) | rt`.
///
/// Encoding note: for system registers with `op0 = 3` (all EL1 architectural control regs),
/// bit 19 (`o0`) is `1`, so base opcode is `0xD518_0000`.
pub const fn insn_msr_el1(op1: u32, crn: u32, crm: u32, op2: u32, rt: u32) -> u32 {
    0xD518_0000
        | ((op1 & 0x7) << 16)
        | ((crn & 0xF) << 12)
        | ((crm & 0xF) << 8)
        | ((op2 & 0x7) << 5)
        | (rt & 0x1F)
}

/// `MOVZ X<rd>, #0` (`0xD280_0000 | rd`): zeroes register `X<rd>`.
pub const fn insn_movz_zero(rd: u32) -> u32 {
    0xD280_0000 | (rd & 0x1F)
}

/// Pre-assembled compact EL1 boot trampoline (24 instructions = 96 bytes).
///
/// Register handoff contract set by the hypervisor driver before `vcpu_run`:
/// - `x0` = `VBAR_EL1` (`EL1_STUB_GPA`)
/// - `x1` = `MAIR_EL1` (Normal WB-WA + Device-nGnRnE)
/// - `x2` = `TCR_EL1` (48-bit VA, 4 KiB granule, TTBR0 enabled, TTBR1 disabled)
/// - `x3` = `TTBR0_EL1` (Stage-1 page table root GPA, or 0 if MMU stays off / Stage-2 only)
/// - `x4` = `CPACR_EL1` (`0x0030_0000`: FPEN = 0b11 so EL0 FP/SIMD/NEON works for V8)
/// - `x5` = `CNTKCTL_EL1` (`0`: trap EL0 `CNTVCT_EL0`/`CNTFRQ_EL0` reads for determinism)
/// - `x6` = `SCTLR_EL1` (MMU bit M=1 when TTBR0 is installed, else M=0, C=1, I=1)
/// - `x7` = `SP_EL0` (initial 16-byte aligned user stack pointer)
/// - `x8` = `ELR_EL1` (initial EL0 `_start` PC)
/// - `x9` = `SPSR_EL1` (`0x0`: EL0t, DAIF unmasked)
pub const EL1_BOOT_TRAMPOLINE_WORDS: [u32; 24] = [
    insn_msr_el1(0, 12, 0, 0, 0), // msr vbar_el1, x0
    insn_msr_el1(0, 10, 2, 0, 1), // msr mair_el1, x1
    insn_msr_el1(0, 2, 0, 2, 2),  // msr tcr_el1, x2
    insn_msr_el1(0, 2, 0, 0, 3),  // msr ttbr0_el1, x3
    insn_msr_el1(0, 1, 0, 2, 4),  // msr cpacr_el1, x4
    insn_msr_el1(0, 14, 1, 0, 5), // msr cntkctl_el1, x5
    INSN_DSB_SY,                  // dsb sy
    INSN_ISB,                     // isb
    insn_msr_el1(0, 1, 0, 0, 6),  // msr sctlr_el1, x6
    INSN_ISB,                     // isb
    insn_msr_el1(0, 4, 1, 0, 7),  // msr sp_el0, x7
    insn_msr_el1(0, 4, 0, 1, 8),  // msr elr_el1, x8
    insn_msr_el1(0, 4, 0, 0, 9),  // msr spsr_el1, x9
    // Scrub boot handoff registers x0..x9 before entering EL0 so no kernel/GPA state leaks.
    insn_movz_zero(0),
    insn_movz_zero(1),
    insn_movz_zero(2),
    insn_movz_zero(3),
    insn_movz_zero(4),
    insn_movz_zero(5),
    insn_movz_zero(6),
    insn_movz_zero(7),
    insn_movz_zero(8),
    insn_movz_zero(9),
    INSN_ERET, // eret -> EL0 _start!
];

/// Exact byte length of the compact EL1 boot trampoline (96 bytes).
pub const EL1_BOOT_TRAMPOLINE_BYTES: usize = EL1_BOOT_TRAMPOLINE_WORDS.len() * 4;

// ---------------------------------------------------------------------------
// Standard EL1 Boot Control Register Values
// ---------------------------------------------------------------------------

/// `CPACR_EL1`: `FPEN = 0b11` (bits 21:20) enabling EL0/EL1 FP and Advanced SIMD (NEON).
pub const CPACR_EL1_FP_SIMD_ENABLE: u64 = 0x3 << 20;
/// `CNTKCTL_EL1`: `0` denies EL0 `CNTVCT_EL0`/`CNTFRQ_EL0` reads so every counter read traps.
pub const CNTKCTL_EL1_TRAP_EL0_COUNTERS: u64 = 0;
/// `SPSR_EL1`: `0` selects EL0t (AArch64 user mode, `SP_EL0`, interrupts unmasked).
pub const SPSR_EL1_EL0T: u64 = 0;
/// `MAIR_EL1`: Attr0 = Normal Inner/Outer WB-WA (`0xFF`), Attr1 = Device-nGnRnE (`0x00`).
pub const MAIR_EL1_DEFAULT: u64 = 0x0000_0000_0000_00FF;
/// `TCR_EL1`: 48-bit TTBR0 VA (`T0SZ = 16`), 4 KiB granule (`TG0 = 0`), Inner Shareable WB-WA,
/// TTBR1 walks disabled (`EPD1 = 1`), 48-bit IPA (`IPS = 5`).
pub const TCR_EL1_4K_48BIT: u64 =
    16 | (0b01 << 8) | (0b01 << 10) | (0b11 << 12) | (1 << 23) | (5 << 32);
/// `SCTLR_EL1` with MMU enabled (`M=1, C=1, I=1`, RES1 bits set, PAC disabled).
pub const SCTLR_EL1_MMU_ON: u64 = 0x30D0_1805;
/// `SCTLR_EL1` with Stage-1 MMU off (identity VA==IPA via Stage-2 only, `C=1, I=1`, RES1 bits).
pub const SCTLR_EL1_STAGE2_ONLY: u64 = 0x30D0_1804;

/// Initial EL1 boot handoff registers populated by the hypervisor driver before the first run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct El1BootRegisters {
    pub pc: u64,
    pub vbar_el1: u64,
    pub mair_el1: u64,
    pub tcr_el1: u64,
    pub ttbr0_el1: u64,
    pub cpacr_el1: u64,
    pub cntkctl_el1: u64,
    pub sctlr_el1: u64,
    pub sp_el0: u64,
    pub elr_el1: u64,
    pub spsr_el1: u64,
}

/// Invalid register handoff detected before starting a virtual processor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum El1BootError {
    StubPage,
    TableRoot,
    EntryPoint,
    StackPointer,
}

impl El1BootRegisters {
    /// Invalid handoffs yield a deliberately unaligned, out-of-range PC.
    /// Execution drivers must use [`Self::try_for_el0_entry`] to report the cause.
    pub const fn for_el0_entry(
        stub_gpa: u64,
        ttbr0_el1: u64,
        el0_pc: u64,
        el0_sp: u64,
    ) -> El1BootRegisters {
        match Self::try_for_el0_entry(stub_gpa, ttbr0_el1, el0_pc, el0_sp) {
            Ok(boot) => boot,
            Err(_) => Self {
                pc: u64::MAX,
                vbar_el1: u64::MAX,
                mair_el1: 0,
                tcr_el1: 0,
                ttbr0_el1: u64::MAX,
                cpacr_el1: 0,
                cntkctl_el1: CNTKCTL_EL1_TRAP_EL0_COUNTERS,
                sctlr_el1: SCTLR_EL1_MMU_ON,
                sp_el0: 0,
                elr_el1: u64::MAX,
                spsr_el1: SPSR_EL1_EL0T,
            },
        }
    }

    /// Validate the 48-bit handoff. The trampoline runs at its identity
    /// address across the MMU switch and the stack grows down from SP.
    pub const fn try_for_el0_entry(
        stub_gpa: u64,
        ttbr0_el1: u64,
        el0_pc: u64,
        el0_sp: u64,
    ) -> Result<Self, El1BootError> {
        if stub_gpa & !PAGE_GPA_MASK != 0 {
            return Err(El1BootError::StubPage);
        }
        let Some(pc) = stub_gpa.checked_add(EL1_BOOT_TRAMPOLINE_OFFSET_U64) else {
            return Err(El1BootError::StubPage);
        };
        if ttbr0_el1 & !PAGE_GPA_MASK != 0 || (ttbr0_el1 != 0 && ttbr0_el1 == stub_gpa) {
            return Err(El1BootError::TableRoot);
        }
        if el0_pc >= crate::elf64::LINUX_USER_END || el0_pc & 3 != 0
            || el0_pc & PAGE_GPA_MASK == stub_gpa
        {
            return Err(El1BootError::EntryPoint);
        }
        let Some(stack_byte) = el0_sp.checked_sub(1) else {
            return Err(El1BootError::StackPointer);
        };
        if stack_byte >= crate::elf64::LINUX_USER_END || el0_sp & 15 != 0
            || stack_byte & PAGE_GPA_MASK == stub_gpa
        {
            return Err(El1BootError::StackPointer);
        }
        let sctlr_el1 = if ttbr0_el1 != 0 {
            SCTLR_EL1_MMU_ON
        } else {
            SCTLR_EL1_STAGE2_ONLY
        };
        Ok(El1BootRegisters {
            pc,
            vbar_el1: stub_gpa,
            mair_el1: MAIR_EL1_DEFAULT,
            tcr_el1: TCR_EL1_4K_48BIT,
            ttbr0_el1,
            cpacr_el1: CPACR_EL1_FP_SIMD_ENABLE,
            cntkctl_el1: CNTKCTL_EL1_TRAP_EL0_COUNTERS,
            sctlr_el1,
            sp_el0: el0_sp,
            elr_el1: el0_pc,
            spsr_el1: SPSR_EL1_EL0T,
        })
    }
}

/// Builds the complete 4 KiB kernel-less EL1 stub page (vector table at `0x000`, trampoline at `0x800`).
pub fn build_el1_stub_page() -> [u8; EL1_STUB_PAGE_SIZE] {
    let mut page = [0u8; EL1_STUB_PAGE_SIZE];

    // 1. Populate all 16 vector entries (each 128 bytes): `HVC #slot; ERET; NOP...`
    let slots = page.chunks_exact_mut(EL1_VECTOR_STRIDE);
    for (slot, vector) in (VEC_EL1T_SYNC..=VEC_EL0_32_SERROR).zip(slots) {
        let words = [insn_hvc(slot), INSN_ERET].into_iter().chain(core::iter::repeat(INSN_NOP));
        for (dst, word) in vector.chunks_exact_mut(4).zip(words) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
    }

    // 2. Populate compact EL1 boot trampoline at offset 0x800.
    let boot = page.chunks_exact_mut(4).skip(EL1_BOOT_TRAMPOLINE_OFFSET / 4);
    for (dst, word) in boot.zip(EL1_BOOT_TRAMPOLINE_WORDS) {
        dst.copy_from_slice(&word.to_le_bytes());
    }

    page
}

// ---------------------------------------------------------------------------
// AArch64 `ESR_EL1` / `ESR_EL2` Exception Syndrome Decoding
// ---------------------------------------------------------------------------

/// ARMv8-A Exception Class (`ESR.EC`, bits `[31:26]`).
pub const EC_UNKNOWN: u8 = 0x00;
pub const EC_WF_TRAP: u8 = 0x01;
pub const EC_FP_SIMD_TRAP: u8 = 0x07;
pub const EC_ILLEGAL_STATE: u8 = 0x0E;
pub const EC_SVC_AARCH64: u8 = 0x15;
pub const EC_HVC_AARCH64: u8 = 0x16;
pub const EC_SYSREG_TRAP: u8 = 0x18;
pub const EC_INSN_ABORT_LOWER_EL: u8 = 0x20;
pub const EC_INSN_ABORT_SAME_EL: u8 = 0x21;
pub const EC_PC_ALIGNMENT: u8 = 0x22;
pub const EC_DATA_ABORT_LOWER_EL: u8 = 0x24;
pub const EC_DATA_ABORT_SAME_EL: u8 = 0x25;
pub const EC_SP_ALIGNMENT: u8 = 0x26;
pub const EC_BRK_AARCH64: u8 = 0x3C;

/// Decoded exception cause routed from the EL1 stub (`HVC #slot`) or Stage-2 fault to `LinuxSentry`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GuestTrapCause {
    /// EL0 `SVC #imm16` (`EC == 0x15`): Linux AArch64 syscall (`x8` = nr, `x0..x5` = args).
    Syscall { imm16: u16 },
    /// EL0 Data Abort (`EC == 0x24`): lazy page allocation, COW write fault, or invalid access.
    DataAbort { far: u64, is_write: bool, dfsc: u8 },
    /// EL0 Instruction Abort (`EC == 0x20`): lazy code page fetch or NX violation.
    InstructionAbort { far: u64, ifsc: u8 },
    /// Trapped EL0 system register / counter access (`EC == 0x18`, e.g. `CNTVCT_EL0`/`CNTFRQ_EL0`).
    SysRegTrap { iss: u32 },
    /// EL0 `BRK #imm16` (`EC == 0x3C`) or illegal instruction.
    Breakpoint { imm16: u16 },
    /// Unhandled exception class (surfaced as typed fault, never silently ignored).
    Other { ec: u8, iss: u32, far: u64 },
}

/// Decodes an AArch64 `ESR_EL1` syndrome register and `FAR_EL1` into a typed [`GuestTrapCause`].
pub const fn decode_esr_el1(esr_el1: u64, far_el1: u64) -> GuestTrapCause {
    let ec_u64 = (esr_el1 >> 26) & 0x3F;
    let [ec, ..] = ec_u64.to_le_bytes();
    let [b0, b1, b2, b3, ..] = (esr_el1 & 0x01FF_FFFF).to_le_bytes();
    let iss = u32::from_le_bytes([b0, b1, b2, b3]);
    let imm16 = u16::from_le_bytes([b0, b1]);

    match ec {
        EC_SVC_AARCH64 => GuestTrapCause::Syscall { imm16 },
        EC_DATA_ABORT_LOWER_EL => {
            let is_write = ((iss >> 6) & 1) != 0;
            let dfsc = b0 & 0x3F;
            GuestTrapCause::DataAbort { far: far_el1, is_write, dfsc }
        }
        EC_INSN_ABORT_LOWER_EL => {
            let ifsc = b0 & 0x3F;
            GuestTrapCause::InstructionAbort { far: far_el1, ifsc }
        }
        EC_SYSREG_TRAP => GuestTrapCause::SysRegTrap { iss },
        EC_BRK_AARCH64 => GuestTrapCause::Breakpoint { imm16 },
        _ => GuestTrapCause::Other { ec, iss, far: far_el1 },
    }
}

// ---------------------------------------------------------------------------
// AArch64 Stage-1 4 KiB Page Table Descriptor Helpers
// ---------------------------------------------------------------------------

/// Table descriptor (`bits [1:0] = 0b11`) pointing to a 4 KiB-aligned next-level table.
/// An unaligned or out-of-range GPA produces an invalid descriptor instead of aliasing a page.
pub const fn stage1_table_desc(next_table_gpa: u64) -> u64 {
    if next_table_gpa & !PAGE_GPA_MASK != 0 {
        return 0;
    }
    next_table_gpa | 0b11
}

/// Level-3 4 KiB page descriptor for EL0 user memory (`AF=1`, `SH=InnerShareable`, `AttrIdx=0`).
/// An unaligned or out-of-range GPA produces an invalid descriptor.
pub const fn stage1_el0_page_desc(page_gpa: u64, write: bool, exec: bool) -> u64 {
    if page_gpa & !PAGE_GPA_MASK != 0 {
        return 0;
    }
    let mut desc = page_gpa
        | 0b11          // Valid + Page descriptor at L3
        | (1 << 10)     // AF (Access Flag)
        | (0b11 << 8)   // SH = Inner Shareable
        | (1 << 53);    // PXN = 1 (EL1 never executes EL0 pages!)
    // AP[7:6]: 0b01 = EL0 RW, 0b11 = EL0 RO
    if write {
        desc |= 0b01 << 6;
    } else {
        desc |= 0b11 << 6;
    }
    if !exec {
        desc |= 1 << 54; // UXN = 1
    }
    desc
}
