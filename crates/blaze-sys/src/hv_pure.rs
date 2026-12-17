//! Pure `#![no_std]` cross-OS hypervisor validation and vCPU exit/action seam shared by
//! macOS `Hypervisor.framework` (`hv_macos`), Linux `/dev/kvm` (`hv_linux_kvm`), and Windows
//! `WHPX` (`windows::whpx`).
//!
//! Zero OS calls, zero allocations, zero panics (`#[blaze::noalloc]`, `#[blaze::nopanic]`).

/// Standard 4 KiB Linux AArch64 guest page size.
pub const HV_PAGE_SIZE_4K: u64 = 4096;
/// Apple Silicon 16 KiB host/stage-2 page size (`Hypervisor.framework`).
pub const HV_PAGE_SIZE_16K: u64 = 16_384;

/// Typed validation failure before mapping an `AnonymousPrivateGuestRam` range into stage-2 / EPT.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HvMapRangeError {
    EmptyRange,
    InvalidPageSize,
    Unaligned,
    OutOfBounds,
}

/// Validates that `[host_offset .. host_offset + size_in_bytes)` lies strictly inside a
/// `ram_len`-byte `AnonymousPrivateGuestRam` allocation and that `host_offset`, `guest_phys_addr`,
/// and `size_in_bytes` are all aligned to `page_size` (power of two, >= 4096).
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn hv_validate_gpa_mapping(
    ram_len: usize,
    host_offset: usize,
    guest_phys_addr: u64,
    size_in_bytes: u64,
    page_size: u64,
) -> Result<(), HvMapRangeError> {
    if page_size < HV_PAGE_SIZE_4K || !page_size.is_power_of_two() {
        return Err(HvMapRangeError::InvalidPageSize);
    }
    if size_in_bytes == 0 {
        return Err(HvMapRangeError::EmptyRange);
    }
    let mask = page_size.wrapping_sub(1);
    let host_off_u64 = crate::usize_to_u64(host_offset);
    let ram_len_u64 = crate::usize_to_u64(ram_len);
    if (host_off_u64 & mask) != 0 || (guest_phys_addr & mask) != 0 || (size_in_bytes & mask) != 0 {
        return Err(HvMapRangeError::Unaligned);
    }
    let Some(host_end) = host_off_u64.checked_add(size_in_bytes) else {
        return Err(HvMapRangeError::OutOfBounds);
    };
    if host_end > ram_len_u64 {
        return Err(HvMapRangeError::OutOfBounds);
    }
    if guest_phys_addr.checked_add(size_in_bytes).is_none() {
        return Err(HvMapRangeError::OutOfBounds);
    }
    Ok(())
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum HvMemoryAccessDomain {}

impl crate::flags::Domain for HvMemoryAccessDomain {
    const NAME: &'static str = "HvMemoryAccess";
}

/// Stage-2 guest physical access permissions shared across macOS `hv_vm_map` and Linux KVM.
pub type HvMemoryAccess = crate::flags::Flags<u64, HvMemoryAccessDomain>;

impl HvMemoryAccess {
    /// Guest may read from the mapped IPA range.
    pub const READ: Self = Self::from_bits(1 << 0);
    /// Guest may write to the mapped IPA range.
    pub const WRITE: Self = Self::from_bits(1 << 1);
    /// Guest may execute from the mapped IPA range (host backing pages stay non-executable!).
    pub const EXEC: Self = Self::from_bits(1 << 2);
}

/// AArch64 EL0/EL1 register snapshot exchanged across the thin hypervisor driver loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct HvAarch64Regs {
    pub x: [u64; 31],
    pub sp_el0: u64,
    pub pc: u64,
    pub pstate: u64,
    pub tpidr_el0: u64,
    pub esr_el1: u64,
    pub far_el1: u64,
    pub elr_el1: u64,
    pub spsr_el1: u64,
}

/// Normalized hypervisor VM-exit reason delivered to the host `LinuxSentry` step closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HvExit {
    /// Synchronous guest exception (EL1 stub `HVC #slot` carrying EL0 `SVC`/`DataAbort`/`InsnAbort`,
    /// or direct Stage-2 fault).
    Exception { syndrome: u64, virtual_address: u64, physical_address: u64 },
    /// MMIO exit (KVM ARM64 trap / synthetic doorbell).
    Mmio { phys_addr: u64, data: [u8; 8], len: u32, is_write: bool },
    /// Virtual timer interrupt became pending (`HV_EXIT_REASON_VTIMER_ACTIVATED`).
    VTimer,
    /// Interrupted / canceled run (`HV_EXIT_REASON_CANCELED` or `KVM_EXIT_INTR`).
    Interrupted,
    /// Guest halted / system shutdown.
    Shutdown,
    /// Unknown or internal hypervisor exit code.
    Unknown { code: u32 },
}

/// Control decision returned by the host `LinuxSentry` callback to the thin vCPU run loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HvStepControl {
    /// Write back updated registers and continue executing the vCPU.
    Continue,
    /// Stop the vCPU loop cleanly with an opaque caller status code.
    Stop(i32),
}

#[cfg(test)]
mod tests {
    use super::{
        HV_PAGE_SIZE_4K, HV_PAGE_SIZE_16K, HvMapRangeError, hv_validate_gpa_mapping,
    };

    #[test]
    fn gpa_mapping_validation_enforces_alignment_and_bounds() {
        assert_eq!(hv_validate_gpa_mapping(65_536, 0, 0x10_0000, 16_384, HV_PAGE_SIZE_16K), Ok(()));
        assert_eq!(hv_validate_gpa_mapping(65_536, 4096, 0x10_1000, 4096, HV_PAGE_SIZE_4K), Ok(()));
        assert_eq!(
            hv_validate_gpa_mapping(65_536, 0, 0x10_0000, 0, HV_PAGE_SIZE_4K),
            Err(HvMapRangeError::EmptyRange)
        );
        assert_eq!(
            hv_validate_gpa_mapping(65_536, 4096, 0x10_0000, 16_384, HV_PAGE_SIZE_16K),
            Err(HvMapRangeError::Unaligned)
        );
        assert_eq!(
            hv_validate_gpa_mapping(65_536, 49_152, 0x10_0000, 32_768, HV_PAGE_SIZE_16K),
            Err(HvMapRangeError::OutOfBounds)
        );
        assert_eq!(
            hv_validate_gpa_mapping(65_536, 0, 0x10_0000, 4096, 2048),
            Err(HvMapRangeError::InvalidPageSize)
        );
    }
}
