//! Linux RDMA (`ibverbs`/`uverbs`) sysfs capability probe and `mlx5` BlueFlame MMIO doorbell
//! write helper — zero external C libraries (`libibverbs`/`libmlx5` not required), `#![no_std]`.
//!
//! Probes `/sys/class/infiniband/` and `/dev/infiniband/uverbs*` via raw Linux syscalls
//! (`openat`, `getdents64`, `read`) to classify bare-metal ConnectX (`mlx5`), AWS EFA, and
//! Azure `mlx5` SR-IOV VFs without spawning processes or allocating heap memory.

use super::fs::{CWD, Entries, OpenFlags, getdents64, openat, read};
use crate::{Errno, Path};

pub use crate::linux_net_abi::{
    MLX5_BF_ALIGNMENT, MLX5_BF_MAX_INLINE_BYTES, PCI_VENDOR_AMAZON, PCI_VENDOR_MELLANOX,
    PCI_VENDOR_MICROSOFT, RdmaDeviceCap, RdmaDeviceKind, classify_infiniband_device,
    default_cap_for_kind, parse_hex_u16,
};

#[blaze::noalloc]
#[blaze::nopanic]
fn read_sysfs_file(dir_fd: crate::Fd, rel_path: Path<'_>, buf: &mut [u8]) -> usize {
    let Ok(fd) = super::retry_intr(|| openat(dir_fd, rel_path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)) else {
        return 0;
    };
    super::retry_intr(|| read(fd.fd(), buf)).unwrap_or(0)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn probe_uverbs_present() -> bool {
    let flags = OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
    let path = Path::new(const { crate::cstr_from_nul(b"/dev/infiniband\0") });
    let Ok(dir) = super::retry_intr(|| openat(CWD, path, flags, 0)) else {
        return false;
    };
    let mut dirent_buf = [0u8; 4096];
    walk_uverbs(|| getdents64(dir.fd(), &mut dirent_buf).map(scan_uverbs))
}

enum UverbsBatch {
    Found,
    More,
    End,
}

// Even a short nonempty batch can have a successor. Entries validates each
// record's length and terminating NUL within the bytes returned by the kernel.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nopanic]
fn scan_uverbs(entries: Entries<'_>) -> UverbsBatch {
    let mut batch = UverbsBatch::End;
    for entry in entries {
        if entry.name.starts_with(b"uverbs") {
            return UverbsBatch::Found;
        }
        batch = UverbsBatch::More;
    }
    batch
}

#[blaze::noalloc]
#[blaze::nopanic]
fn walk_uverbs<#[blaze::noalloc] #[blaze::nopanic] F: FnMut() -> Result<UverbsBatch, Errno>>(
    mut next: F,
) -> bool {
    loop {
        match super::retry_intr(&mut next) {
            Ok(UverbsBatch::Found) => return true,
            Ok(UverbsBatch::More) => {}
            Ok(UverbsBatch::End) | Err(_) => return false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Entries, Errno, UverbsBatch, scan_uverbs, walk_uverbs};

    fn record(name: &[u8]) -> [u8; 32] {
        let mut bytes = [0u8; 32];
        bytes[16..18].copy_from_slice(&32u16.to_ne_bytes());
        bytes[19..19 + name.len()].copy_from_slice(name);
        bytes
    }

    #[test]
    fn uverbs_after_a_short_batch_and_an_interruption() {
        let mut first = [0u8; 32 * 20];
        for (i, slot) in first.chunks_exact_mut(32).enumerate() {
            slot.copy_from_slice(&record(if i % 2 == 0 { b"umad0" } else { b"issm0" }));
        }
        let mut second = [0u8; 65];
        second[1..33].copy_from_slice(&record(b"umad1"));
        second[33..].copy_from_slice(&record(b"uverbs0"));
        let mut batches = [
            Ok(&first[..]),
            Err(Errno::Intr),
            Ok(&second[1..]),
        ].into_iter();
        assert!(walk_uverbs(|| batches.next().unwrap_or(Err(Errno::Inval)).map(|b| scan_uverbs(Entries::from_buffer(b)))));
        assert!(batches.next().is_none());
    }

    #[test]
    fn uverbs_stops_at_eof_or_permanent_error() {
        for end in [Ok(scan_uverbs(Entries::from_buffer(&[]))), Err(Errno::Inval)] {
            let mut batches = [Ok(UverbsBatch::More), end, Ok(UverbsBatch::Found)].into_iter();
            assert!(!walk_uverbs(|| batches.next().unwrap_or(Err(Errno::Inval))));
            assert!(matches!(batches.next(), Some(Ok(UverbsBatch::Found))));
        }
    }

    #[test]
    fn malformed_dirent_cannot_match_or_repeat() {
        let mut bytes = record(b"uverbs0");
        // At length 26 the first NUL lies just outside the record.
        for len in [0u16, 18, 19, 26, 33] {
            bytes[16..18].copy_from_slice(&len.to_ne_bytes());
            assert!(matches!(scan_uverbs(Entries::from_buffer(&bytes)), UverbsBatch::End));
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn probe_hyperv_vmbus() -> bool {
    let flags = OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
    let path = Path::new(const { crate::cstr_from_nul(b"/sys/bus/vmbus\0") });
    super::retry_intr(|| openat(CWD, path, flags, 0)).is_ok()
}

/// Probes `/sys/class/infiniband/` and `/dev/infiniband/uverbs*` using raw Linux syscalls and
/// returns the highest-floor [`RdmaDeviceCap`] detected on this host (`MellanoxConnectX` >
/// `AwsEfa` > `AzureMlx5Sriov` > `Unknown`), or `None` if no InfiniBand/RDMA adapter is present.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn probe_rdma_device() -> Option<RdmaDeviceCap> {
    let dir_flags = OpenFlags::READ | OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
    let path = Path::new(const { crate::cstr_from_nul(b"/sys/class/infiniband\0") });
    let board_path = Path::new(const { crate::cstr_from_nul(b"board_id\0") });
    let vendor_path = Path::new(const { crate::cstr_from_nul(b"device/vendor\0") });
    let Ok(ib_dir) = super::retry_intr(|| openat(CWD, path, dir_flags, 0)) else {
        return None;
    };

    let uverbs_present = probe_uverbs_present();
    let is_hyperv = probe_hyperv_vmbus();

    let mut dirent_buf = [0u8; 1024];
    let mut best: Option<RdmaDeviceCap> = None;

    // Bounded reads so a hostile or huge sysfs directory can never loop unboundedly (Rule 18).
    let mut rounds = 0u32;
    while rounds < 16 {
        rounds = rounds.wrapping_add(1);
        let entries = match getdents64(ib_dir.fd(), &mut dirent_buf) {
            Ok(entries) => entries,
            Err(Errno::Intr) => continue, // Counts toward the probe bound.
            Err(_) => break,
        };
        let mut saw_any = false;
        for entry in entries {
            saw_any = true;
            if entry.name == b"." || entry.name == b".." || entry.name.is_empty() {
                continue;
            }
            let mut path_buf = [0u8; 64];
            let Ok(dev_rel) = Path::in_buffer(entry.name, &mut path_buf) else {
                continue;
            };
            let Ok(dev_dir) = super::retry_intr(|| openat(ib_dir.fd(), dev_rel, dir_flags, 0)) else {
                continue;
            };

            let mut board_buf = [0u8; 64];
            let board_len = read_sysfs_file(dev_dir.fd(), board_path, &mut board_buf);
            let board = board_buf.get(..board_len).unwrap_or(&[]);

            let mut vendor_buf = [0u8; 32];
            let vendor_len = read_sysfs_file(dev_dir.fd(), vendor_path, &mut vendor_buf);
            let vendor = vendor_buf.get(..vendor_len).unwrap_or(&[]);

            let kind = classify_infiniband_device(entry.name, board, vendor, is_hyperv);
            let mut cap = default_cap_for_kind(kind, uverbs_present);
            let copy_len = entry.name.len().min(cap.name.len());
            let mut i = 0usize;
            while i < copy_len {
                if let (Some(&b), Some(dst)) = (entry.name.get(i), cap.name.get_mut(i)) {
                    *dst = b;
                }
                i = i.wrapping_add(1);
            }
            let Ok(name_len) = u8::try_from(copy_len) else {
                return None;
            };
            cap.name_len = name_len;

            let replace = match best {
                None => true,
                Some(prev) => cap.priority_rank() > prev.priority_rank(),
            };
            if replace {
                best = Some(cap);
            }
        }
        if !saw_any {
            break;
        }
    }

    best
}

// Order normal and write-combining stores across the device boundary. Rust atomic
// fences alone do not specify PCIe ordering (in particular, the Arm shareability domain).
#[inline]
#[blaze::noalloc(trusted = "sfence and dsb st only order stores and never call an allocator")]
#[blaze::nopanic(trusted = "both store barriers are unprivileged instructions with no call or unwind path")]
fn order_device_stores() {
    // SAFETY: these unprivileged store barriers touch no stack, registers or flags.
    // Leave the compiler memory clobber in place on both architectures.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("sfence", options(nostack, preserves_flags));
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("dsb st", options(nostack, preserves_flags));
    }
}

/// Writes an `mlx5` BlueFlame inline WQE/doorbell burst directly into a write-combining PCIe
/// MMIO BlueFlame register (`bf_reg`) in 64-bit little-endian words.
///
/// Validates before touching MMIO:
/// - `bf_reg` is non-null and 64-byte cache-line aligned ([`MLX5_BF_ALIGNMENT`]).
/// - `wqe_bytes` is non-empty, `<= MLX5_BF_MAX_INLINE_BYTES` (256 B), and a multiple of 8 bytes.
///
/// # Safety
///
/// `bf_reg` must point to a valid, exclusively-owned write-combining MMIO BlueFlame register
/// mapped for the target `mlx5` UAR page with at least `wqe_bytes.len()` writable bytes, and
/// `wqe_bytes` must encode a valid `mlx5` WQE control + data segment for the active QP.
/// The device must accept aligned 64-bit stores without trapping, and the caller must
/// keep all DMA buffers registered and synchronized through completion.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the caller provides an exclusive MMIO aperture and owns the WQE's DMA lifetime.
pub unsafe fn write_blueflame_doorbell(bf_reg: *mut u8, wqe_bytes: &[u8]) -> Result<(), Errno> {
    if bf_reg.is_null()
        || bf_reg.addr() & (MLX5_BF_ALIGNMENT - 1) != 0
        || wqe_bytes.is_empty()
        || wqe_bytes.len() > MLX5_BF_MAX_INLINE_BYTES
        || (wqe_bytes.len() & 7) != 0
    {
        return Err(Errno::Inval);
    }

    // Ensure all prior host-memory WQE / SGE stores are globally visible to the ConnectX HCA
    // before ringing the PCIe MMIO BlueFlame doorbell.
    order_device_stores();

    let words = wqe_bytes.len() >> 3;
    let mut i = 0usize;
    while i < words {
        let base = i << 3;
        let b0 = wqe_bytes.get(base).copied().unwrap_or(0);
        let b1 = wqe_bytes.get(base.wrapping_add(1)).copied().unwrap_or(0);
        let b2 = wqe_bytes.get(base.wrapping_add(2)).copied().unwrap_or(0);
        let b3 = wqe_bytes.get(base.wrapping_add(3)).copied().unwrap_or(0);
        let b4 = wqe_bytes.get(base.wrapping_add(4)).copied().unwrap_or(0);
        let b5 = wqe_bytes.get(base.wrapping_add(5)).copied().unwrap_or(0);
        let b6 = wqe_bytes.get(base.wrapping_add(6)).copied().unwrap_or(0);
        let b7 = wqe_bytes.get(base.wrapping_add(7)).copied().unwrap_or(0);
        let word = u64::from_ne_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        // SAFETY: i < words selects an aligned, nontrapping 8-byte store in the caller's
        // exclusive MMIO range. Wrapping arithmetic needs no Rust allocation provenance.
        unsafe {
            let dst = bf_reg.cast::<u64>().wrapping_add(i);
            core::ptr::write_volatile(dst, word);
        }
        i = i.wrapping_add(1);
    }

    // Order the burst before subsequent stores, including a lock handoff.
    order_device_stores();
    Ok(())
}
