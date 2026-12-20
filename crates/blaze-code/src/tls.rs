//! Thread-locals by index: the descriptor, row and table forms byte for byte (port27/tempo-run
//! THREADS.md, D2), in one home for the three that meet them: blaze-build's getter and ender
//! (`tls::index`, which re-exports these), blaze-emit's access sequence (`pass/tls_index.rs`)
//! and the launcher's run mode, which makes the descriptor and writes each row
//! (blaze-launch-rt `run_mode.rs`, "Thread-locals").
//!
//! - One run-wide DESCRIPTOR ([`DESC_BYTES`], 8-aligned): `key` (the pthread key), `root`
//!   (where a thread's table pointer lives, from the thread register; [`ROOT_OWN`] set = the
//!   Linux form, where the getter stores the root itself), `count` (rows written), `cap` (rows
//!   reserved, at most [`CAP`]), `vars` (the first row). Written by the launcher only; the
//!   getter and the access sequence read it.
//! - A `VarRow` ([`var_row`]): `size`, `align` (a power of two), `init`, `init_len` (at most
//!   `size`). Written once by the control thread before the first record naming its index is
//!   published.
//! - A thread's TABLE: `len`, `rounds`, `desc`, `root_at`, then `len` pointers from
//!   [`TABLE_SLOTS`], null until touched.

use blaze_own::blaze_int::Cast;

/// Symbol shared by the Windows ARM64 emitter and PE linker. The loader writes the
/// module's u32 TLS index at byte 0 of this 16-byte descriptor. At byte 8 the linker
/// supplies a pointer to u64 template offsets in Space::Tls index order.
pub fn windows_descriptor() -> crate::record::Symbol {
    crate::record::Symbol::of_name("blaze Windows ARM64 TLS descriptor 1")
}

/// Selects Windows ARM64 hosted TLS explicitly. A host publishes its C getter
/// in DESC_ROOT and the same VarRows as indexed TLS. A JIT call passes the
/// descriptor and index in x0 and x1 and receives the thread's address in x0.
/// A PE loader index or a pthread root is never valid under this symbol.
pub fn windows_hosted_descriptor() -> crate::record::Symbol {
    crate::record::Symbol::of_name("blaze Windows ARM64 hosted TLS descriptor 1")
}

/// The descriptor's fields: byte offsets, and its size.
pub const DESC_KEY: i32 = 0;
pub const DESC_ROOT: i32 = 8;
pub const DESC_COUNT: i32 = 16;
pub const DESC_CAP: i32 = 24;
pub const DESC_VARS: i32 = 32;
pub const DESC_BYTES: usize = 40;

/// Bit 63 of the descriptor's `root`: the Linux form, where the root is the launcher's own
/// thread-local and the getter stores the table's address there itself.
pub const ROOT_OWN: u64 = 1 << 63;

/// Static 8-byte slots reserved by `blaze-export` at the end of a Linux ELF executable's `PT_TLS`:
/// slot 0 (`+0..+8`) holds the executable's own indexed-TLS table pointer; slot 1 (`+8..+16`)
/// holds the hosted JIT run's indexed-TLS table pointer (`blaze-launcher` / `blaze-ladder`).
pub const ELF_TLS_ROOT_SLOTS: u64 = 2;

/// Total bytes reserved in `PT_TLS` for Rust's static TLS root slots (`16` bytes: own + hosted).
pub const ELF_TLS_ROOT_MEMSZ: u64 = ELF_TLS_ROOT_SLOTS * 8;

/// AArch64 ELF TLS Variant I TCB size in bytes (placed at `tpidr_el0`).
pub const ELF_TLS_TCB_AARCH64: u64 = 16;

/// Computes the `tpidr_el0`-relative offset of slot 1 (the hosted JIT run's TLS table root) from
/// the executable's `PT_TLS` `(p_memsz, p_align)` on Linux AArch64 (ELF TLS Variant I).
///
/// `blaze-export` lays out `PT_TLS` with optional native C TLS `[0, c_memsz)`, followed by
/// [`ELF_TLS_ROOT_SLOTS`] 8-byte Rust slots (`[+0..+8)` = the executable's own TLS root,
/// `[+8..+16)` = the hosted JIT run's TLS root), with `p_align >= 16`. Both glibc and musl place
/// byte 0 of `PT_TLS` at `tpidr_el0 + max(16, p_align)` when `p_vaddr % p_align == 0`.
///
/// Returns `None` if `p_memsz < ELF_TLS_ROOT_MEMSZ` (no hosted slot), `p_memsz` is not 8-byte
/// aligned, `p_align` is nonzero and not a power of two, or the offset overflows / sets bit 63.
pub const fn aarch64_hosted_root_offset_from_pt_tls(p_memsz: u64, p_align: u64) -> Option<u64> {
    if p_memsz < ELF_TLS_ROOT_MEMSZ || p_memsz % 8 != 0 {
        return None;
    }
    let align = if p_align == 0 {
        ELF_TLS_TCB_AARCH64
    } else if !p_align.is_power_of_two() {
        return None;
    } else if p_align < ELF_TLS_TCB_AARCH64 {
        ELF_TLS_TCB_AARCH64
    } else {
        p_align
    };
    let Some(slot1_in_block) = p_memsz.checked_sub(8) else {
        return None;
    };
    let Some(offset) = align.checked_add(slot1_in_block) else {
        return None;
    };
    if offset & ROOT_OWN != 0 {
        return None;
    }
    Some(offset)
}

/// A `VarRow`'s fields: byte offsets, and its size.
pub const ROW_SIZE: i32 = 0;
pub const ROW_ALIGN: i32 = 8;
pub const ROW_INIT: i32 = 16;
pub const ROW_INIT_LEN: i32 = 24;
pub const ROW_BYTES: usize = 32;

/// A thread's table header: byte offsets; the slots start at [`TABLE_SLOTS`].
pub const TABLE_LEN: i32 = 0;
pub const TABLE_ROUNDS: i32 = 8;
pub const TABLE_DESC: i32 = 16;
pub const TABLE_ROOT_AT: i32 = 24;
pub const TABLE_SLOTS: i32 = 32;

/// The rows reserved at start: a thread-local past it is a typed refusal naming it.
pub const CAP: u64 = 65_536;

/// One `VarRow`, little-endian: `size`, `align`, `init`, `init_len`.
/// Panics if the getter cannot round the allocation or copy the initializer
/// without overflow. A zero initializer address may be awaiting relocation.
pub fn var_row(size: u64, align: u64, init: u64, init_len: u64) -> [u8; ROW_BYTES] {
    assert!(align.is_power_of_two(), "TLS alignment must be a power of two");
    // Mirror blaze-build's tls::index getter. It rounds before aligned_alloc
    // and then writes the original size, even if the rounded size wrapped.
    assert!(size.max(1).checked_add(align.max(16) - 1).is_some(), "TLS allocation rounding overflow");
    assert!(init_len <= size, "TLS initializer exceeds variable size");
    assert!(init.checked_add(init_len).is_some(), "TLS initializer address overflow");
    let mut row = [0u8; ROW_BYTES];
    let fields = [(ROW_SIZE, size), (ROW_ALIGN, align), (ROW_INIT, init), (ROW_INIT_LEN, init_len)];
    for (at, value) in fields {
        let at = Cast::<i32, usize>::narrow_or_stop(at);
        row[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    row
}

/// The descriptor's bytes, little-endian: `key`, `root`, `count`, `cap`, `vars`.
/// Panics if the slot or row array is misaligned, wraps or exceeds capacity.
pub fn descriptor(key: u64, root: u64, count: u64, cap: u64, vars: u64) -> [u8; DESC_BYTES] {
    assert!(count <= cap && cap <= CAP, "invalid TLS row count or capacity");
    assert!(root % 8 == 0 && vars % 8 == 0, "unaligned TLS root or rows");
    let stride = Cast::<usize, u64>::widen(ROW_BYTES);
    assert!(vars.checked_add(cap * stride).is_some(), "TLS row array address overflow");
    let mut desc = [0u8; DESC_BYTES];
    let fields = [(DESC_KEY, key), (DESC_ROOT, root), (DESC_COUNT, count), (DESC_CAP, cap), (DESC_VARS, vars)];
    for (at, value) in fields {
        let at = Cast::<i32, usize>::narrow_or_stop(at);
        desc[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    desc
}

#[cfg(test)]
mod tests {
    use super::{CAP, ROOT_OWN, aarch64_hosted_root_offset_from_pt_tls, descriptor, var_row};

    #[test]
    fn tls_relocation_placeholders_and_small_alignments_are_valid() {
        let row = var_row(4, 1, 0, 4);
        assert_eq!(&row[24..], &4u64.to_le_bytes());
        let desc = descriptor(0, ROOT_OWN | 16, CAP, CAP, 0);
        assert_eq!(&desc[16..24], &CAP.to_le_bytes());
    }

    #[test]
    #[should_panic(expected = "power of two")]
    fn rejects_non_power_of_two_alignment() {
        var_row(64, 24, 0, 0);
    }

    #[test]
    #[should_panic(expected = "rounding overflow")]
    fn rejects_overflow_at_getter_minimum_alignment() {
        var_row(u64::MAX - 7, 1, 0, 0);
    }

    #[test]
    #[should_panic(expected = "exceeds variable size")]
    fn rejects_oversized_initializer() {
        var_row(8, 8, 0, 9);
    }

    #[test]
    #[should_panic(expected = "initializer address overflow")]
    fn rejects_wrapping_initializer() {
        var_row(8, 8, u64::MAX - 7, 8);
    }

    #[test]
    #[should_panic(expected = "row count")]
    fn rejects_unreserved_rows() {
        descriptor(0, 0, 2, 1, 0);
    }

    #[test]
    #[should_panic(expected = "capacity")]
    fn rejects_excess_capacity_before_stride_multiplication() {
        descriptor(0, 0, 0, u64::MAX, 0);
    }

    #[test]
    #[should_panic(expected = "unaligned TLS")]
    fn rejects_misaligned_root() {
        descriptor(0, ROOT_OWN | 1, 0, 1, 0);
    }

    #[test]
    #[should_panic(expected = "unaligned TLS")]
    fn rejects_misaligned_row_array() {
        descriptor(0, 0, 0, 1, 1);
    }

    #[test]
    #[should_panic(expected = "array address overflow")]
    fn rejects_wrapping_row_array() {
        descriptor(0, 0, 0, 1, u64::MAX - 31);
    }

    #[test]
    fn aarch64_hosted_root_offset_matches_pt_tls_layout() {
        // Pure Rust executable: 0B C TLS + 16B Rust slots (align 16) -> slot 0 at 16, slot 1 at 24.
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(16, 16), Some(24));
        // 16B C TLS + 16B Rust slots (align 16) -> slot 0 at 32, slot 1 at 40.
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(32, 16), Some(40));
        // 16B C TLS + 16B Rust slots (align 32) -> slot 0 at 48, slot 1 at 56.
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(32, 32), Some(56));
        // Small alignment clamps to the 16-byte AArch64 TCB.
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(16, 0), Some(24));
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(16, 8), Some(24));
        // Refusals: 1-slot legacy binary (memsz 8), empty, unaligned, non-power-of-two, bit-63.
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(8, 16), None);
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(0, 16), None);
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(17, 16), None);
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(16, 24), None);
        assert_eq!(aarch64_hosted_root_offset_from_pt_tls(ROOT_OWN, 16), None);
    }
}
