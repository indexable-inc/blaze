//! Filesystem-aware optimization capabilities and typed sans-IO planners (`bstd::fs::opts`).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocations,
//! zero stored allocators, zero `core::fmt`, and zero `as` casts:
//!
//! 1. **Rule-74 verify-once mount capabilities ([`FsKind`], [`FsCapFlags`], [`FsCaps`])**:
//!    - Probed once per mount root (by [`crate::fs::probe::probe_dir_caps`] or constructed from
//!      `statfs` magic / filesystem type name via [`FsCaps::from_statfs_magic`] and
//!      [`FsCaps::from_fstype_name`]).
//!    - Enforces verified power-of-two [`BlockSize`] (`[512, 1_048_576]`) and [`AlignBytes`]
//!      invariants at construction so downstream planners never re-validate or panic.
//! 2. **Strict LLM-first policy enums & newtypes (Rules 3, 73, 83)**:
//!    - Zero bare `bool` flags or swappable bare integers at planner boundaries: uses
//!      [`FileOffset`], [`FileLen`], [`ByteRange`], [`CopyPolicy`], [`ReadAccess`], [`TrimPolicy`],
//!      [`PreallocPolicy`], [`DirectIoPolicy`], and [`CaseSensitivity`].
//!    - Zero silent fallbacks: requiring zero-copy CoW on a non-reflink filesystem fails loudly
//!      with [`FsOptError::ReflinkUnsupported`]; requiring direct I/O on `tmpfs` fails loudly with
//!      [`FsOptError::DirectIoUnsupported`]; requiring exact block-aligned trim on unaligned
//!      ranges fails loudly with [`FsOptError::UnalignedTrim`].
//! 3. **Six canonical filesystem optimization planners + direct-I/O range planner**:
//!    - [`FsCaps::plan_copy`] -> [`CopyPlan`] (`ReflinkCow`, `KernelCopyRange`, `BufferedCopy`).
//!    - [`FsCaps::plan_read`] -> [`ReadPlan`] (Rule 51: small records `pread` into task frame,
//!      large immutable arrays `mmap` read-only through kernel page cache, streaming `BlockVol`
//!      aligned direct I/O).
//!    - [`FsCaps::plan_cow_commit_sync`] -> [`CowCommitSyncPlan`] (Phase-1 `F_BARRIERFSYNC`
//!      ordered barrier on APFS + Phase-2 `FullDurable` superblock flip on every filesystem).
//!    - [`FsCaps::plan_trim`] -> [`TrimPlan`] (strictly block-aligned hole punching; never
//!      punches partial sectors).
//!    - [`FsCaps::plan_dir_scan`] -> [`DirScanPlan`] (`getattrlistbulk` / `NtQueryDirectoryFile`,
//!      `getdents64+d_type`, or `BasicReadDir`).
//!    - [`FsCaps::plan_prealloc`] -> [`PreallocPlan`] (block-aligned extent preallocation).
//!    - [`FsCaps::plan_direct_io`] -> [`DioRange`] (verified direct-I/O offset/length/buffer
//!      alignment planner).

#![blaze::sans_io]
#![forbid(unsafe_code)]

// ============================================================================
// Constants: Filesystem Magic Numbers & Bounded Planner Sizes
// ============================================================================

/// Linux `EXT4_SUPER_MAGIC` (`linux/magic.h`).
pub const MAGIC_EXT4: u64 = 0x0000_EF53;

/// Linux `XFS_SB_MAGIC` (`"XFSB"`, `linux/magic.h`).
pub const MAGIC_XFS: u64 = 0x5846_5342;

/// Linux `BTRFS_SUPER_MAGIC` (`linux/magic.h`).
pub const MAGIC_BTRFS: u64 = 0x9123_683E;

/// Linux `ZFS_SUPER_MAGIC` (`linux/magic.h`).
pub const MAGIC_ZFS: u64 = 0x2FC1_2FC1;

/// Linux `TMPFS_MAGIC` (`linux/magic.h`).
pub const MAGIC_TMPFS: u64 = 0x0102_1994;

/// Linux `NTFS_SB_MAGIC` (`"NTFS"` little-endian, `linux/magic.h`).
pub const MAGIC_NTFS: u64 = 0x5346_544E;

/// Linux `NTFS3_SUPER_MAGIC` (`"ntfs"` little-endian, `linux/magic.h`).
pub const MAGIC_NTFS3: u64 = 0x7366_746E;

/// Symbolic 4CC tag for macOS APFS (`"APFS"` big-endian).
pub const MAGIC_APFS: u64 = 0x4150_4653;

/// Symbolic 4CC tag for Windows ReFS (`"ReFS"` big-endian).
pub const MAGIC_REFS: u64 = 0x5265_4653;

/// Lowercase 4CC tag for macOS APFS (`"apfs"` big-endian).
const MAGIC_APFS_LOWER: u64 = 0x6170_6673;
/// Little-endian 4CC tag for macOS APFS (`"APFS"`).
const MAGIC_APFS_LE: u64 = 0x5346_5041;
/// Little-endian lowercase 4CC tag for macOS APFS (`"apfs"`).
const MAGIC_APFS_LOWER_LE: u64 = 0x7366_7061;

/// Big-endian 4CC tag for NTFS (`"NTFS"`).
const MAGIC_NTFS_BE: u64 = 0x4E54_4653;
/// Uppercase 4CC tag for ReFS (`"REFS"`).
const MAGIC_REFS_UPPER: u64 = 0x5245_4653;
/// Lowercase 4CC tag for ReFS (`"refs"`).
const MAGIC_REFS_LOWER: u64 = 0x7265_6673;
/// Little-endian 4CC tag for ReFS (`"ReFS"`).
const MAGIC_REFS_LE: u64 = 0x5346_6552;

/// Rule-51 threshold (64 KiB): immutable records smaller than this are read with one `pread` into
/// the asking task's `Frame`; payloads at or above this threshold are mapped read-only so the
/// kernel page cache is the only cache.
pub const MMAP_READ_THRESHOLD_BYTES: u64 = 64 * 1024;

/// Bounded per-call ceiling for `copy_file_range` (16 MiB, Rule 18 `bounded-progress`).
pub const KERNEL_COPY_CHUNK_MAX: u32 = 16 * 1024 * 1024;

/// Minimum buffered copy scratch size (64 KiB).
pub const BUFFERED_COPY_BUF_MIN: u32 = 64 * 1024;

/// Medium buffered copy scratch size (256 KiB).
pub const BUFFERED_COPY_BUF_MID: u32 = 256 * 1024;

/// Maximum buffered copy scratch size (1 MiB).
pub const BUFFERED_COPY_BUF_MAX: u32 = 1024 * 1024;

/// Default batch buffer size for bulk attribute directory scans (`getattrlistbulk` /
/// `NtQueryDirectoryFile`, 64 KiB).
pub const BULK_ATTR_BATCH_BYTES: u32 = 64 * 1024;

/// Default buffer size for `getdents64` typed directory scans (64 KiB).
pub const GETDENTS_BUF_BYTES: u32 = 64 * 1024;

/// Minimum valid filesystem block size (512 B hardware sector).
pub const MIN_BLOCK_SIZE: u32 = 512;

/// Canonical 4 KiB filesystem block size.
pub const DEFAULT_BLOCK_SIZE: u32 = 4096;

/// Maximum valid filesystem block size (1 MiB).
pub const MAX_BLOCK_SIZE: u32 = 1024 * 1024;

/// Standard POSIX / NTFS / APFS single-component filename length ceiling in bytes.
pub const DEFAULT_MAX_NAME_BYTES: u16 = 255;

// ============================================================================
// Internal Zero-`as`-Cast Numeric Helpers
// ============================================================================

#[inline]
#[must_use]
const fn u32_to_u64(v: u32) -> u64 {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

#[inline]
#[must_use]
const fn u64_to_u32_checked(v: u64) -> Option<u32> {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    if (b4 | b5 | b6 | b7) != 0 {
        return None;
    }
    Some(u32::from_le_bytes([b0, b1, b2, b3]))
}

#[inline]
#[must_use]
const fn align_down_u64(value: u64, align: u64) -> u64 {
    value & !(align - 1)
}

#[inline]
#[must_use]
const fn align_up_u64(value: u64, align: u64) -> Option<u64> {
    let mask = align - 1;
    match value.checked_add(mask) {
        Some(sum) => Some(sum & !mask),
        None => None,
    }
}

#[inline]
#[must_use]
const fn normalize_block_size(raw: u32) -> BlockSize {
    if raw == 0 {
        return BlockSize::DEFAULT_4K;
    }
    if raw < MIN_BLOCK_SIZE {
        return BlockSize(MIN_BLOCK_SIZE);
    }
    if raw >= MAX_BLOCK_SIZE {
        return BlockSize(MAX_BLOCK_SIZE);
    }
    match raw.checked_next_power_of_two() {
        Some(pow2) if pow2 <= MAX_BLOCK_SIZE => BlockSize(pow2),
        _ => BlockSize(MAX_BLOCK_SIZE),
    }
}

#[inline]
#[must_use]
const fn dio_align_for_block_size(block_size: BlockSize) -> AlignBytes {
    let bs = block_size.bytes();
    if bs < DEFAULT_BLOCK_SIZE {
        AlignBytes(bs)
    } else {
        AlignBytes::PAGE_4K
    }
}

#[inline]
#[must_use]
const fn trimmed_ascii_eq_ignore_case(raw: &[u8], expected_lower: &[u8]) -> bool {
    let mut raw_len = 0usize;
    while raw_len < raw.len() && raw[raw_len] != 0 {
        raw_len += 1;
    }
    if raw_len != expected_lower.len() {
        return false;
    }
    let mut i = 0usize;
    while i < raw_len {
        if raw[i].to_ascii_lowercase() != expected_lower[i] {
            return false;
        }
        i += 1;
    }
    true
}

// ============================================================================
// Checked Newtypes & Proof Types (Rules 73 & 74)
// ============================================================================

/// Byte offset from the start of a file or block volume.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct FileOffset(pub u64);

impl FileOffset {
    /// Start of a file (`0`).
    pub const ZERO: Self = Self(0);

    /// Raw byte offset.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Checked end offset (`self + len`).
    #[inline]
    #[must_use]
    pub const fn checked_add(self, len: FileLen) -> Option<FileOffset> {
        match self.0.checked_add(len.0) {
            Some(end) => Some(FileOffset(end)),
            None => None,
        }
    }

    /// Returns `true` when this offset is a multiple of `align`.
    #[inline]
    #[must_use]
    pub const fn is_aligned_to(self, align: AlignBytes) -> bool {
        (self.0 & align.mask_u64()) == 0
    }

    /// Returns `true` when this offset is a multiple of `block_size`.
    #[inline]
    #[must_use]
    pub const fn is_block_aligned(self, block_size: BlockSize) -> bool {
        (self.0 & block_size.mask_u64()) == 0
    }
}

/// Byte length of a file, extent, or I/O range.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct FileLen(pub u64);

impl FileLen {
    /// Zero-byte length.
    pub const ZERO: Self = Self(0);

    /// Raw byte count.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Returns `true` when the length is zero.
    #[inline]
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` when this length is a multiple of `align`.
    #[inline]
    #[must_use]
    pub const fn is_aligned_to(self, align: AlignBytes) -> bool {
        (self.0 & align.mask_u64()) == 0
    }

    /// Returns `true` when this length is a multiple of `block_size`.
    #[inline]
    #[must_use]
    pub const fn is_block_aligned(self, block_size: BlockSize) -> bool {
        (self.0 & block_size.mask_u64()) == 0
    }
}

/// Named `[offset, offset + len)` byte interval (prevents swapping offset and length).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct ByteRange {
    pub offset: FileOffset,
    pub len: FileLen,
}

impl ByteRange {
    /// Constructs a [`ByteRange`] after verifying `offset + len` does not overflow `u64`.
    #[inline]
    pub const fn try_new(offset: FileOffset, len: FileLen) -> Result<Self, FsOptError> {
        if offset.checked_add(len).is_none() {
            return Err(FsOptError::LengthOverflow { offset, len });
        }
        Ok(Self { offset, len })
    }

    /// Exclusive end offset (`offset + len`), or `None` if `offset + len` overflows `u64`.
    #[inline]
    #[must_use]
    pub const fn checked_end(self) -> Option<FileOffset> {
        self.offset.checked_add(self.len)
    }
}

/// Verified power-of-two filesystem block size in `[512, 1_048_576]` bytes (Rule 74 proof type).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct BlockSize(u32);

impl BlockSize {
    /// 512-byte sector size.
    pub const SECTOR_512: Self = Self(512);
    /// Standard 4 KiB filesystem block size.
    pub const DEFAULT_4K: Self = Self(4096);
    /// 16 KiB block size.
    pub const BLOCK_16K: Self = Self(16 * 1024);
    /// 64 KiB block size.
    pub const BLOCK_64K: Self = Self(64 * 1024);
    /// 128 KiB block size (ZFS default recordsize).
    pub const BLOCK_128K: Self = Self(128 * 1024);

    /// Verifies once that `bytes` is a power of two within `[MIN_BLOCK_SIZE, MAX_BLOCK_SIZE]`.
    #[inline]
    pub const fn try_new(bytes: u32) -> Result<Self, FsOptError> {
        if bytes < MIN_BLOCK_SIZE || bytes > MAX_BLOCK_SIZE || !bytes.is_power_of_two() {
            return Err(FsOptError::InvalidBlockSize { block_size: bytes });
        }
        Ok(Self(bytes))
    }

    /// Verified block size in bytes as `u32`.
    #[inline]
    #[must_use]
    pub const fn bytes(self) -> u32 {
        self.0
    }

    /// Verified block size in bytes as `u64`.
    #[inline]
    #[must_use]
    pub const fn bytes_u64(self) -> u64 {
        u32_to_u64(self.0)
    }

    /// Bitmask `bytes - 1` for power-of-two alignment checks.
    #[inline]
    #[must_use]
    pub const fn mask_u64(self) -> u64 {
        u32_to_u64(self.0 - 1)
    }

    /// Converts this verified block size to an [`AlignBytes`] proof value.
    #[inline]
    #[must_use]
    pub const fn as_align(self) -> AlignBytes {
        AlignBytes(self.0)
    }
}

/// Verified non-zero power-of-two byte alignment (Rule 74 proof type).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct AlignBytes(u32);

impl AlignBytes {
    /// 64-byte cache-line alignment for frame `pread` buffers.
    pub const CACHE_LINE: Self = Self(64);
    /// 512-byte hardware sector alignment.
    pub const SECTOR_512: Self = Self(512);
    /// 4 KiB page / NVMe sector alignment.
    pub const PAGE_4K: Self = Self(4096);
    /// 16 KiB Apple Silicon page alignment.
    pub const PAGE_16K: Self = Self(16 * 1024);

    /// Verifies once that `bytes` is a non-zero power of two.
    #[inline]
    pub const fn try_new(bytes: u32) -> Result<Self, FsOptError> {
        if bytes == 0 || !bytes.is_power_of_two() {
            return Err(FsOptError::InvalidAlignment { align: bytes });
        }
        Ok(Self(bytes))
    }

    /// Verified alignment in bytes as `u32`.
    #[inline]
    #[must_use]
    pub const fn bytes(self) -> u32 {
        self.0
    }

    /// Verified alignment in bytes as `u64`.
    #[inline]
    #[must_use]
    pub const fn bytes_u64(self) -> u64 {
        u32_to_u64(self.0)
    }

    /// Bitmask `bytes - 1` for power-of-two alignment checks.
    #[inline]
    #[must_use]
    pub const fn mask_u64(self) -> u64 {
        u32_to_u64(self.0 - 1)
    }
}

// ============================================================================
// Typed Errors (Rules 3 & 19: Never Silent, Always Name What Failed)
// ============================================================================

/// Typed refusal returned by [`FsCaps`] construction and optimization planners.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum FsOptError {
    /// Caller required zero-copy CoW reflink ([`CopyPolicy::RequireReflinkCow`]), but `kind`
    /// does not support reflinks.
    ReflinkUnsupported { kind: FsKind },
    /// Caller requested uncached direct I/O ([`ReadAccess::DirectBlockVol`] or
    /// [`FsCaps::plan_direct_io`]), but `kind` does not support direct I/O (for example `tmpfs`).
    DirectIoUnsupported { kind: FsKind },
    /// Caller required hole punching ([`TrimPolicy::RequireExactBlockAligned`]), but `kind` does
    /// not support hole punching.
    PunchHoleUnsupported { kind: FsKind },
    /// Caller required extent preallocation ([`PreallocPolicy::RequireSupported`]), but `kind`
    /// does not support extent preallocation (for example CoW ZFS).
    PreallocUnsupported { kind: FsKind },
    /// `offset + len` overflowed `u64` (or aligned length overflowed `u64`).
    LengthOverflow { offset: FileOffset, len: FileLen },
    /// Filesystem block size was zero, below 512 bytes, above 1 MiB, or not a power of two.
    InvalidBlockSize { block_size: u32 },
    /// Alignment was zero or not a power of two.
    InvalidAlignment { align: u32 },
    /// Direct-I/O alignment was below 512 bytes or exceeded the filesystem's block size.
    InvalidDioAlign { dio_align: AlignBytes, block_size: BlockSize },
    /// Maximum filename component length cannot be zero.
    InvalidMaxNameBytes,
    /// Strict trim range was zero-length or not aligned to `block_size`.
    UnalignedTrim { offset: FileOffset, len: FileLen, block_size: BlockSize },
    /// Direct-I/O range was zero-length or not aligned to `align`.
    UnalignedDirectIo { offset: FileOffset, len: FileLen, align: AlignBytes },
}

// ============================================================================
// Filesystem Kind, Capability Bitset & Mount Capabilities (Rule 74)
// ============================================================================

/// Canonical filesystem identity probed from `statfs` / volume metadata.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum FsKind {
    /// Apple File System (macOS).
    Apfs,
    /// Linux ext4.
    Ext4,
    /// Linux XFS (with reflink support).
    Xfs,
    /// Linux Btrfs.
    Btrfs,
    /// OpenZFS.
    Zfs,
    /// In-memory `tmpfs`.
    Tmpfs,
    /// Windows NTFS.
    Ntfs,
    /// Windows Resilient File System (ReFS).
    Refs,
    /// Unrecognized or synthetic filesystem; conservatively claims no optional capabilities.
    Unknown,
}

impl FsKind {
    /// All 8 recognized canonical filesystems.
    pub const ALL_KNOWN: [FsKind; 8] = [
        FsKind::Apfs,
        FsKind::Ext4,
        FsKind::Xfs,
        FsKind::Btrfs,
        FsKind::Zfs,
        FsKind::Tmpfs,
        FsKind::Ntfs,
        FsKind::Refs,
    ];

    /// All 9 [`FsKind`] variants including [`FsKind::Unknown`].
    pub const ALL: [FsKind; 9] = [
        FsKind::Apfs,
        FsKind::Ext4,
        FsKind::Xfs,
        FsKind::Btrfs,
        FsKind::Zfs,
        FsKind::Tmpfs,
        FsKind::Ntfs,
        FsKind::Refs,
        FsKind::Unknown,
    ];

    /// Canonical lowercase name of this filesystem kind.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            FsKind::Apfs => "apfs",
            FsKind::Ext4 => "ext4",
            FsKind::Xfs => "xfs",
            FsKind::Btrfs => "btrfs",
            FsKind::Zfs => "zfs",
            FsKind::Tmpfs => "tmpfs",
            FsKind::Ntfs => "ntfs",
            FsKind::Refs => "refs",
            FsKind::Unknown => "unknown",
        }
    }

    /// Parses a NUL-terminated or exact ASCII filesystem type name (macOS `statfs.f_fstypename`
    /// such as `"apfs"`, or Windows volume type names `"NTFS"` / `"ReFS"`).
    #[inline]
    #[must_use]
    pub const fn from_fstype_name(name: &[u8]) -> FsKind {
        if trimmed_ascii_eq_ignore_case(name, b"apfs") {
            FsKind::Apfs
        } else if trimmed_ascii_eq_ignore_case(name, b"ext4") {
            FsKind::Ext4
        } else if trimmed_ascii_eq_ignore_case(name, b"xfs") {
            FsKind::Xfs
        } else if trimmed_ascii_eq_ignore_case(name, b"btrfs") {
            FsKind::Btrfs
        } else if trimmed_ascii_eq_ignore_case(name, b"zfs") {
            FsKind::Zfs
        } else if trimmed_ascii_eq_ignore_case(name, b"tmpfs") {
            FsKind::Tmpfs
        } else if trimmed_ascii_eq_ignore_case(name, b"ntfs")
            || trimmed_ascii_eq_ignore_case(name, b"ntfs3")
        {
            FsKind::Ntfs
        } else if trimmed_ascii_eq_ignore_case(name, b"refs") {
            FsKind::Refs
        } else {
            FsKind::Unknown
        }
    }

    /// Maps a `statfs` magic number (Linux `f_type` or 4CC tag for APFS/NTFS/ReFS) to [`FsKind`].
    #[inline]
    #[must_use]
    pub const fn from_statfs_magic(magic: u64) -> FsKind {
        match magic {
            MAGIC_APFS | MAGIC_APFS_LOWER | MAGIC_APFS_LE | MAGIC_APFS_LOWER_LE => FsKind::Apfs,
            MAGIC_EXT4 => FsKind::Ext4,
            MAGIC_XFS => FsKind::Xfs,
            MAGIC_BTRFS => FsKind::Btrfs,
            MAGIC_ZFS => FsKind::Zfs,
            MAGIC_TMPFS => FsKind::Tmpfs,
            MAGIC_NTFS | MAGIC_NTFS3 | MAGIC_NTFS_BE => FsKind::Ntfs,
            MAGIC_REFS | MAGIC_REFS_UPPER | MAGIC_REFS_LOWER | MAGIC_REFS_LE => FsKind::Refs,
            _ => FsKind::Unknown,
        }
    }
}

/// Filename case-comparison policy of a mounted filesystem.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum CaseSensitivity {
    /// Names differing only in ASCII/Unicode case refer to distinct entries (Linux, case-sensitive APFS).
    Sensitive,
    /// Names differing only in case collide on the same entry (default macOS APFS, Windows NTFS/ReFS).
    Insensitive,
}

/// Bitset of optional kernel/filesystem capabilities probed once per mount root.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct FsCapFlags(u32);

impl FsCapFlags {
    /// No optional capabilities enabled.
    pub const NONE: Self = Self(0);
    /// Copy-on-write extent cloning (`clonefile` / `FICLONE` / `FSCTL_DUPLICATE_EXTENTS_TO_FILE`).
    pub const REFLINK_COW: Self = Self(1 << 0);
    /// In-kernel zero-userspace copy (`copy_file_range`).
    pub const KERNEL_COPY_RANGE: Self = Self(1 << 1);
    /// Sparse extent deallocation (`F_PUNCHHOLE` / `FALLOC_FL_PUNCH_HOLE` / `FSCTL_SET_ZERO_DATA`).
    pub const PUNCH_HOLE: Self = Self(1 << 2);
    /// Extent preallocation (`F_PREALLOCATE` / `fallocate` / `FileAllocationInfo`).
    pub const PREALLOCATE: Self = Self(1 << 3);
    /// Fast ordered write barrier without drive cache flush (`F_BARRIERFSYNC` on APFS).
    pub const BARRIER_SYNC: Self = Self(1 << 4);
    /// Atomic directory entry swap (`renamex_np(RENAME_SWAP)` / `renameat2(RENAME_EXCHANGE)`).
    pub const ATOMIC_SWAP: Self = Self(1 << 5);
    /// Bulk directory attribute / typed entry scan (`getattrlistbulk` / `getdents64+d_type` /
    /// `NtQueryDirectoryFile`).
    pub const BULK_DIR_SCAN: Self = Self(1 << 6);
    /// Uncached direct I/O (`F_NOCACHE` / `O_DIRECT` / `FILE_FLAG_NO_BUFFERING`).
    pub const DIRECT_IO: Self = Self(1 << 7);

    /// Bitmask of all defined capability bits.
    pub const ALL_MASK: u32 = (1 << 8) - 1;

    /// Constructs flags from raw bits, masking to defined capability bits.
    #[inline]
    #[must_use]
    pub const fn from_bits_truncate(bits: u32) -> Self {
        Self(bits & Self::ALL_MASK)
    }

    /// Raw bit representation.
    #[inline]
    #[must_use]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` when all bits in `flag` are set.
    #[inline]
    #[must_use]
    pub const fn contains(self, flag: Self) -> bool {
        (self.0 & flag.0) == flag.0
    }

    /// Returns the bitwise union `self | other`.
    #[inline]
    #[must_use]
    pub const fn with(self, other: Self) -> Self {
        Self((self.0 | other.0) & Self::ALL_MASK)
    }

    /// Returns `self` with all bits in `other` cleared.
    #[inline]
    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

/// Named arguments for [`FsCaps::try_new`] (Rule 83 `options-struct`).
#[blaze::args]
pub struct FsCapsOpts {
    pub kind: FsKind,
    pub block_size: BlockSize,
    pub dio_align: AlignBytes,
    pub max_name_bytes: u16,
    pub flags: FsCapFlags,
    pub case_sensitivity: CaseSensitivity,
}

/// Verified filesystem capabilities probed once per mount root (Rule 74 `verify-once`).
///
/// Every [`FsCaps`] guarantees at construction:
/// - `block_size` is a power of two in `[512, 1_048_576]`.
/// - `dio_align` is a power of two in `[512, block_size.bytes()]` and divides `block_size`.
/// - `max_name_bytes >= 1`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct FsCaps {
    kind: FsKind,
    block_size: BlockSize,
    dio_align: AlignBytes,
    max_name_bytes: u16,
    flags: FsCapFlags,
    case_sensitivity: CaseSensitivity,
}

impl FsCaps {
    /// Canonical capability profile for `kind` with standard 4 KiB block and direct-I/O alignment.
    #[inline]
    #[must_use]
    pub const fn for_kind(kind: FsKind) -> Self {
        let (flags, case_sensitivity) = match kind {
            FsKind::Apfs => (
                FsCapFlags::REFLINK_COW
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::BARRIER_SYNC)
                    .with(FsCapFlags::ATOMIC_SWAP)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Insensitive,
            ),
            FsKind::Ext4 => (
                FsCapFlags::KERNEL_COPY_RANGE
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::ATOMIC_SWAP)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Sensitive,
            ),
            FsKind::Xfs | FsKind::Btrfs => (
                FsCapFlags::REFLINK_COW
                    .with(FsCapFlags::KERNEL_COPY_RANGE)
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::ATOMIC_SWAP)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Sensitive,
            ),
            FsKind::Zfs => (
                FsCapFlags::REFLINK_COW
                    .with(FsCapFlags::KERNEL_COPY_RANGE)
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Sensitive,
            ),
            FsKind::Tmpfs => (
                FsCapFlags::KERNEL_COPY_RANGE
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::ATOMIC_SWAP)
                    .with(FsCapFlags::BULK_DIR_SCAN),
                CaseSensitivity::Sensitive,
            ),
            FsKind::Ntfs => (
                FsCapFlags::PUNCH_HOLE
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Insensitive,
            ),
            FsKind::Refs => (
                FsCapFlags::REFLINK_COW
                    .with(FsCapFlags::PUNCH_HOLE)
                    .with(FsCapFlags::PREALLOCATE)
                    .with(FsCapFlags::BULK_DIR_SCAN)
                    .with(FsCapFlags::DIRECT_IO),
                CaseSensitivity::Insensitive,
            ),
            FsKind::Unknown => (FsCapFlags::NONE, CaseSensitivity::Sensitive),
        };
        Self {
            kind,
            block_size: BlockSize::DEFAULT_4K,
            dio_align: AlignBytes::PAGE_4K,
            max_name_bytes: DEFAULT_MAX_NAME_BYTES,
            flags,
            case_sensitivity,
        }
    }

    /// Constructs verified [`FsCaps`] from a `statfs` magic number and reported block size.
    ///
    /// Recognizes Linux `EXT4_SUPER_MAGIC`, `XFS_SB_MAGIC`, `BTRFS_SUPER_MAGIC`,
    /// `ZFS_SUPER_MAGIC`, `TMPFS_MAGIC`, `NTFS_SB_MAGIC`/`NTFS3_SUPER_MAGIC`, plus 4CC tags for
    /// macOS APFS (`MAGIC_APFS`) and Windows ReFS (`MAGIC_REFS`). A zero `block_size` uses the
    /// canonical 4 KiB default; non-power-of-two block sizes are normalized up to the next valid
    /// power of two in `[512, 1_048_576]`.
    #[inline]
    #[must_use]
    pub const fn from_statfs_magic(magic: u64, block_size: u32) -> Self {
        let base = Self::for_kind(FsKind::from_statfs_magic(magic));
        let normalized = normalize_block_size(block_size);
        let dio_align = dio_align_for_block_size(normalized);
        Self { block_size: normalized, dio_align, ..base }
    }

    /// Constructs verified [`FsCaps`] from a NUL-terminated or exact ASCII filesystem name
    /// (such as macOS `statfs.f_fstypename` `"apfs"` or Windows `"NTFS"` / `"ReFS"`) and reported
    /// block size.
    #[inline]
    #[must_use]
    pub const fn from_fstype_name(name: &[u8], block_size: u32) -> Self {
        let base = Self::for_kind(FsKind::from_fstype_name(name));
        let normalized = normalize_block_size(block_size);
        let dio_align = dio_align_for_block_size(normalized);
        Self { block_size: normalized, dio_align, ..base }
    }

    /// Explicit verified constructor validating all structural invariants once (Rules 74 & 83).
    #[inline]
    pub const fn try_new(opts: FsCapsOpts) -> Result<Self, FsOptError> {
        if opts.dio_align.bytes() < MIN_BLOCK_SIZE
            || opts.dio_align.bytes() > opts.block_size.bytes()
        {
            return Err(FsOptError::InvalidDioAlign {
                dio_align: opts.dio_align,
                block_size: opts.block_size,
            });
        }
        if opts.max_name_bytes == 0 {
            return Err(FsOptError::InvalidMaxNameBytes);
        }
        Ok(Self {
            kind: opts.kind,
            block_size: opts.block_size,
            dio_align: opts.dio_align,
            max_name_bytes: opts.max_name_bytes,
            flags: opts.flags,
            case_sensitivity: opts.case_sensitivity,
        })
    }

    /// Returns a copy of these capabilities with an explicit [`CaseSensitivity`] override
    /// (for example case-sensitive APFS volumes).
    #[inline]
    #[must_use]
    pub const fn with_case_sensitivity(self, case_sensitivity: CaseSensitivity) -> Self {
        Self { case_sensitivity, ..self }
    }

    /// Returns a copy of these capabilities with explicit capability flags.
    #[inline]
    #[must_use]
    pub const fn with_flags(self, flags: FsCapFlags) -> Self {
        Self { flags, ..self }
    }

    /// Filesystem kind.
    #[inline]
    #[must_use]
    pub const fn kind(self) -> FsKind {
        self.kind
    }

    /// Verified filesystem block size proof value.
    #[inline]
    #[must_use]
    pub const fn block_size(self) -> BlockSize {
        self.block_size
    }

    /// Verified filesystem block size in bytes.
    #[inline]
    #[must_use]
    pub const fn block_size_bytes(self) -> u32 {
        self.block_size.bytes()
    }

    /// Verified direct-I/O alignment proof value.
    #[inline]
    #[must_use]
    pub const fn dio_align(self) -> AlignBytes {
        self.dio_align
    }

    /// Verified direct-I/O alignment in bytes.
    #[inline]
    #[must_use]
    pub const fn dio_align_bytes(self) -> u32 {
        self.dio_align.bytes()
    }

    /// Maximum single-component filename length in bytes.
    #[inline]
    #[must_use]
    pub const fn max_name_bytes(self) -> u16 {
        self.max_name_bytes
    }

    /// Capability flag bitset.
    #[inline]
    #[must_use]
    pub const fn flags(self) -> FsCapFlags {
        self.flags
    }

    /// Case-sensitivity policy of this mount.
    #[inline]
    #[must_use]
    pub const fn case_sensitivity(self) -> CaseSensitivity {
        self.case_sensitivity
    }

    /// Returns `true` when this mount is case-sensitive.
    #[inline]
    #[must_use]
    pub const fn is_case_sensitive(self) -> bool {
        matches!(self.case_sensitivity, CaseSensitivity::Sensitive)
    }

    /// Supports copy-on-write reflink (`clonefile` / `FICLONE` / `FSCTL_DUPLICATE_EXTENTS_TO_FILE`).
    #[inline]
    #[must_use]
    pub const fn supports_reflink_cow(self) -> bool {
        self.flags.contains(FsCapFlags::REFLINK_COW)
    }

    /// Supports in-kernel `copy_file_range`.
    #[inline]
    #[must_use]
    pub const fn supports_kernel_copy_range(self) -> bool {
        self.flags.contains(FsCapFlags::KERNEL_COPY_RANGE)
    }

    /// Supports sparse hole punching (`F_PUNCHHOLE` / `FALLOC_FL_PUNCH_HOLE` / `FSCTL_SET_ZERO_DATA`).
    #[inline]
    #[must_use]
    pub const fn supports_punch_hole(self) -> bool {
        self.flags.contains(FsCapFlags::PUNCH_HOLE)
    }

    /// Supports extent preallocation (`F_PREALLOCATE` / `fallocate` / `FileAllocationInfo`).
    #[inline]
    #[must_use]
    pub const fn supports_preallocate(self) -> bool {
        self.flags.contains(FsCapFlags::PREALLOCATE)
    }

    /// Supports ordered barrier sync (`F_BARRIERFSYNC` on APFS).
    #[inline]
    #[must_use]
    pub const fn supports_barrier_sync(self) -> bool {
        self.flags.contains(FsCapFlags::BARRIER_SYNC)
    }

    /// Supports atomic directory-entry swap (`RENAME_SWAP` / `RENAME_EXCHANGE`).
    #[inline]
    #[must_use]
    pub const fn supports_atomic_swap(self) -> bool {
        self.flags.contains(FsCapFlags::ATOMIC_SWAP)
    }

    /// Supports bulk attribute or typed directory scanning (`getattrlistbulk` / `getdents64+d_type`
    /// / `NtQueryDirectoryFile`).
    #[inline]
    #[must_use]
    pub const fn supports_bulk_dir_scan(self) -> bool {
        self.flags.contains(FsCapFlags::BULK_DIR_SCAN)
    }

    /// Supports uncached direct I/O (`F_NOCACHE` / `O_DIRECT` / `FILE_FLAG_NO_BUFFERING`).
    #[inline]
    #[must_use]
    pub const fn supports_direct_io(self) -> bool {
        self.flags.contains(FsCapFlags::DIRECT_IO)
    }

    /// Canonical read-only `mmap` page granularity for this filesystem.
    #[inline]
    #[must_use]
    const fn mmap_page_bytes(self) -> AlignBytes {
        let bs = self.block_size.bytes();
        let min_page = match self.kind {
            FsKind::Apfs => AlignBytes::PAGE_16K.bytes(),
            _ => AlignBytes::PAGE_4K.bytes(),
        };
        if bs > min_page {
            AlignBytes(bs)
        } else {
            AlignBytes(min_page)
        }
    }

    // ========================================================================
    // Optimization Planners (Zero Silent Fallbacks — Rules 3 & 73)
    // ========================================================================

    /// Plans how to copy `len` bytes on this filesystem under an explicit [`CopyPolicy`].
    ///
    /// - [`CopyPolicy::RequireReflinkCow`]: returns [`CopyPlan::ReflinkCow`] or fails loudly with
    ///   [`FsOptError::ReflinkUnsupported`]; never silently degrades to copying data bytes.
    /// - [`CopyPolicy::BestAvailable`]: selects `ReflinkCow` -> `KernelCopyRange` (bounded to
    ///   [`KERNEL_COPY_CHUNK_MAX`]) -> `BufferedCopy` (aligned power-of-two buffer).
    #[inline]
    pub const fn plan_copy(
        self,
        len: FileLen,
        policy: CopyPolicy,
    ) -> Result<CopyPlan, FsOptError> {
        if self.supports_reflink_cow() {
            return Ok(CopyPlan::ReflinkCow);
        }
        match policy {
            CopyPolicy::RequireReflinkCow => {
                Err(FsOptError::ReflinkUnsupported { kind: self.kind })
            }
            CopyPolicy::BestAvailable => {
                let bs = self.block_size.bytes();
                let bs_u64 = self.block_size.bytes_u64();
                if self.supports_kernel_copy_range() {
                    let max_chunk = if bs > KERNEL_COPY_CHUNK_MAX {
                        bs
                    } else {
                        KERNEL_COPY_CHUNK_MAX
                    };
                    let max_chunk_u64 = u32_to_u64(max_chunk);
                    let chunk_bytes = if len.is_zero() {
                        bs
                    } else if len.as_u64() >= max_chunk_u64 {
                        max_chunk
                    } else {
                        match align_up_u64(len.as_u64(), bs_u64) {
                            Some(aligned) if aligned <= max_chunk_u64 => {
                                match u64_to_u32_checked(aligned) {
                                    Some(v) => v,
                                    None => max_chunk,
                                }
                            }
                            _ => max_chunk,
                        }
                    };
                    Ok(CopyPlan::KernelCopyRange { chunk_bytes })
                } else {
                    let target_buf = if len.as_u64() <= u32_to_u64(BUFFERED_COPY_BUF_MIN) {
                        BUFFERED_COPY_BUF_MIN
                    } else if len.as_u64() <= u32_to_u64(BUFFERED_COPY_BUF_MID) {
                        BUFFERED_COPY_BUF_MID
                    } else {
                        BUFFERED_COPY_BUF_MAX
                    };
                    let buf_bytes = if bs > target_buf { bs } else { target_buf };
                    Ok(CopyPlan::BufferedCopy { buf_bytes })
                }
            }
        }
    }

    /// Plans how to read `len` bytes under [`ReadAccess`] (implementing Rule 51 cleanly).
    ///
    /// - [`ReadAccess::ImmutableRecord`]: payloads `< 64 KiB` use one `pread` into the task's
    ///   `Frame`; payloads `>= 64 KiB` use read-only `mmap` so the kernel page cache is the only
    ///   cache.
    /// - [`ReadAccess::LargePlainArray`]: non-empty arrays map read-only; 0-byte arrays use
    ///   `PreadIntoFrame` because POSIX `mmap(len = 0)` fails `EINVAL`.
    /// - [`ReadAccess::DirectBlockVol`]: requires uncached direct I/O; fails loudly with
    ///   [`FsOptError::DirectIoUnsupported`] on filesystems such as `tmpfs`.
    /// - [`ReadAccess::TaskFrameOnce`]: always reads into the caller's task frame without creating
    ///   a VMA.
    #[inline]
    pub const fn plan_read(
        self,
        len: FileLen,
        access: ReadAccess,
    ) -> Result<ReadPlan, FsOptError> {
        match access {
            ReadAccess::ImmutableRecord => {
                if len.as_u64() < MMAP_READ_THRESHOLD_BYTES {
                    Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
                } else {
                    Ok(ReadPlan::MmapReadOnly { page_bytes: self.mmap_page_bytes() })
                }
            }
            ReadAccess::LargePlainArray => {
                if len.is_zero() {
                    Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
                } else {
                    Ok(ReadPlan::MmapReadOnly { page_bytes: self.mmap_page_bytes() })
                }
            }
            ReadAccess::DirectBlockVol => {
                if !self.supports_direct_io() {
                    return Err(FsOptError::DirectIoUnsupported { kind: self.kind });
                }
                Ok(ReadPlan::DirectAligned {
                    align: self.dio_align,
                    sector_bytes: self.block_size,
                })
            }
            ReadAccess::TaskFrameOnce => {
                Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
            }
        }
    }

    /// Plans the two durability sync phases for a ping-pong CoW commit (`bstd::storage`).
    ///
    /// - Phase 1 (new CoW data/metadata pages before superblock flip): uses fast
    ///   [`SyncPlan::BarrierOrdered`] (`F_BARRIERFSYNC`) on APFS, [`SyncPlan::DataOnly`]
    ///   (`fdatasync`) on Linux extent filesystems, and [`SyncPlan::FullDurable`] elsewhere.
    /// - Phase 2 (alternating superblock flip): **always** [`SyncPlan::FullDurable`] so the
    ///   committed generation survives power loss on every filesystem.
    #[inline]
    #[must_use]
    pub const fn plan_cow_commit_sync(self) -> CowCommitSyncPlan {
        let phase1_data_pages = if self.supports_barrier_sync() {
            SyncPlan::BarrierOrdered
        } else {
            match self.kind {
                FsKind::Ext4 | FsKind::Xfs | FsKind::Btrfs | FsKind::Zfs => SyncPlan::DataOnly,
                FsKind::Apfs | FsKind::Tmpfs | FsKind::Ntfs | FsKind::Refs | FsKind::Unknown => {
                    SyncPlan::FullDurable
                }
            }
        };
        CowCommitSyncPlan {
            phase1_data_pages,
            phase2_superblock: SyncPlan::FullDurable,
        }
    }

    /// Plans sparse hole punching for `range` under an explicit [`TrimPolicy`].
    ///
    /// Never punches partial sectors:
    /// - [`TrimPolicy::AlignInward`]: aligns `offset` UP and `offset + len` DOWN to
    ///   [`FsCaps::block_size`], guaranteeing `aligned_offset >= offset`,
    ///   `aligned_offset + aligned_len <= offset + len`, and both are exact multiples of
    ///   `block_size`. Returns `Ok(TrimPlan::Unsupported)` when the filesystem does not support
    ///   hole punching or no complete block fits inside `range`. Fails loudly with
    ///   [`FsOptError::LengthOverflow`] if `offset + len` overflows `u64`.
    /// - [`TrimPolicy::RequireExactBlockAligned`]: fails loudly with
    ///   [`FsOptError::PunchHoleUnsupported`] if hole punching is unsupported, or
    ///   [`FsOptError::UnalignedTrim`] if `range` is empty or not strictly block-aligned.
    #[inline]
    pub const fn plan_trim(
        self,
        range: ByteRange,
        policy: TrimPolicy,
    ) -> Result<TrimPlan, FsOptError> {
        let Some(end) = range.checked_end() else {
            return Err(FsOptError::LengthOverflow {
                offset: range.offset,
                len: range.len,
            });
        };
        if !self.supports_punch_hole() {
            return match policy {
                TrimPolicy::AlignInward => Ok(TrimPlan::Unsupported),
                TrimPolicy::RequireExactBlockAligned => {
                    Err(FsOptError::PunchHoleUnsupported { kind: self.kind })
                }
            };
        }

        let bs = self.block_size.bytes_u64();
        match policy {
            TrimPolicy::RequireExactBlockAligned => {
                if range.len.is_zero()
                    || !range.offset.is_block_aligned(self.block_size)
                    || !range.len.is_block_aligned(self.block_size)
                {
                    return Err(FsOptError::UnalignedTrim {
                        offset: range.offset,
                        len: range.len,
                        block_size: self.block_size,
                    });
                }
                Ok(TrimPlan::PunchHole {
                    aligned_offset: range.offset,
                    aligned_len: range.len,
                })
            }
            TrimPolicy::AlignInward => {
                let Some(aligned_start) = align_up_u64(range.offset.as_u64(), bs) else {
                    return Ok(TrimPlan::Unsupported);
                };
                let aligned_end = align_down_u64(end.as_u64(), bs);
                if aligned_end <= aligned_start {
                    return Ok(TrimPlan::Unsupported);
                }
                Ok(TrimPlan::PunchHole {
                    aligned_offset: FileOffset(aligned_start),
                    aligned_len: FileLen(aligned_end - aligned_start),
                })
            }
        }
    }

    /// Plans the fastest directory scanning mechanism supported by this filesystem.
    #[inline]
    #[must_use]
    pub const fn plan_dir_scan(self) -> DirScanPlan {
        if !self.supports_bulk_dir_scan() {
            return DirScanPlan::BasicReadDir;
        }
        match self.kind {
            FsKind::Apfs | FsKind::Ntfs | FsKind::Refs => {
                DirScanPlan::BulkAttr { batch_bytes: BULK_ATTR_BATCH_BYTES }
            }
            FsKind::Ext4 | FsKind::Xfs | FsKind::Btrfs | FsKind::Zfs | FsKind::Tmpfs => {
                DirScanPlan::GetdentsTyped { buf_bytes: GETDENTS_BUF_BYTES }
            }
            FsKind::Unknown => DirScanPlan::BasicReadDir,
        }
    }

    /// Plans extent preallocation for `len` bytes under an explicit [`PreallocPolicy`].
    #[inline]
    pub const fn plan_prealloc(
        self,
        len: FileLen,
        policy: PreallocPolicy,
    ) -> Result<PreallocPlan, FsOptError> {
        if !self.supports_preallocate() {
            return match policy {
                PreallocPolicy::AlignUpToBlock => Ok(PreallocPlan::None),
                PreallocPolicy::RequireSupported => {
                    Err(FsOptError::PreallocUnsupported { kind: self.kind })
                }
            };
        }
        if len.is_zero() {
            return Ok(PreallocPlan::None);
        }
        let bs = self.block_size.bytes_u64();
        match align_up_u64(len.as_u64(), bs) {
            Some(aligned_len) => Ok(PreallocPlan::ExtentPrealloc {
                aligned_len: FileLen(aligned_len),
            }),
            None => Err(FsOptError::LengthOverflow {
                offset: FileOffset::ZERO,
                len,
            }),
        }
    }

    /// Plans and validates a direct-I/O byte range against [`FsCaps::dio_align`].
    ///
    /// - Always refuses filesystems without direct-I/O support (`FsOptError::DirectIoUnsupported`).
    /// - [`DirectIoPolicy::RequireExactAligned`]: fails loudly with
    ///   [`FsOptError::UnalignedDirectIo`] if `range` is empty or unaligned.
    /// - [`DirectIoPolicy::AlignOutwardCover`]: expands `[offset, offset + len)` outward to the
    ///   minimal `dio_align`-aligned covering range (never overflows `u64`), returning an error if
    ///   `range` is empty or alignment overflows `u64`.
    #[inline]
    pub const fn plan_direct_io(
        self,
        range: ByteRange,
        policy: DirectIoPolicy,
    ) -> Result<DioRange, FsOptError> {
        if !self.supports_direct_io() {
            return Err(FsOptError::DirectIoUnsupported { kind: self.kind });
        }
        let Some(end) = range.checked_end() else {
            return Err(FsOptError::LengthOverflow {
                offset: range.offset,
                len: range.len,
            });
        };
        if range.len.is_zero() {
            return Err(FsOptError::UnalignedDirectIo {
                offset: range.offset,
                len: range.len,
                align: self.dio_align,
            });
        }
        let align_u64 = self.dio_align.bytes_u64();
        match policy {
            DirectIoPolicy::RequireExactAligned => {
                if !range.offset.is_aligned_to(self.dio_align)
                    || !range.len.is_aligned_to(self.dio_align)
                {
                    return Err(FsOptError::UnalignedDirectIo {
                        offset: range.offset,
                        len: range.len,
                        align: self.dio_align,
                    });
                }
                Ok(DioRange {
                    offset: range.offset,
                    len: range.len,
                    buf_align: self.dio_align,
                    sector_bytes: self.block_size,
                })
            }
            DirectIoPolicy::AlignOutwardCover => {
                let aligned_start = align_down_u64(range.offset.as_u64(), align_u64);
                let Some(aligned_end) = align_up_u64(end.as_u64(), align_u64) else {
                    return Err(FsOptError::LengthOverflow {
                        offset: range.offset,
                        len: range.len,
                    });
                };
                Ok(DioRange {
                    offset: FileOffset(aligned_start),
                    len: FileLen(aligned_end - aligned_start),
                    buf_align: self.dio_align,
                    sector_bytes: self.block_size,
                })
            }
        }
    }
}

// ============================================================================
// Explicit Policy Enums & Plan Outputs (Zero Bare Bools)
// ============================================================================

/// Explicit copy policy passed to [`FsCaps::plan_copy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum CopyPolicy {
    /// Require zero-copy CoW extent sharing; fail loudly with [`FsOptError::ReflinkUnsupported`]
    /// if the filesystem cannot clone extents.
    RequireReflinkCow,
    /// Select the fastest copy strategy supported by the probed mount capabilities.
    BestAvailable,
}

/// Planned file copy execution strategy produced by [`FsCaps::plan_copy`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum CopyPlan {
    /// O(1) metadata extent clone (`clonefile` / `FICLONE` / `FSCTL_DUPLICATE_EXTENTS_TO_FILE`).
    ReflinkCow,
    /// In-kernel `copy_file_range` loop with bounded chunk size (`<= KERNEL_COPY_CHUNK_MAX`).
    KernelCopyRange { chunk_bytes: u32 },
    /// Userspace read/write loop using a block-aligned scratch buffer of `buf_bytes`.
    BufferedCopy { buf_bytes: u32 },
}

/// Explicit read workload classification passed to [`FsCaps::plan_read`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum ReadAccess {
    /// Immutable store record (Rule 51): `pread` into task frame below 64 KiB, `mmap` read-only at
    /// or above 64 KiB.
    ImmutableRecord,
    /// Large immutable plain array intended for zero-copy read-only `mmap` (falls back only for
    /// 0-byte files because POSIX `mmap(len = 0)` is `EINVAL`).
    LargePlainArray,
    /// Streaming uncached `BlockVol` platter read requiring aligned direct I/O (`O_DIRECT` /
    /// `F_NOCACHE` / `FILE_FLAG_NO_BUFFERING`).
    DirectBlockVol,
    /// Short-lived read into the asking task's `Frame` without installing a page-table VMA.
    TaskFrameOnce,
}

/// Planned file read strategy produced by [`FsCaps::plan_read`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum ReadPlan {
    /// One `pread` into a buffer aligned to `align` inside the asking task's `Frame`.
    PreadIntoFrame { align: AlignBytes },
    /// Read-only `mmap` using the kernel page cache as the only cache (Rule 51).
    MmapReadOnly { page_bytes: AlignBytes },
    /// Aligned uncached direct I/O (`O_DIRECT` / `F_NOCACHE` / `FILE_FLAG_NO_BUFFERING`).
    DirectAligned { align: AlignBytes, sector_bytes: BlockSize },
}

/// Durability sync mechanism selected by [`FsCaps::plan_cow_commit_sync`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum SyncPlan {
    /// Ordered barrier without flushing the drive's volatile cache (`F_BARRIERFSYNC` on APFS).
    BarrierOrdered,
    /// Full durability barrier to non-volatile media (`F_FULLFSYNC` / `fsync` /
    /// `FlushFileBuffers`).
    FullDurable,
    /// Data-only durability (`fdatasync` on Linux).
    DataOnly,
}

/// Alias matching explicit sync mode terminology.
pub type SyncMode = SyncPlan;

/// Two-phase CoW commit durability plan produced by [`FsCaps::plan_cow_commit_sync`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct CowCommitSyncPlan {
    /// Ordering barrier after writing new CoW data/metadata pages, before the superblock flip.
    pub phase1_data_pages: SyncPlan,
    /// Full durability barrier after writing the alternating ping-pong superblock.
    pub phase2_superblock: SyncPlan,
}

/// Explicit hole-punch alignment policy passed to [`FsCaps::plan_trim`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum TrimPolicy {
    /// Align the requested interval strictly inward to whole filesystem blocks so no partial
    /// sector is ever punched.
    AlignInward,
    /// Refuse any non-block-aligned, zero-length, or unsupported request loudly with
    /// [`FsOptError`].
    RequireExactBlockAligned,
}

/// Planned sparse hole-punch action produced by [`FsCaps::plan_trim`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum TrimPlan {
    /// Deallocate `[aligned_offset, aligned_offset + aligned_len)`, strictly aligned to
    /// [`FsCaps::block_size`].
    PunchHole {
        aligned_offset: FileOffset,
        aligned_len: FileLen,
    },
    /// Filesystem lacks hole punching or the inward-aligned range contains no full block.
    Unsupported,
}

/// Planned directory scanning strategy produced by [`FsCaps::plan_dir_scan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum DirScanPlan {
    /// Batched name + attribute retrieval (`getattrlistbulk` on APFS, `NtQueryDirectoryFile` on
    /// NTFS/ReFS).
    BulkAttr { batch_bytes: u32 },
    /// Batched directory entry scan returning `d_type` (`getdents64` on Linux).
    GetdentsTyped { buf_bytes: u32 },
    /// Portable per-entry directory iteration without bulk attribute hints.
    BasicReadDir,
}

/// Explicit extent preallocation policy passed to [`FsCaps::plan_prealloc`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum PreallocPolicy {
    /// Align requested length up to a block multiple when supported, or return
    /// [`PreallocPlan::None`] when unsupported or zero.
    AlignUpToBlock,
    /// Fail loudly with [`FsOptError::PreallocUnsupported`] when the filesystem does not support
    /// extent preallocation.
    RequireSupported,
}

/// Planned extent preallocation action produced by [`FsCaps::plan_prealloc`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum PreallocPlan {
    /// Preallocate `aligned_len` bytes (an exact non-zero multiple of [`FsCaps::block_size`]).
    ExtentPrealloc { aligned_len: FileLen },
    /// No preallocation performed (zero length or unsupported under [`PreallocPolicy::AlignUpToBlock`]).
    None,
}

/// Explicit direct-I/O range alignment policy passed to [`FsCaps::plan_direct_io`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum DirectIoPolicy {
    /// Require both `offset` and `len` to be exact multiples of [`FsCaps::dio_align`].
    RequireExactAligned,
    /// Expand `[offset, offset + len)` outward to the minimal `dio_align`-aligned covering span.
    AlignOutwardCover,
}

/// Verified direct-I/O range aligned to [`FsCaps::dio_align`] and [`FsCaps::block_size`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub struct DioRange {
    pub offset: FileOffset,
    pub len: FileLen,
    pub buf_align: AlignBytes,
    pub sector_bytes: BlockSize,
}

// ============================================================================
// Tests: All 8 Filesystems + 256-Seed Multi-FS Property/DST + Planted Controls
// ============================================================================

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use blaze_sim::{Broke, Config, Tape, Verdict, check, search};

    use super::*;

    const VALID_BLOCK_SIZES: [u32; 7] = [512, 1024, 2048, 4096, 8192, 16384, 65536];
    const ALL_MAGICS: [(u64, FsKind); 9] = [
        (MAGIC_APFS, FsKind::Apfs),
        (MAGIC_EXT4, FsKind::Ext4),
        (MAGIC_XFS, FsKind::Xfs),
        (MAGIC_BTRFS, FsKind::Btrfs),
        (MAGIC_ZFS, FsKind::Zfs),
        (MAGIC_TMPFS, FsKind::Tmpfs),
        (MAGIC_NTFS, FsKind::Ntfs),
        (MAGIC_REFS, FsKind::Refs),
        (0xDEAD_BEEF, FsKind::Unknown),
    ];

    /// Planted bugs proving the 256-seed multi-FS oracle catches real planner violations (Rule 53).
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum OptsPlant {
        None,
        /// Silently degrades `CopyPolicy::RequireReflinkCow` to `BufferedCopy` on non-reflink FS.
        SilentReflinkFallback,
        /// Rounds trim outward instead of inward, punching partial sectors outside `[offset, end)`.
        PartialSectorTrim,
        /// Weakens Phase-2 superblock sync to `BarrierOrdered` instead of `FullDurable`.
        WeakSuperblockSync,
        /// Silently downgrades `DirectBlockVol` to `PreadIntoFrame` on `tmpfs`.
        SilentDirectIoFallback,
    }

    #[test]
    fn from_statfs_magic_and_fstype_name_cover_all_eight_filesystems() {
        // Every canonical magic maps to the exact expected FsKind and capability profile.
        let cases: [(u64, &[u8], FsKind); 8] = [
            (MAGIC_APFS, b"apfs\0\0\0\0", FsKind::Apfs),
            (MAGIC_EXT4, b"ext4", FsKind::Ext4),
            (MAGIC_XFS, b"XFS\0", FsKind::Xfs),
            (MAGIC_BTRFS, b"btrfs", FsKind::Btrfs),
            (MAGIC_ZFS, b"zfs", FsKind::Zfs),
            (MAGIC_TMPFS, b"tmpfs", FsKind::Tmpfs),
            (MAGIC_NTFS, b"NTFS\0", FsKind::Ntfs),
            (MAGIC_REFS, b"ReFS\0", FsKind::Refs),
        ];

        for &(magic, name, expected_kind) in &cases {
            let from_magic = FsCaps::from_statfs_magic(magic, 4096);
            let from_name = FsCaps::from_fstype_name(name, 4096);
            let canonical = FsCaps::for_kind(expected_kind);

            assert_eq!(from_magic, canonical, "magic profile matches canonical for {expected_kind:?}");
            assert_eq!(from_name, canonical, "fstype name profile matches canonical for {expected_kind:?}");
            assert_eq!(from_magic.kind(), expected_kind);
            assert_eq!(from_magic.block_size_bytes(), 4096);
            assert_eq!(from_magic.dio_align_bytes(), 4096);
            assert_eq!(from_magic.max_name_bytes(), DEFAULT_MAX_NAME_BYTES);
        }

        // Alternate Linux NTFS3 magic & lowercase APFS/ReFS tags.
        assert_eq!(FsCaps::from_statfs_magic(MAGIC_NTFS3, 4096).kind(), FsKind::Ntfs);
        assert_eq!(FsCaps::from_statfs_magic(MAGIC_APFS_LOWER, 16384).kind(), FsKind::Apfs);
        assert_eq!(FsCaps::from_statfs_magic(MAGIC_APFS_LOWER, 16384).block_size_bytes(), 16384);
        assert_eq!(FsCaps::from_statfs_magic(MAGIC_REFS_UPPER, 4096).kind(), FsKind::Refs);

        // Unknown magic yields conservative zero-capability profile.
        let unknown = FsCaps::from_statfs_magic(0x1234_5678, 0);
        assert_eq!(unknown.kind(), FsKind::Unknown);
        assert_eq!(unknown.block_size_bytes(), 4096);
        assert_eq!(unknown.flags(), FsCapFlags::NONE);
        assert!(!unknown.supports_reflink_cow());
        assert!(!unknown.supports_kernel_copy_range());
        assert!(!unknown.supports_punch_hole());
        assert!(!unknown.supports_preallocate());
        assert!(!unknown.supports_barrier_sync());
        assert!(!unknown.supports_atomic_swap());
        assert!(!unknown.supports_bulk_dir_scan());
        assert!(!unknown.supports_direct_io());

        // Specific canonical capability assertions across all 8 filesystems.
        let apfs = FsCaps::for_kind(FsKind::Apfs);
        assert!(apfs.supports_reflink_cow());
        assert!(!apfs.supports_kernel_copy_range());
        assert!(apfs.supports_punch_hole());
        assert!(apfs.supports_preallocate());
        assert!(apfs.supports_barrier_sync());
        assert!(apfs.supports_atomic_swap());
        assert!(apfs.supports_bulk_dir_scan());
        assert!(apfs.supports_direct_io());
        assert_eq!(apfs.case_sensitivity(), CaseSensitivity::Insensitive);
        assert_eq!(
            apfs.with_case_sensitivity(CaseSensitivity::Sensitive).case_sensitivity(),
            CaseSensitivity::Sensitive
        );

        let ext4 = FsCaps::for_kind(FsKind::Ext4);
        assert!(!ext4.supports_reflink_cow());
        assert!(ext4.supports_kernel_copy_range());
        assert!(!ext4.supports_barrier_sync());
        assert!(ext4.is_case_sensitive());

        let tmpfs = FsCaps::for_kind(FsKind::Tmpfs);
        assert!(!tmpfs.supports_reflink_cow());
        assert!(!tmpfs.supports_direct_io());
        assert!(tmpfs.supports_punch_hole());

        let zfs = FsCaps::for_kind(FsKind::Zfs);
        assert!(zfs.supports_reflink_cow());
        assert!(!zfs.supports_preallocate());

        let ntfs = FsCaps::for_kind(FsKind::Ntfs);
        assert!(!ntfs.supports_reflink_cow());
        assert!(ntfs.supports_punch_hole());
        assert!(ntfs.supports_direct_io());

        let refs = FsCaps::for_kind(FsKind::Refs);
        assert!(refs.supports_reflink_cow());
        assert!(refs.supports_punch_hole());
        assert!(refs.supports_direct_io());
    }

    #[test]
    fn planners_enforce_exact_policies_and_refuse_unsupported_loudly() {
        let apfs = FsCaps::for_kind(FsKind::Apfs);
        let ext4 = FsCaps::for_kind(FsKind::Ext4);
        let tmpfs = FsCaps::for_kind(FsKind::Tmpfs);
        let zfs = FsCaps::for_kind(FsKind::Zfs);
        let ntfs = FsCaps::for_kind(FsKind::Ntfs);
        let refs = FsCaps::for_kind(FsKind::Refs);
        let unknown = FsCaps::for_kind(FsKind::Unknown);

        // Copy planner: RequireReflinkCow NEVER degrades silently.
        assert_eq!(
            apfs.plan_copy(FileLen(1024), CopyPolicy::RequireReflinkCow),
            Ok(CopyPlan::ReflinkCow)
        );
        assert_eq!(
            refs.plan_copy(FileLen(1024), CopyPolicy::RequireReflinkCow),
            Ok(CopyPlan::ReflinkCow)
        );
        assert_eq!(
            ext4.plan_copy(FileLen(1024), CopyPolicy::RequireReflinkCow),
            Err(FsOptError::ReflinkUnsupported { kind: FsKind::Ext4 })
        );
        assert_eq!(
            ntfs.plan_copy(FileLen(1024), CopyPolicy::RequireReflinkCow),
            Err(FsOptError::ReflinkUnsupported { kind: FsKind::Ntfs })
        );
        assert_eq!(
            ext4.plan_copy(FileLen(100_000), CopyPolicy::BestAvailable),
            Ok(CopyPlan::KernelCopyRange { chunk_bytes: 102_400 })
        );
        assert_eq!(
            ntfs.plan_copy(FileLen(500_000), CopyPolicy::BestAvailable),
            Ok(CopyPlan::BufferedCopy { buf_bytes: BUFFERED_COPY_BUF_MAX })
        );

        // Read planner (Rule 51): small -> pread into frame; >=64 KiB -> mmap read-only;
        // DirectBlockVol -> DirectAligned or loud error on tmpfs/Unknown.
        assert_eq!(
            apfs.plan_read(FileLen(4096), ReadAccess::ImmutableRecord),
            Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
        );
        assert_eq!(
            apfs.plan_read(FileLen(MMAP_READ_THRESHOLD_BYTES), ReadAccess::ImmutableRecord),
            Ok(ReadPlan::MmapReadOnly { page_bytes: AlignBytes::PAGE_16K })
        );
        assert_eq!(
            ext4.plan_read(FileLen(MMAP_READ_THRESHOLD_BYTES), ReadAccess::ImmutableRecord),
            Ok(ReadPlan::MmapReadOnly { page_bytes: AlignBytes::PAGE_4K })
        );
        assert_eq!(
            apfs.plan_read(FileLen(0), ReadAccess::LargePlainArray),
            Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
        );
        assert_eq!(
            apfs.plan_read(FileLen(4096), ReadAccess::DirectBlockVol),
            Ok(ReadPlan::DirectAligned {
                align: AlignBytes::PAGE_4K,
                sector_bytes: BlockSize::DEFAULT_4K,
            })
        );
        assert_eq!(
            tmpfs.plan_read(FileLen(4096), ReadAccess::DirectBlockVol),
            Err(FsOptError::DirectIoUnsupported { kind: FsKind::Tmpfs })
        );
        assert_eq!(
            unknown.plan_read(FileLen(4096), ReadAccess::DirectBlockVol),
            Err(FsOptError::DirectIoUnsupported { kind: FsKind::Unknown })
        );

        // CoW commit sync planner: APFS uses fast F_BARRIERFSYNC for Phase-1 + FullDurable Phase-2.
        assert_eq!(
            apfs.plan_cow_commit_sync(),
            CowCommitSyncPlan {
                phase1_data_pages: SyncPlan::BarrierOrdered,
                phase2_superblock: SyncPlan::FullDurable,
            }
        );
        assert_eq!(
            ext4.plan_cow_commit_sync(),
            CowCommitSyncPlan {
                phase1_data_pages: SyncPlan::DataOnly,
                phase2_superblock: SyncPlan::FullDurable,
            }
        );
        assert_eq!(
            ntfs.plan_cow_commit_sync(),
            CowCommitSyncPlan {
                phase1_data_pages: SyncPlan::FullDurable,
                phase2_superblock: SyncPlan::FullDurable,
            }
        );

        // Trim planner: inward alignment vs strict exact refusal.
        let unaligned = ByteRange { offset: FileOffset(100), len: FileLen(10_000) };
        assert_eq!(
            apfs.plan_trim(unaligned, TrimPolicy::AlignInward),
            Ok(TrimPlan::PunchHole {
                aligned_offset: FileOffset(4096),
                aligned_len: FileLen(4096),
            })
        );
        assert_eq!(
            apfs.plan_trim(unaligned, TrimPolicy::RequireExactBlockAligned),
            Err(FsOptError::UnalignedTrim {
                offset: FileOffset(100),
                len: FileLen(10_000),
                block_size: BlockSize::DEFAULT_4K,
            })
        );
        let sub_block = ByteRange { offset: FileOffset(1000), len: FileLen(6000) };
        assert_eq!(
            apfs.plan_trim(sub_block, TrimPolicy::AlignInward),
            Ok(TrimPlan::Unsupported)
        );
        assert_eq!(
            unknown.plan_trim(
                ByteRange { offset: FileOffset(4096), len: FileLen(4096) },
                TrimPolicy::RequireExactBlockAligned,
            ),
            Err(FsOptError::PunchHoleUnsupported { kind: FsKind::Unknown })
        );

        // DirScan planner.
        assert_eq!(
            apfs.plan_dir_scan(),
            DirScanPlan::BulkAttr { batch_bytes: BULK_ATTR_BATCH_BYTES }
        );
        assert_eq!(
            ntfs.plan_dir_scan(),
            DirScanPlan::BulkAttr { batch_bytes: BULK_ATTR_BATCH_BYTES }
        );
        assert_eq!(
            ext4.plan_dir_scan(),
            DirScanPlan::GetdentsTyped { buf_bytes: GETDENTS_BUF_BYTES }
        );
        assert_eq!(unknown.plan_dir_scan(), DirScanPlan::BasicReadDir);

        // Prealloc planner.
        assert_eq!(
            apfs.plan_prealloc(FileLen(5000), PreallocPolicy::AlignUpToBlock),
            Ok(PreallocPlan::ExtentPrealloc { aligned_len: FileLen(8192) })
        );
        assert_eq!(
            zfs.plan_prealloc(FileLen(5000), PreallocPolicy::AlignUpToBlock),
            Ok(PreallocPlan::None)
        );
        assert_eq!(
            zfs.plan_prealloc(FileLen(5000), PreallocPolicy::RequireSupported),
            Err(FsOptError::PreallocUnsupported { kind: FsKind::Zfs })
        );

        // Direct-IO alignment planner.
        assert_eq!(
            apfs.plan_direct_io(
                ByteRange { offset: FileOffset(100), len: FileLen(5000) },
                DirectIoPolicy::RequireExactAligned,
            ),
            Err(FsOptError::UnalignedDirectIo {
                offset: FileOffset(100),
                len: FileLen(5000),
                align: AlignBytes::PAGE_4K,
            })
        );
        assert_eq!(
            apfs.plan_direct_io(
                ByteRange { offset: FileOffset(100), len: FileLen(5000) },
                DirectIoPolicy::AlignOutwardCover,
            ),
            Ok(DioRange {
                offset: FileOffset(0),
                len: FileLen(8192),
                buf_align: AlignBytes::PAGE_4K,
                sector_bytes: BlockSize::DEFAULT_4K,
            })
        );
        assert_eq!(
            tmpfs.plan_direct_io(
                ByteRange { offset: FileOffset(0), len: FileLen(4096) },
                DirectIoPolicy::AlignOutwardCover,
            ),
            Err(FsOptError::DirectIoUnsupported { kind: FsKind::Tmpfs })
        );

        // Proof-type validation refuses invalid block sizes & alignments.
        assert_eq!(BlockSize::try_new(0), Err(FsOptError::InvalidBlockSize { block_size: 0 }));
        assert_eq!(BlockSize::try_new(256), Err(FsOptError::InvalidBlockSize { block_size: 256 }));
        assert_eq!(
            BlockSize::try_new(3000),
            Err(FsOptError::InvalidBlockSize { block_size: 3000 })
        );
        assert_eq!(AlignBytes::try_new(0), Err(FsOptError::InvalidAlignment { align: 0 }));
        assert_eq!(AlignBytes::try_new(12), Err(FsOptError::InvalidAlignment { align: 12 }));
        assert_eq!(
            FsCaps::try_new(FsCapsOpts {
                kind: FsKind::Ext4,
                block_size: BlockSize::SECTOR_512,
                dio_align: AlignBytes::PAGE_4K,
                max_name_bytes: 255,
                flags: FsCapFlags::DIRECT_IO,
                case_sensitivity: CaseSensitivity::Sensitive,
            }),
            Err(FsOptError::InvalidDioAlign {
                dio_align: AlignBytes::PAGE_4K,
                block_size: BlockSize::SECTOR_512,
            })
        );
    }

    fn verify_multi_fs_case(tape: &Tape, plant: OptsPlant) -> Result<(), &'static str> {
        let &(magic, expected_kind) = tape.pick(&ALL_MAGICS, "fs magic").expect("non-empty magics");
        let raw_bs = if tape.coin("weird block size") {
            u32::try_from(tape.int_in(0..=2_000_000, "raw block size")).unwrap_or(0)
        } else {
            *tape.pick(&VALID_BLOCK_SIZES, "block size").expect("non-empty block sizes")
        };

        let caps = FsCaps::from_statfs_magic(magic, raw_bs);
        if caps.kind() != expected_kind {
            return Err("FsCaps::from_statfs_magic returned wrong FsKind");
        }
        let bs = caps.block_size().bytes();
        let bs_u64 = caps.block_size().bytes_u64();
        let dio = caps.dio_align().bytes();
        let dio_u64 = caps.dio_align().bytes_u64();

        // Structural Rule-74 proof invariants on FsCaps.
        if !bs.is_power_of_two() || bs < MIN_BLOCK_SIZE || bs > MAX_BLOCK_SIZE {
            return Err("block_size violated power-of-two range invariant");
        }
        if !dio.is_power_of_two() || dio < MIN_BLOCK_SIZE || dio > bs || (bs % dio) != 0 {
            return Err("dio_align violated power-of-two / divides block_size invariant");
        }

        // Draw random offsets & lengths spanning 0, tiny, sub-block, multi-block, and near-overflow.
        let offset = if tape.coin("near u64 max offset") {
            u64::MAX - tape.int_in(0..=131_072, "tail delta")
        } else {
            tape.int_in(0..=4_194_304, "offset")
        };
        let len = if tape.coin("large len") {
            tape.int_in(0..=64 * 1024 * 1024, "large len bytes")
        } else {
            tape.int_in(0..=131_072, "len bytes")
        };
        let file_offset = FileOffset(offset);
        let file_len = FileLen(len);
        let range = ByteRange { offset: file_offset, len: file_len };

        // 1. CopyPlan invariants (require_cow NEVER degrades silently!).
        let cow_res = if plant == OptsPlant::SilentReflinkFallback && !caps.supports_reflink_cow() {
            Ok(CopyPlan::BufferedCopy { buf_bytes: BUFFERED_COPY_BUF_MIN })
        } else {
            caps.plan_copy(file_len, CopyPolicy::RequireReflinkCow)
        };
        if caps.supports_reflink_cow() {
            tape.reached("reflink supported");
            if cow_res != Ok(CopyPlan::ReflinkCow) {
                return Err("reflink FS must return ReflinkCow");
            }
        } else {
            tape.reached("reflink unsupported");
            if cow_res != Err(FsOptError::ReflinkUnsupported { kind: caps.kind() }) {
                return Err("non-reflink FS silently degraded RequireReflinkCow");
            }
        }

        match caps.plan_copy(file_len, CopyPolicy::BestAvailable) {
            Ok(CopyPlan::ReflinkCow) => {
                if !caps.supports_reflink_cow() {
                    return Err("BestAvailable planned ReflinkCow without capability");
                }
            }
            Ok(CopyPlan::KernelCopyRange { chunk_bytes }) => {
                if !caps.supports_kernel_copy_range() {
                    return Err("planned KernelCopyRange without capability");
                }
                if chunk_bytes == 0 || (chunk_bytes % bs) != 0 {
                    return Err("KernelCopyRange chunk_bytes not positive block multiple");
                }
                if chunk_bytes > KERNEL_COPY_CHUNK_MAX.max(bs) {
                    return Err("KernelCopyRange exceeded bounded chunk ceiling");
                }
            }
            Ok(CopyPlan::BufferedCopy { buf_bytes }) => {
                if !buf_bytes.is_power_of_two() || buf_bytes < bs {
                    return Err("BufferedCopy buf_bytes not power-of-two >= block_size");
                }
            }
            Err(_) => return Err("BestAvailable must never error"),
        }

        // 2. ReadPlan invariants (Rule 51 + loud DirectIoUnsupported).
        let imm_read = caps.plan_read(file_len, ReadAccess::ImmutableRecord);
        match imm_read {
            Ok(ReadPlan::PreadIntoFrame { align }) => {
                if len >= MMAP_READ_THRESHOLD_BYTES || !align.bytes().is_power_of_two() {
                    return Err("ImmutableRecord chose PreadIntoFrame above threshold or bad align");
                }
            }
            Ok(ReadPlan::MmapReadOnly { page_bytes }) => {
                if len < MMAP_READ_THRESHOLD_BYTES
                    || !page_bytes.bytes().is_power_of_two()
                    || page_bytes.bytes() < bs
                {
                    return Err("ImmutableRecord chose MmapReadOnly below threshold or bad page");
                }
            }
            _ => return Err("ImmutableRecord returned unexpected ReadPlan"),
        }

        let dio_read = if plant == OptsPlant::SilentDirectIoFallback && !caps.supports_direct_io() {
            Ok(ReadPlan::PreadIntoFrame { align: AlignBytes::CACHE_LINE })
        } else {
            caps.plan_read(file_len, ReadAccess::DirectBlockVol)
        };
        if caps.supports_direct_io() {
            match dio_read {
                Ok(ReadPlan::DirectAligned { align, sector_bytes }) => {
                    if align != caps.dio_align() || sector_bytes != caps.block_size() {
                        return Err("DirectAligned mismatch with FsCaps");
                    }
                }
                _ => return Err("direct_io FS did not plan DirectAligned"),
            }
        } else {
            tape.reached("direct_io unsupported");
            if dio_read != Err(FsOptError::DirectIoUnsupported { kind: caps.kind() }) {
                return Err("non-direct-io FS silently degraded DirectBlockVol");
            }
        }

        // 3. CowCommitSyncPlan invariants (Phase-2 is ALWAYS FullDurable; APFS Phase-1 is BarrierOrdered).
        let mut sync_plan = caps.plan_cow_commit_sync();
        if plant == OptsPlant::WeakSuperblockSync && caps.supports_barrier_sync() {
            sync_plan.phase2_superblock = SyncPlan::BarrierOrdered;
        }
        if sync_plan.phase2_superblock != SyncPlan::FullDurable {
            return Err("phase2_superblock weakened below FullDurable");
        }
        if caps.supports_barrier_sync() && sync_plan.phase1_data_pages != SyncPlan::BarrierOrdered {
            return Err("barrier_sync FS must select BarrierOrdered for phase1");
        }
        if !caps.supports_barrier_sync() && sync_plan.phase1_data_pages == SyncPlan::BarrierOrdered {
            return Err("non-barrier FS selected BarrierOrdered");
        }

        // 4. TrimPlan invariants (NEVER punch partial sectors!).
        let trim_inward = if plant == OptsPlant::PartialSectorTrim
            && caps.supports_punch_hole()
            && offset.checked_add(len).is_some()
            && len > 0
        {
            // Buggy outward rounding: can underflow below `offset`!
            let bad_start = align_down_u64(offset, bs_u64);
            Ok(TrimPlan::PunchHole {
                aligned_offset: FileOffset(bad_start),
                aligned_len: FileLen(bs_u64),
            })
        } else {
            caps.plan_trim(range, TrimPolicy::AlignInward)
        };

        match offset.checked_add(len) {
            None => {
                if trim_inward != Err(FsOptError::LengthOverflow { offset: file_offset, len: file_len }) {
                    return Err("overflowing trim range did not return LengthOverflow");
                }
            }
            Some(end) => match trim_inward {
                Ok(TrimPlan::PunchHole { aligned_offset, aligned_len }) => {
                    tape.reached("trim punch hole");
                    if !caps.supports_punch_hole() {
                        return Err("planned PunchHole without capability");
                    }
                    let ao = aligned_offset.as_u64();
                    let al = aligned_len.as_u64();
                    if al == 0 || (ao % bs_u64) != 0 || (al % bs_u64) != 0 {
                        return Err("PunchHole not strictly block-aligned and non-empty");
                    }
                    let Some(ae) = ao.checked_add(al) else {
                        return Err("PunchHole aligned_offset + aligned_len overflowed");
                    };
                    if ao < offset || ae > end {
                        return Err("PunchHole escaped [offset, offset + len): partial sector punched");
                    }
                    // Maximality check: neither one block earlier nor one block later fits inside [offset, end).
                    if ao >= offset.saturating_add(bs_u64) {
                        return Err("PunchHole was not maximal at start");
                    }
                    if end.saturating_sub(ae) >= bs_u64 {
                        return Err("PunchHole was not maximal at end");
                    }
                }
                Ok(TrimPlan::Unsupported) => {
                    if caps.supports_punch_hole() {
                        if let Some(first_aligned) = align_up_u64(offset, bs_u64) {
                            let last_aligned = align_down_u64(end, bs_u64);
                            if last_aligned > first_aligned {
                                return Err("returned Unsupported when a full aligned block existed");
                            }
                        }
                    }
                }
                Err(_) => return Err("valid AlignInward trim unexpectedly errored"),
            },
        }

        // Strict trim policy must refuse any unaligned / empty / unsupported input loudly.
        let trim_strict = caps.plan_trim(range, TrimPolicy::RequireExactBlockAligned);
        if offset.checked_add(len).is_some() {
            let exact_ok = caps.supports_punch_hole()
                && len > 0
                && (offset % bs_u64) == 0
                && (len % bs_u64) == 0;
            if exact_ok {
                if trim_strict
                    != Ok(TrimPlan::PunchHole {
                        aligned_offset: file_offset,
                        aligned_len: file_len,
                    })
                {
                    return Err("exact block-aligned trim failed");
                }
            } else if trim_strict.is_ok() {
                return Err("RequireExactBlockAligned accepted invalid/unaligned/unsupported range");
            }
        }

        // 5. DirScanPlan invariants.
        match caps.plan_dir_scan() {
            DirScanPlan::BulkAttr { batch_bytes } => {
                if !caps.supports_bulk_dir_scan() || !batch_bytes.is_power_of_two() {
                    return Err("BulkAttr without capability or non-pow2 batch");
                }
            }
            DirScanPlan::GetdentsTyped { buf_bytes } => {
                if !caps.supports_bulk_dir_scan() || !buf_bytes.is_power_of_two() {
                    return Err("GetdentsTyped without capability or non-pow2 buf");
                }
            }
            DirScanPlan::BasicReadDir => {
                if caps.supports_bulk_dir_scan() && caps.kind() != FsKind::Unknown {
                    return Err("BasicReadDir chosen despite bulk_dir_scan support");
                }
            }
        }

        // 6. PreallocPlan invariants.
        match caps.plan_prealloc(file_len, PreallocPolicy::AlignUpToBlock) {
            Ok(PreallocPlan::ExtentPrealloc { aligned_len }) => {
                let al = aligned_len.as_u64();
                if !caps.supports_preallocate() || al == 0 || (al % bs_u64) != 0 || al < len {
                    return Err("ExtentPrealloc violated alignment or capability invariant");
                }
                if al - len >= bs_u64 {
                    return Err("ExtentPrealloc over-allocated by >= 1 full block");
                }
            }
            Ok(PreallocPlan::None) => {
                if caps.supports_preallocate() && len > 0 && align_up_u64(len, bs_u64).is_some() {
                    return Err("PreallocPlan::None despite supported non-zero non-overflow len");
                }
            }
            Err(FsOptError::LengthOverflow { .. }) => {
                if align_up_u64(len, bs_u64).is_some() {
                    return Err("Prealloc reported overflow when align_up succeeded");
                }
            }
            Err(_) => return Err("unexpected error from AlignUpToBlock prealloc"),
        }

        // 7. Direct-IO alignment planner invariants.
        let dio_cover = caps.plan_direct_io(range, DirectIoPolicy::AlignOutwardCover);
        if !caps.supports_direct_io() {
            if dio_cover != Err(FsOptError::DirectIoUnsupported { kind: caps.kind() }) {
                return Err("plan_direct_io accepted unsupported FS");
            }
        } else if let Some(end) = offset.checked_add(len) {
            if len == 0 {
                if !matches!(dio_cover, Err(FsOptError::UnalignedDirectIo { .. })) {
                    return Err("plan_direct_io accepted zero-length range");
                }
            } else if let Some(expected_end) = align_up_u64(end, dio_u64) {
                match dio_cover {
                    Ok(dr) => {
                        let dr_start = dr.offset.as_u64();
                        let dr_len = dr.len.as_u64();
                        let dr_end = dr_start.checked_add(dr_len).ok_or("DioRange overflow")?;
                        if (dr_start % dio_u64) != 0 || (dr_len % dio_u64) != 0 {
                            return Err("DioRange not aligned to dio_align");
                        }
                        if dr_start > offset || dr_end < end || dr_end != expected_end {
                            return Err("DioRange did not minimally cover [offset, end)");
                        }
                    }
                    Err(_) => return Err("valid AlignOutwardCover direct IO failed"),
                }
            }
        }

        Ok(())
    }

    fn run_multi_fs_case(tape: &Tape, plant: OptsPlant) -> Result<(), Broke> {
        verify_multi_fs_case(tape, plant).map_err(|msg| Broke::Oracle(String::from(msg)))
    }

    /// The invariant: across 256 deterministic seeds of random filesystems, block sizes, offsets,
    /// and lengths, every planner upholds exact alignment, bounded chunk sizes, Rule-51 read
    /// selection, Phase-2 full durability, and zero silent fallbacks.
    #[test]
    fn multi_fs_256_seed_property_invariants() {
        check(
            Config::cases(256).must_reach(&[
                "reflink supported",
                "reflink unsupported",
                "direct_io unsupported",
                "trim punch hole",
            ]),
            |tape| run_multi_fs_case(tape, OptsPlant::None),
        );
    }

    fn assert_oracle_catches(plant: OptsPlant, expected_fragment: &str) {
        match search(Config::cases(256).shrink_runs(0), |tape| {
            run_multi_fs_case(tape, plant)
        }) {
            Verdict::Failed(failed) => {
                assert!(
                    failed.failure.text.contains(expected_fragment),
                    "expected oracle failure containing {expected_fragment:?}, got {:?}",
                    failed.failure.text
                );
            }
            other => panic!("expected oracle to catch planted bug, got {other:?}"),
        }
    }

    /// Planted-bug control: the 256-seed oracle catches silent `RequireReflinkCow` degradation.
    #[test]
    fn the_oracle_catches_silent_reflink_fallback() {
        assert_oracle_catches(
            OptsPlant::SilentReflinkFallback,
            "non-reflink FS silently degraded RequireReflinkCow",
        );
    }

    /// Planted-bug control: the 256-seed oracle catches partial-sector hole punching.
    #[test]
    fn the_oracle_catches_partial_sector_trim() {
        assert_oracle_catches(OptsPlant::PartialSectorTrim, "partial sector punched");
    }

    /// Planted-bug control: the 256-seed oracle catches weakened Phase-2 superblock sync.
    #[test]
    fn the_oracle_catches_weak_superblock_sync() {
        assert_oracle_catches(
            OptsPlant::WeakSuperblockSync,
            "phase2_superblock weakened below FullDurable",
        );
    }

    /// Planted-bug control: the 256-seed oracle catches silent `DirectBlockVol` fallback on `tmpfs`.
    #[test]
    fn the_oracle_catches_silent_direct_io_fallback() {
        assert_oracle_catches(
            OptsPlant::SilentDirectIoFallback,
            "non-direct-io FS silently degraded DirectBlockVol",
        );
    }
}
