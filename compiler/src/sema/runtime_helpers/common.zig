pub const typeck = @import("../typeck.zig");
pub const std = @import("std");
pub const Allocator = std.mem.Allocator;
pub const ssa = @import("../../ir/ssa/mod.zig");

pub const FnId = ssa.FnId;
pub const SsaBuilder = ssa.SsaBuilder;

/// Darwin ARM64 `SYS_mmap` = 197 (`PROT_READ|PROT_WRITE = 3`, `MAP_PRIVATE|MAP_ANON = 0x1002`).
pub const DARWIN_SYS_MMAP: u32 = 197;
pub const DARWIN_SYS_MUNMAP: u32 = 73;
pub const DARWIN_SYS_EXIT: u32 = 1;
pub const PROT_RW: u64 = 3;
pub const MAP_PRIVATE_ANON: u64 = 0x1002;

// Offsets 32 and 40 remain reserved for the old bump pointers.
pub const ALLOC_TLS_GET_FN_OFF: u32 = 48;
pub const ALLOC_TLS_SET_FN_OFF: u32 = 56;
pub const ALLOC_TLS_KEY_OFF: u32 = 64;
pub const LOCAL_KEY_OFF: u32 = 72;
pub const MPSC_INIT_LOCK_OFF: u32 = 80;
pub const ONCE_LOCK_OFF: u32 = 88;
pub const ONCE_OWNER_OFF: u32 = 96;
pub const CATCH_TOP_OFF: u32 = 112;
pub const PANICKING_OFF: u32 = 120;

// Each 64-byte global class holds a free list head (+0) and spinlock (+8).
// Keep both single-thread bump pointers beyond the entire class table so
// global address patches reserve enough space even after dead code removal.
pub const ALLOC_NUM_CLASSES: u64 = 13;
pub const ALLOC_GLOBAL_CLASSES_OFF: u32 = 128;
pub const ALLOC_BUMP_CUR_OFF: u32 = 960;
pub const ALLOC_BUMP_END_OFF: u32 = 968;
pub const ALLOC_SLAB_BYTES: u64 = 1024 * 1024;
// TLS starts with bump_cur and bump_end, then a (head, count) pair per class.
pub const ALLOC_TLS_BYTES: u64 = 4096;

// Class c holds 16 << c payload bytes, excluding the header and padding.
pub const ALLOC_HEADER_BYTES: u64 = 16;
pub const ALLOC_MAX_SMALL: u64 = 65536;
pub const ALLOC_MAGIC: u64 = 0x424C_5A41_4C4C_4F43; // "BLZALLOC"
pub const ALLOC_FREED_MAGIC: u64 = 0x424C_5A46_5245_4544; // "BLZFREED"

pub const DARWIN_SYS_READ = 3;
pub const DARWIN_SYS_WRITE = 4;
pub const DARWIN_SYS_OPEN = 5;
pub const DARWIN_SYS_CLOSE = 6;
pub const DARWIN_SYS_IOCTL = 54;
pub const DARWIN_SYS_STAT64 = 338;
pub const DARWIN_SYS_FSTAT64 = 339;
pub const DARWIN_SYS_LSTAT64 = 340;
pub const DARWIN_SYS_FCNTL = 92;
pub const DARWIN_SYS_GETDIRENTRIES64 = 344;

pub const ValueId = ssa.ValueId;

pub fn enter(b: *SsaBuilder, block: ssa.BlockId) !void {
    b.switchToBlock(block);
    try b.sealBlock(block);
}
