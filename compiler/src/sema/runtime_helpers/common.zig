pub const typeck = @import("../typeck.zig");
pub const std = @import("std");
pub const Allocator = std.mem.Allocator;
pub const ssa = @import("../../ir/ssa.zig");

pub const FnId = ssa.FnId;
pub const SsaBuilder = ssa.SsaBuilder;

/// Darwin ARM64 `SYS_mmap` = 197 (`PROT_READ|PROT_WRITE = 3`, `MAP_PRIVATE|MAP_ANON = 0x1002`).
pub const DARWIN_SYS_MMAP: u32 = 197;
pub const DARWIN_SYS_MUNMAP: u32 = 73;
pub const DARWIN_SYS_EXIT: u32 = 1;
pub const PROT_RW: u64 = 3;
pub const MAP_PRIVATE_ANON: u64 = 0x1002;

/// User-space 4 MiB bump-slab allocator layout inside `__DATA,__bss` (`globals`):
///   offset 32: bump_cur  (u64)
///   offset 40: bump_end  (u64)
/// Small/medium allocations (`<= 64 KiB`) are 16-byte-aligned bump allocations out of
/// OS-zeroed 4 MiB anonymous slabs (zero syscalls on fast path, zero UAF on shallow copies).
/// Large allocations (`> 64 KiB`) use direct anonymous `SYS_mmap` with a 16-byte header
/// `[p - 16] = total_bytes`, `[p - 8] = ALLOC_MAGIC` and `SYS_munmap` on free.
pub const ALLOC_BUMP_CUR_OFF: u32 = 32;
pub const ALLOC_BUMP_END_OFF: u32 = 40;
pub const ALLOC_TLS_GET_FN_OFF: u32 = 48;
pub const ALLOC_TLS_SET_FN_OFF: u32 = 56;
pub const ALLOC_TLS_KEY_OFF: u32 = 64;
pub const LOCAL_KEY_OFF: u32 = 72;
pub const MPSC_INIT_LOCK_OFF: u32 = 80;
pub const ONCE_LOCK_OFF: u32 = 88;
pub const ONCE_OWNER_OFF: u32 = 96;
pub const CATCH_TOP_OFF: u32 = 112;
pub const PANICKING_OFF: u32 = 120;
pub const ALLOC_MAX_SMALL: u64 = 65536;
pub const ALLOC_SLAB_BYTES: u64 = 4 * 1024 * 1024;
pub const ALLOC_HEADER_BYTES: u64 = 16;
pub const ALLOC_MAGIC: u64 = 0x424C_5A41_4C4C_4F43; // "BLZALLOC"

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
