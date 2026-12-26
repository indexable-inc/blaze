//! x86-64 SSE2 vector registers and clobbers for `vector_homes`.
//!
//! xmm0..xmm3 are volatile scratch registers on both SysV and Win64: every vector
//! operation may write them. xmm4..xmm15 are allocatable; Win64 preserves xmm6..xmm15.
const ssa = @import("../../ir/ssa/mod.zig");
const Bank = @import("../vector_homes.zig").Bank;

/// Volatile registers first (`xmm4`, `xmm5`), then Win64 callee-saved (`xmm6..xmm15`).
pub const order = [_]u5{ 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

pub fn savedSysv(_: u5) bool {
    return false;
}

pub fn savedWin64(r: u5) bool {
    return r >= 6 and r < 16;
}

/// What an instruction clobbers among `order`. Calls clobber all 16 XMM registers;
/// every inline SSE2 vector op and `memchr` uses only scratch `xmm0..xmm3`.
pub fn taken(op: ssa.Op, _: u32) u32 {
    return switch (op) {
        .call, .call_indirect, .syscall, .thread_addr => 0xffff,
        else => 0,
    };
}

pub const sysv: Bank = .{ .order = &order, .saved = savedSysv, .taken = taken };
pub const win64: Bank = .{ .order = &order, .saved = savedWin64, .taken = taken };
