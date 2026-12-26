//! x86-64 SSE2/AVX2/AVX-512 vector registers and clobbers for `vector_homes`.
//!
//! xmm0..xmm3 are volatile scratch registers on both SysV and Win64: every vector
//! operation may write them. xmm4..xmm15 are allocatable on baseline/AVX2; with
//! AVX-512F + AVX-512VL, xmm16..xmm31 are also allocatable and are caller-saved
//! on both SysV and Win64 (zero prologue saves on Win64).
const ssa = @import("../../ir/ssa/mod.zig");
const Bank = @import("../vector_homes.zig").Bank;

/// Volatile registers first (`xmm4`, `xmm5`), then Win64 callee-saved (`xmm6..xmm15`).
pub const order = [_]u5{ 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

/// SysV AVX-512 order: compact VEX `4..15` first, then EVEX `16..31`.
pub const order_avx512_sysv = [_]u5{
    4,  5,  6,  7,  8,  9,  10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31,
};

/// Win64 AVX-512 order: all 18 caller-saved registers (`4`, `5`, `16..31`) before callee-saved `6..15`.
pub const order_avx512_win64 = [_]u5{
    4,  5,  16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 6,  7,  8,  9,  10, 11,
    12, 13, 14, 15,
};

pub fn savedSysv(_: u5) bool {
    return false;
}

pub fn savedWin64(r: u5) bool {
    return r >= 6 and r < 16;
}

/// What an instruction clobbers among `order`. Calls clobber all 32 vector registers;
/// every inline vector op and `memchr` uses only scratch `xmm0..xmm3`.
pub fn taken(op: ssa.Op, _: u32) u32 {
    return switch (op) {
        .call, .call_indirect, .syscall, .thread_addr => 0xffff_ffff,
        else => 0,
    };
}

pub const sysv: Bank = .{ .order = &order, .saved = savedSysv, .taken = taken };
pub const win64: Bank = .{ .order = &order, .saved = savedWin64, .taken = taken };
pub const sysv_avx512: Bank = .{ .order = &order_avx512_sysv, .saved = savedSysv, .taken = taken };
pub const win64_avx512: Bank = .{ .order = &order_avx512_win64, .saved = savedWin64, .taken = taken };
