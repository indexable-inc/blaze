//! Single-owner JIT. Guard faults require a daemon fault handler. Fuel is
//! cooperative. This filter does not prove termination or register secrecy.
const std = @import("std");
const builtin = @import("builtin");
const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const size = 64 * 1024;
const SLAB_SIZE = 4 * 1024 * 1024 * 1024 + size;
const Mapping = []align(std.heap.page_size_min) u8;
const hostcall = 0xd63f0320;
const exit = 0xd61f0300;
const exhausted = 0xd61f02e0;
pub const SfiVerifyError = error{ EmptyCode, ForbiddenInstruction, ForbiddenRegisterClobber, UnconfinedMemoryAccess, BranchOutOfBounds, UnsupportedOpcode };

fn isReservedReg(r: u5) bool {
    // BR x23 makes this pointer just as privileged as x24.
    return r == 18 or r >= 23;
}
fn checkTarget(pc: usize, count: usize, delta: i32) SfiVerifyError!void {
    const target = @as(i64, @intCast(pc)) + delta;
    if (target < 0 or target >= count) return error.BranchOutOfBounds;
}

/// SfiAArch64_v1_Strict
pub fn verifySfiStrict(words: []const u32) SfiVerifyError!void {
    if (words.len == 0) return error.EmptyCode;
    for (words, 0..) |w, pc| {
        if (w & 0xff000000 == 0xd4000000) return error.ForbiddenInstruction;
        const rd: u5 = @truncate(w);
        const rn: u5 = @truncate(w >> 5);
        const op = w & 0x7f800000;
        const shifted = w & 0x7f200000;
        const mem = w & 0xffe0fc00;
        const wide = w & 0xbfe0fc00;
        if (w == exit or w == exhausted) continue;
        if (w & 0xfc000000 == 0x14000000) {
            const offset: i26 = @truncate(@as(i32, @bitCast(w)));
            try checkTarget(pc, words.len, offset);
            continue;
        }
        if (w == 0xd503245f or w == 0xd503201f or w == hostcall) {
            // BTI c, NOP, or the sole returning gate.
        } else if (op == 0x52800000 or op == 0x72800000) {
            if (isReservedReg(rd)) return error.ForbiddenRegisterClobber;
            if (w & 0x80400000 == 0x00400000) return error.UnsupportedOpcode;
        } else if (w & 0x1f800000 == 0x11000000) {
            if (w & 0xffc003ff != 0xf100037b and (isReservedReg(rd) or rn == 31)) return error.ForbiddenRegisterClobber;
        } else if (shifted == 0x0b000000 or shifted == 0x4b000000 or shifted == 0x0a000000 or shifted == 0x2a000000 or shifted == 0x4a000000) {
            if (isReservedReg(rd)) return error.ForbiddenRegisterClobber;
            if (w & 0x80008000 == 0x8000 or w & 0x01c00000 == 0x01c00000) return error.UnsupportedOpcode;
        } else if (w & 0x0a000000 == 0x08000000) {
            if (rn != 26 or (mem != 0x38604800 and mem != 0x38204800 and wide != 0xb8604800 and wide != 0xb8204800)) return error.UnconfinedMemoryAccess;
            if (w & 0x00400000 != 0 and isReservedReg(rd)) return error.ForbiddenRegisterClobber;
        } else if (w & 0x7e000000 == 0x34000000 or w & 0xff000010 == 0x54000000) {
            const offset: i19 = @truncate(@as(i32, @bitCast(w)) >> 5);
            try checkTarget(pc, words.len, offset);
        } else return error.UnsupportedOpcode;
        // No fallthrough or hostcall return into a previous image.
        if (pc + 1 == words.len) return error.BranchOutOfBounds;
    }
}

/// Saturate instead of overwriting earlier output.
pub const RingBuf = struct {
    const Storage = [4096]u8;
    buf: *Storage,
    cursor: *usize,
    pub fn slice(self: RingBuf) []const u8 {
        return self.buf[0..self.cursor.*];
    }
    fn write(self: RingBuf, bytes: []const u8) i64 {
        const tail = self.buf[self.cursor.*..];
        const n = @min(tail.len, bytes.len);
        @memcpy(tail[0..n], bytes[0..n]);
        self.cursor.* += n;
        return @intCast(n);
    }
};
pub const SfiHostCtx = extern struct {
    saved_host_regs: [16]u64 = undefined,
    guest_base: [*]u8,
    committed_len: usize,
    host_write_fn: *const fn (*SfiHostCtx, u64, u64, u64) callconv(.c) i64 = hostWrite,
    fuel_exhausted: u32 = 0,
    stdout_buf: RingBuf.Storage = undefined,
    stdout_len: usize = 0,
    stderr_buf: RingBuf.Storage = undefined,
    stderr_len: usize = 0,
    fn out(self: *SfiHostCtx) RingBuf {
        return .{ .buf = &self.stdout_buf, .cursor = &self.stdout_len };
    }
    fn err(self: *SfiHostCtx) RingBuf {
        return .{ .buf = &self.stderr_buf, .cursor = &self.stderr_len };
    }
};
pub fn hostWrite(ctx: *SfiHostCtx, fd: u64, ptr_off: u64, len: u64) callconv(.c) i64 {
    if (ptr_off > ctx.committed_len or len > ctx.committed_len - ptr_off) return -14;
    const stream = switch (fd) {
        1 => ctx.out(),
        2 => ctx.err(),
        else => return -9,
    };
    return stream.write(ctx.guest_base[ptr_off..][0..len]);
}

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern fn blaze_sfi_enter(entry: usize, ctx: *SfiHostCtx, base: usize, fuel: u64) u64;

comptime {
    if (supported) {
        if (@offsetOf(SfiHostCtx, "saved_host_regs") != 0 or @offsetOf(SfiHostCtx, "host_write_fn") != 144 or @offsetOf(SfiHostCtx, "fuel_exhausted") != 152) @compileError("SFI trampoline ABI mismatch");
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_sfi_enter
            \\_blaze_sfi_enter:
            \\stp x19, x20, [x1, #0]
            \\stp x21, x22, [x1, #16]
            \\stp x23, x24, [x1, #32]
            \\stp x25, x26, [x1, #48]
            \\stp x27, x28, [x1, #64]
            \\stp x29, x30, [x1, #80]
            \\mov x9, sp
            \\str x9, [x1, #96]
            \\mov x30, x0
            \\mov x28, x1
            \\mov x26, x2
            \\mov x27, x3
            \\adrp x25, _blaze_sfi_hostcall_gate@PAGE
            \\add x25, x25, _blaze_sfi_hostcall_gate@PAGEOFF
            \\adrp x24, _blaze_sfi_exit_trampoline@PAGE
            \\add x24, x24, _blaze_sfi_exit_trampoline@PAGEOFF
            \\adrp x23, _blaze_sfi_oof_trampoline@PAGE
            \\add x23, x23, _blaze_sfi_oof_trampoline@PAGEOFF
            \\mov x0, xzr
            \\mov x1, xzr
            \\mov x2, xzr
            \\mov x3, xzr
            \\mov x4, xzr
            \\mov x5, xzr
            \\mov x6, xzr
            \\mov x7, xzr
            \\mov x8, xzr
            \\mov x9, xzr
            \\mov x10, xzr
            \\mov x11, xzr
            \\mov x12, xzr
            \\mov x13, xzr
            \\mov x14, xzr
            \\mov x15, xzr
            \\mov x16, xzr
            \\mov x17, xzr
            \\mov x19, xzr
            \\mov x20, xzr
            \\mov x21, xzr
            \\mov x22, xzr
            \\mov x29, xzr
            \\br x30
            \\_blaze_sfi_hostcall_gate:
            \\sub sp, sp, #128
            \\stp x1, x2, [sp, #0]
            \\stp x3, x4, [sp, #16]
            \\stp x5, x6, [sp, #32]
            \\stp x7, x8, [sp, #48]
            \\stp x9, x10, [sp, #64]
            \\stp x11, x12, [sp, #80]
            \\stp x13, x14, [sp, #96]
            \\stp x15, x30, [sp, #112]
            \\mov x3, x2
            \\mov x2, x1
            \\mov x1, x0
            \\mov x0, x28
            \\ldr x16, [x28, #144]
            \\blr x16
            \\ldp x1, x2, [sp, #0]
            \\ldp x3, x4, [sp, #16]
            \\ldp x5, x6, [sp, #32]
            \\ldp x7, x8, [sp, #48]
            \\ldp x9, x10, [sp, #64]
            \\ldp x11, x12, [sp, #80]
            \\ldp x13, x14, [sp, #96]
            \\ldp x15, x30, [sp, #112]
            \\add sp, sp, #128
            \\mov x16, xzr
            \\mov x17, xzr
            \\ret
            \\_blaze_sfi_oof_trampoline:
            \\mov w9, #1
            \\str w9, [x28, #152]
            \\mov x0, xzr
            \\_blaze_sfi_exit_trampoline:
            \\mov x16, x28
            \\ldr x9, [x16, #96]
            \\mov sp, x9
            \\ldp x19, x20, [x16, #0]
            \\ldp x21, x22, [x16, #16]
            \\ldp x23, x24, [x16, #32]
            \\ldp x25, x26, [x16, #48]
            \\ldp x27, x28, [x16, #64]
            \\ldp x29, x30, [x16, #80]
            \\ret
        );
    }
}

pub const ExecResult = struct {
    exit_code: u64,
    stdout: []const u8,
    stderr: []const u8,
    fuel_exhausted: bool,
};
pub const SfiEngine = struct {
    slab: Mapping,
    code: Mapping,
    ctx: SfiHostCtx,
    staging: [size / 4]u32 = undefined,

    pub fn init() !SfiEngine {
        if (!supported) return error.UnsupportedPlatform;
        const slab = try std.posix.mmap(null, SLAB_SIZE, .{}, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0);
        errdefer std.posix.munmap(slab);
        if (std.c.mprotect(@ptrCast(@alignCast(slab.ptr)), size, .{ .READ = true, .WRITE = true }) != 0) return error.GuestCommitFailed;
        const code = try std.posix.mmap(null, size, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        return .{ .slab = slab, .code = code, .ctx = .{ .guest_base = slab.ptr, .committed_len = size } };
    }
    pub fn deinit(self: *SfiEngine) void {
        std.posix.munmap(self.code);
        std.posix.munmap(self.slab);
        self.* = undefined;
    }

    /// Output borrows the engine until its next execution or deinit.
    pub fn execute(self: *SfiEngine, words: []const u32, fuel: u64) !ExecResult {
        if (!supported) return error.UnsupportedPlatform;
        if (words.len > self.staging.len) return error.CodeTooLarge;
        // Snapshot once so publication uses exactly the bytes we checked.
        const image = self.staging[0..words.len];
        @memmove(image, words);
        try verifySfiStrict(image);
        const bytes = std.mem.sliceAsBytes(image);
        const dest = self.code[0..bytes.len];
        pthread_jit_write_protect_np(0);
        @memcpy(dest, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dest.ptr, dest.len);
        @memset(self.slab[0..size], 0);
        self.ctx.stdout_len = 0;
        self.ctx.stderr_len = 0;
        self.ctx.fuel_exhausted = 0;
        const result = blaze_sfi_enter(@intFromPtr(dest.ptr), &self.ctx, @intFromPtr(self.slab.ptr), fuel);
        return .{ .exit_code = result, .stdout = self.ctx.out().slice(), .stderr = self.ctx.err().slice(), .fuel_exhausted = self.ctx.fuel_exhausted != 0 };
    }
};

pub const SfiBuilder = struct {
    storage: []u32,
    len: usize = 0,
    pub fn words(self: *const SfiBuilder) []const u32 {
        return self.storage[0..self.len];
    }
    pub fn emit(self: *SfiBuilder, w: u32) !void {
        if (self.len >= self.storage.len) return error.CodeTooLarge;
        self.storage[self.len] = w;
        self.len += 1;
    }
    pub fn movz(self: *SfiBuilder, rd: u5, value: u16) !void {
        try self.emit(0xd2800000 | (@as(u32, value) << 5) | rd);
    }
    pub fn storeByte(self: *SfiBuilder, index: u16, value: u8) !void {
        try self.movz(4, index);
        try self.movz(5, value);
        try self.emit(0x38204800 | (4 << 16) | (26 << 5) | 5);
    }
};

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

test "in-daemon SFI write and fuel exit" {
    if (!supported) return error.SkipZigTest;
    var engine = try SfiEngine.init();
    defer engine.deinit();
    var storage: [128]u32 = undefined;
    var b = SfiBuilder{ .storage = &storage };
    const msg = "hello from in-daemon SFI\n";
    try b.emit(0xd503245f);
    try b.emit(0xf100077b); // subs x27, x27, #1
    try b.emit(0x54000042); // b.hs +8
    try b.emit(exhausted);
    for (msg, 0..) |byte, i| try b.storeByte(@intCast(i), byte);
    try b.movz(0, 1);
    try b.movz(1, 0);
    try b.movz(2, msg.len);
    try b.emit(hostcall);
    try b.movz(0, 42);
    try b.emit(exit);
    const empty = try engine.execute(b.words(), 0);
    try std.testing.expect(empty.fuel_exhausted and empty.exit_code == 0 and empty.stdout.len == 0);
    const start = clock_gettime_nsec_np(.UPTIME_RAW);
    const result = try engine.execute(b.words(), 1);
    const ns = clock_gettime_nsec_np(.UPTIME_RAW) - start;
    std.debug.print("warm SFI execution {d:.3} µs\n", .{@as(f64, @floatFromInt(ns)) / 1000.0});
    try std.testing.expectEqual(@as(u64, 42), result.exit_code);
    try std.testing.expectEqualStrings(msg, result.stdout);
    try std.testing.expect(!result.fuel_exhausted and result.stderr.len == 0);
    try std.testing.expect(ns < 100_000);
}

test "reject before mapping executable memory" {
    const reject = std.testing.expectError;
    try reject(error.EmptyCode, verifySfiStrict(&.{}));
    try reject(error.ForbiddenInstruction, verifySfiStrict(&.{0xd4000001}));
    for ([_]u32{ 18, 23, 24, 25, 26, 27, 28, 29, 30, 31 }) |r| try reject(error.ForbiddenRegisterClobber, verifySfiStrict(&.{0xd2800020 | r}));
    try reject(error.UnconfinedMemoryAccess, verifySfiStrict(&.{0xf9400020}));
    try reject(error.BranchOutOfBounds, verifySfiStrict(&.{0x17ffffff}));
    try reject(error.BranchOutOfBounds, verifySfiStrict(&.{hostcall}));
    try reject(error.UnsupportedOpcode, verifySfiStrict(&.{0xd65f03c0}));
}

test "bounded stderr and overflow-safe guest range" {
    var bytes: [4097]u8 = @splat('a');
    var ctx = SfiHostCtx{ .guest_base = &bytes, .committed_len = bytes.len };
    try std.testing.expect(hostWrite(&ctx, 2, 0, bytes.len) == 4096);
    try std.testing.expect(hostWrite(&ctx, 2, 0, 1) == 0);
    try std.testing.expect(hostWrite(&ctx, 1, 1, std.math.maxInt(u64)) == -14);
    try std.testing.expect(hostWrite(&ctx, 1, bytes.len, 0) == 0);
    try std.testing.expectEqualStrings(bytes[0..4096], ctx.err().slice());
}
