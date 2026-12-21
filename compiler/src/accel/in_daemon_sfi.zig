//! Single-owner guest. Guard faults require host fault handling and loops
//! require an external watchdog. Only the requested heap prefix is reset.
const std = @import("std");
const builtin = @import("builtin");
pub const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const active = 65536;
const Mapping = []align(std.heap.page_size_min) u8;
const gate = 0xd63f0320;
const leave = 0xd61f0300;
pub const SfiVerifyError = error{ EmptyCode, ForbiddenInstruction, ForbiddenRegisterClobber, UnconfinedMemoryAccess, BranchOutOfBounds, UnsupportedOpcode, Fallthrough };

fn reserved(r: u5) bool {
    return r == 18 or r >= 24;
}
fn source(r: u5) bool {
    return !reserved(r) or r == 31;
}

pub fn checkSfiGuestCode(words: []const u32) SfiVerifyError!void {
    if (words.len == 0) return error.EmptyCode;
    for (words, 0..) |w, pc| {
        if (w == leave) continue;
        const jump = w & 0xfc000000 == 0x14000000;
        if (!jump and pc + 1 == words.len and w == gate) return error.Fallthrough;
        if (w == gate) continue;
        if (w & 0xff000000 == 0xd4000000 or w & 0xfe000000 == 0xd6000000) return error.ForbiddenInstruction;
        const rd: u5 = @truncate(w);
        const rn: u5 = @truncate(w >> 5);
        const rm: u5 = @truncate(w >> 16);
        const cb = w & 0x7e000000 == 0x34000000;
        if (jump or cb or w & 0xff000010 == 0x54000000) {
            if (cb and !source(rd)) return error.ForbiddenInstruction;
            const delta: i64 = if (jump) @as(i26, @bitCast(@as(u26, @truncate(w)))) else @as(i19, @bitCast(@as(u19, @truncate(w >> 5))));
            const target = @as(i64, @intCast(pc)) + delta;
            if (target < 0 or target >= words.len) return error.BranchOutOfBounds;
            if (jump) continue;
        } else if (w & 0x3b000000 == 0x38000000) {
            // Integer STR/LDR, UXTW, S=0. No writeback or scaling.
            if (w & 0x3fa0fc00 != 0x38204800 or rn != 26 or !source(rm)) return error.UnconfinedMemoryAccess;
            if (reserved(rd)) return error.ForbiddenRegisterClobber;
        } else {
            const sub_flags = w & 0x60000000 == 0x60000000;
            if (reserved(rd) and !(rd == 31 and sub_flags)) return error.ForbiddenRegisterClobber;
            if (w & 0x1f800000 == 0x11000000) {
                // ADD/SUB immediate interprets Rn=31 as SP.
                if (reserved(rn)) return error.ForbiddenInstruction;
            } else if (w & 0x1fe0fc00 == 0x0b000000 or w & 0x7fe0fc00 == 0x2a000000) {
                if (!source(rn) or !source(rm)) return error.ForbiddenInstruction;
            } else if (w & 0x7f800000 == 0x52800000 or w & 0x7f800000 == 0x72800000) {
                // MOVZ/MOVK. 32-bit forms have only two legal halfwords.
                if (rd == 31 or w & 0x80400000 == 0x00400000) return error.ForbiddenInstruction;
            } else return error.UnsupportedOpcode;
        }
        if (pc + 1 == words.len) return error.Fallthrough;
    }
}

pub const CapId = enum(u32) { write_stdout, clock_ns, exit_code };
const Context = extern struct {
    exiting: u64,
    base: [*]u8,
    allowed_caps: u32,
    used: usize,
    capture: [4096]u8,
};
const denied = std.math.maxInt(u64);
fn host(ctx: *Context, id: u64, offset: u64, length: u64) callconv(.c) u64 {
    if (id > 2 or ctx.allowed_caps & (@as(u32, 1) << @intCast(id)) == 0) return denied;
    switch (@as(CapId, @fromBackingInt(@intCast(id)))) {
        .write_stdout => {
            if (offset > active or length > active - offset or length > ctx.capture.len - ctx.used) return denied;
            @memcpy(ctx.capture[ctx.used..][0..length], ctx.base[offset..][0..length]);
            ctx.used += length;
            return length;
        },
        .clock_ns => {
            const hz = asm volatile ("mrs %[v], cntfrq_el0"
                : [v] "=r" (-> u64),
            );
            const ticks = asm volatile ("mrs %[v], cntvct_el0"
                : [v] "=r" (-> u64),
            );
            return ticks / hz *% 1000000000 +% ticks % hz * 1000000000 / hz;
        },
        .exit_code => {
            ctx.exiting = 1;
            return offset;
        },
    }
}

extern fn blaze_accel_sfi_enter(entry: usize, ctx: *Context, base: usize, callback: *const @TypeOf(host)) u64;
comptime {
    if (supported) asm (
        \\.text
        \\.p2align 2
        \\.globl _blaze_accel_sfi_enter
        \\_blaze_accel_sfi_enter:
        \\stp x19, x20, [sp, #-96]!
        \\stp x21, x22, [sp, #16]
        \\stp x23, x24, [sp, #32]
        \\stp x25, x26, [sp, #48]
        \\stp x27, x28, [sp, #64]
        \\stp x29, x30, [sp, #80]
        \\mov x30, x0
        \\mov x28, x1
        \\mov x26, x2
        \\mov x27, x3
        \\adrp x25, _blaze_accel_sfi_cap_gate@PAGE
        \\add x25, x25, _blaze_accel_sfi_cap_gate@PAGEOFF
        \\adrp x24, _blaze_accel_sfi_exit@PAGE
        \\add x24, x24, _blaze_accel_sfi_exit@PAGEOFF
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
        \\mov x23, xzr
        \\msr nzcv, xzr
        \\mov x29, xzr
        \\br x30
        \\_blaze_accel_sfi_cap_gate:
        \\stp x1, x2, [sp, #-160]!
        \\stp x3, x4, [sp, #16]
        \\stp x5, x6, [sp, #32]
        \\stp x7, x8, [sp, #48]
        \\stp x9, x10, [sp, #64]
        \\stp x11, x12, [sp, #80]
        \\stp x13, x14, [sp, #96]
        \\stp x15, x16, [sp, #112]
        \\stp x17, x30, [sp, #128]
        \\mrs x9, nzcv
        \\str x9, [sp, #144]
        \\mov x3, x2
        \\mov x2, x1
        \\mov x1, x0
        \\mov x0, x28
        \\blr x27
        \\ldr x9, [sp, #144]
        \\msr nzcv, x9
        \\ldr x9, [x28]
        \\cbnz x9, 1f
        \\ldp x3, x4, [sp, #16]
        \\ldp x5, x6, [sp, #32]
        \\ldp x7, x8, [sp, #48]
        \\ldp x9, x10, [sp, #64]
        \\ldp x11, x12, [sp, #80]
        \\ldp x13, x14, [sp, #96]
        \\ldp x15, x16, [sp, #112]
        \\ldp x17, x30, [sp, #128]
        \\ldp x1, x2, [sp], #160
        \\ret
        \\1:
        \\add sp, sp, #160
        \\_blaze_accel_sfi_exit:
        \\ldp x21, x22, [sp, #16]
        \\ldp x23, x24, [sp, #32]
        \\ldp x25, x26, [sp, #48]
        \\ldp x27, x28, [sp, #64]
        \\ldp x29, x30, [sp, #80]
        \\ldp x19, x20, [sp], #96
        \\ret
    );
}

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
pub const GuestHandle = struct {
    slab: Mapping,
    code: Mapping,
    ctx: Context,
    pub fn heap(self: *GuestHandle) []u8 {
        return self.slab[0..active];
    }
    pub fn deinit(self: *GuestHandle) void {
        if (!supported) return;
        std.posix.munmap(self.code);
        std.posix.munmap(self.slab);
        self.* = undefined;
    }
};

pub fn loadGuest(words: []const u32) !GuestHandle {
    if (!supported) return error.UnsupportedPlatform;
    var snapshot: [active / 4]u32 = undefined;
    if (words.len > snapshot.len) return error.CodeTooLarge;
    const image = snapshot[0..words.len];
    @memmove(image, words);
    try checkSfiGuestCode(image);
    const slab = try std.posix.mmap(null, (1 << 32) + active, .{}, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0);
    errdefer std.posix.munmap(slab);
    if (std.c.mprotect(@ptrCast(@alignCast(slab.ptr)), active, .{ .READ = true, .WRITE = true }) != 0) return error.GuestCommitFailed;
    const code = try std.posix.mmap(null, active, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
    const bytes = std.mem.sliceAsBytes(image);
    pthread_jit_write_protect_np(0);
    @memcpy(code[0..bytes.len], bytes);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(code.ptr, bytes.len);
    return .{ .slab = slab, .code = code, .ctx = .{ .base = slab.ptr, .used = 0, .allowed_caps = 0, .exiting = 0, .capture = undefined } };
}
pub const Result = struct { stdout: []const u8, value: u64, exit_code: i32 };
/// stdout is borrowed until the next invocation or deinit.
pub fn invoke(handle: *GuestHandle, caps: u32, reset_bytes: usize) !Result {
    if (!supported) return error.UnsupportedPlatform;
    if (reset_bytes > active) return error.ResetTooLarge;
    @memset(handle.heap()[0..reset_bytes], 0);
    const ctx = &handle.ctx;
    ctx.used = 0;
    ctx.exiting = 0;
    ctx.allowed_caps = caps;
    const value = blaze_accel_sfi_enter(@intFromPtr(handle.code.ptr), ctx, @intFromPtr(handle.slab.ptr), &host);
    return .{ .stdout = ctx.capture[0..ctx.used], .value = value, .exit_code = @bitCast(@as(u32, @truncate(value))) };
}
pub fn runOnce(words: []const u32, caps: u32) !i32 {
    var h = try loadGuest(words);
    defer h.deinit();
    return (try invoke(&h, caps, active)).exit_code;
}

pub const SfiAsmBuilder = struct {
    words: [256]u32 = undefined,
    len: usize = 0,
    fn emit(self: *@This(), w: u32) void {
        if (self.len < self.words.len) self.words[self.len] = w;
        self.len +|= 1;
    }
    pub fn slice(self: *const @This()) []const u32 {
        if (self.len > self.words.len) return &.{};
        return self.words[0..self.len];
    }
    pub fn mov(self: *@This(), reg: u5, val: u16) void {
        self.emit(0xd2800000 | (@as(u32, val) << 5) | reg);
    }
    pub fn storeByte(self: *@This(), src: u5, index: u5) void {
        self.emit(0x38204b40 | (@as(u32, index) << 16) | src);
    }
    pub fn loadByte(self: *@This(), dst: u5, index: u5) void {
        self.emit(0x38604b40 | (@as(u32, index) << 16) | dst);
    }
    pub fn cap(self: *@This(), id: CapId) void {
        self.mov(0, @intCast(@backingInt(id)));
        self.emit(gate);
    }
    pub fn exit(self: *@This()) void {
        self.emit(leave);
    }
};

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
extern "c" fn posix_spawn(pid: *c_int, path: [*:0]const u8, actions: ?*anyopaque, attr: ?*anyopaque, argv: [*]const ?[*:0]const u8, envp: [*]const ?[*:0]const u8) c_int;
extern "c" fn waitpid(pid: c_int, status: *c_int, options: c_int) c_int;
pub fn benchPosixSpawnTrue(iters: usize) !u64 {
    if (!supported) return error.UnsupportedPlatform;
    if (iters == 0) return error.EmptyBenchmark;
    const path = "/usr/bin/true";
    const argv = [_]?[*:0]const u8{ path, null };
    const start = clock_gettime_nsec_np(.UPTIME_RAW);
    for (0..iters) |_| {
        var pid: c_int = undefined;
        if (posix_spawn(&pid, path, null, null, &argv, argv[1..].ptr) != 0) return error.SpawnFailed;
        var status: c_int = undefined;
        while (true) {
            const rc = waitpid(pid, &status, 0);
            if (rc == pid) break;
            if (std.c.errno(rc) != .INTR) return error.WaitFailed;
        }
        if (status != 0) return error.ChildFailed;
    }
    return (clock_gettime_nsec_np(.UPTIME_RAW) - start) / iters;
}
