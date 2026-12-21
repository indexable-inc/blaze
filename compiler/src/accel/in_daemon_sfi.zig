//! Single-owner guest. Guard faults require host fault handling and loops
//! require an external watchdog. Only the requested heap prefix is reset.
const std = @import("std");
const builtin = @import("builtin");
pub const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const active = 65536;
const Mapping = []align(std.heap.page_size_min) u8;
const encoding = @import("inproc_sfi_exec.zig");
const gate = encoding.gate;
const leave = encoding.leave;
pub const SfiVerifyError = error{ ReservedGate, EmptyCode, ForbiddenInstruction, ForbiddenRegisterClobber, UnconfinedMemoryAccess, BranchOutOfBounds, UnsupportedOpcode, Fallthrough };

const exhausted = 0xd61f02e0;
const trap = 0xd4200000;
const Policy = enum { capabilities, fuel, batch };

fn reserved(comptime policy: Policy, r: u5) bool {
    return r == 18 or r >= (if (policy == .capabilities) @as(u5, 24) else 23);
}
fn source(r: u5) bool {
    return !reserved(.capabilities, r) or r == 31;
}

// The capability ABI allows x23 as scratch. Fuel and batch reserve it
// for the timeout gate. Only generated batch thunks may access that gate.
pub fn verify(comptime policy: Policy, words: []const u32) SfiVerifyError!void {
    if (policy == .batch) return @import("guest/verify.zig").verify(words, words.len, false);
    if (words.len == 0) return error.EmptyCode;
    const caps = policy == .capabilities;
    for (words, 0..) |w, pc| {
        if (w == leave or (policy == .fuel and w == exhausted)) continue;
        const debit = w & 0xffc003ff == 0xf100037b;
        const jump = w & 0xfc000000 == 0x14000000;
        const rd: u5 = @truncate(w);
        const rn: u5 = @truncate(w >> 5);
        const rm: u5 = @truncate(w >> 16);
        const cb = w & 0x7e000000 == 0x34000000;
        const shifted = w & 0x7f200000;
        if (w == gate or (!caps and (w == 0xd503245f or w == 0xd503201f))) {
            // Returning call, BTI or NOP.
        } else if (w & 0xff000000 == 0xd4000000 or (caps and w & 0xfe000000 == 0xd6000000)) {
            return error.ForbiddenInstruction;
        } else if (jump or cb or w & 0xff000010 == 0x54000000) {
            if (caps and cb and !source(rd)) return error.ForbiddenInstruction;
            const delta: i64 = if (jump) @as(i26, @bitCast(@as(u26, @truncate(w)))) else @as(i19, @bitCast(@as(u19, @truncate(w >> 5))));
            const target = @as(i64, @intCast(pc)) + delta;
            if (target < 0 or target >= words.len) return error.BranchOutOfBounds;
            if (jump) continue;
        } else if (w & 0x7f800000 == 0x52800000 or w & 0x7f800000 == 0x72800000) {
            if (reserved(policy, rd) and !(caps and rd == 31 and w & 0x60000000 == 0x60000000)) return error.ForbiddenRegisterClobber;
            if (rd == 31 or w & 0x80400000 == 0x00400000) return if (caps) error.ForbiddenInstruction else error.UnsupportedOpcode;
        } else if (caps) {
            if (w & 0x3b000000 == 0x38000000) {
                if (w & 0x3fa0fc00 != 0x38204800 or rn != 26 or !source(rm)) return error.UnconfinedMemoryAccess;
                if (reserved(policy, rd)) return error.ForbiddenRegisterClobber;
            } else {
                const sub_flags = w & 0x60000000 == 0x60000000;
                if (reserved(policy, rd) and !(rd == 31 and sub_flags)) return error.ForbiddenRegisterClobber;
                if (w & 0x1f800000 == 0x11000000) {
                    if (reserved(policy, rn)) return error.ForbiddenInstruction;
                } else if (w & 0x1fe0fc00 == 0x0b000000 or w & 0x7fe0fc00 == 0x2a000000) {
                    if (!source(rn) or !source(rm)) return error.ForbiddenInstruction;
                } else return error.UnsupportedOpcode;
            }
        } else if (w & 0x1f800000 == 0x11000000) {
            if (!debit and (reserved(policy, rd) or rn == 31)) return error.ForbiddenRegisterClobber;
        } else if (shifted == 0x0b000000 or shifted == 0x4b000000 or shifted == 0x0a000000 or shifted == 0x2a000000 or shifted == 0x4a000000) {
            if (reserved(policy, rd)) return error.ForbiddenRegisterClobber;
            if (w & 0x80008000 == 0x8000 or w & 0x01c00000 == 0x01c00000) return error.UnsupportedOpcode;
        } else if (w & 0x0a000000 == 0x08000000) {
            const mem = w & 0xffe0fc00;
            const wide = w & 0xbfe0fc00;
            if (rn != 26 or (mem != 0x38604800 and mem != 0x38204800 and wide != 0xb8604800 and wide != 0xb8204800)) return error.UnconfinedMemoryAccess;
            if (w & 0x00400000 != 0 and reserved(policy, rd)) return error.ForbiddenRegisterClobber;
        } else return error.UnsupportedOpcode;
        if (pc + 1 == words.len) return if (caps) error.Fallthrough else error.BranchOutOfBounds;
    }
}

/// Saturate instead of overwriting earlier output.
const RingBuf = struct {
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
    exiting: u64 = 0,
    fuel_exhausted: u64 = 0,
    strict: u64 = 1,
    allowed_caps: u32 = 0,
    guest_base: [*]u8,
    committed_len: usize,
    allocator: ?*@import("guest/heap.zig").Heap = null,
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
fn hostWrite(ctx: *SfiHostCtx, fd: u64, ptr_off: u64, len: u64) callconv(.c) i64 {
    if (ptr_off > ctx.committed_len or len > ctx.committed_len - ptr_off) return -14;
    const stream = switch (fd) {
        1 => ctx.out(),
        2 => ctx.err(),
        else => return -9,
    };
    return stream.write(ctx.guest_base[ptr_off..][0..len]);
}

const denied = std.math.maxInt(u64);
export fn blaze_sfi_host(ctx: *SfiHostCtx, id: u64, offset: u64, length: u64) callconv(.c) u64 {
    if (!supported) return denied;
    if (ctx.strict == 2) {
        if (ctx.allocator) |heap| if (heap.invoke(offset, id, length)) |value| return value;
        ctx.exiting = 1;
        return denied;
    }
    if (ctx.strict != 0) return @bitCast(hostWrite(ctx, id, offset, length));
    if (id > 2 or ctx.allowed_caps & (@as(u32, 1) << @intCast(id)) == 0) return denied;
    switch (@as(encoding.CapId, @fromBackingInt(@intCast(id)))) {
        .write_stdout => {
            // Capability writes are atomic. The fd ABI allows short writes.
            if (length > ctx.stdout_buf.len - ctx.stdout_len) return denied;
            const n = hostWrite(ctx, 1, offset, length);
            return if (n < 0) denied else @intCast(n);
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

extern fn blaze_sfi_enter(entry: usize, ctx: *SfiHostCtx, base: usize, fuel: u64) u64;
comptime {
    if (@offsetOf(SfiHostCtx, "exiting") != 0 or @offsetOf(SfiHostCtx, "fuel_exhausted") != 8 or @offsetOf(SfiHostCtx, "strict") != 16) @compileError("SFI trampoline ABI mismatch");
    if (supported) asm (
        \\.text
        \\.p2align 2
        \\.globl _blaze_sfi_enter
        \\_blaze_sfi_enter:
        \\stp x19, x20, [sp, #-160]!
        \\stp x21, x22, [sp, #16]
        \\stp x23, x24, [sp, #32]
        \\stp x25, x26, [sp, #48]
        \\stp x27, x28, [sp, #64]
        \\stp x29, x30, [sp, #80]
        \\stp d8, d9, [sp, #96]
        \\stp d10, d11, [sp, #112]
        \\stp d12, d13, [sp, #128]
        \\stp d14, d15, [sp, #144]
        \\movi v0.16b, #0
        \\movi v1.16b, #0
        \\movi v2.16b, #0
        \\movi v3.16b, #0
        \\movi v4.16b, #0
        \\movi v5.16b, #0
        \\movi v6.16b, #0
        \\movi v7.16b, #0
        \\movi v8.16b, #0
        \\movi v9.16b, #0
        \\movi v10.16b, #0
        \\movi v11.16b, #0
        \\movi v12.16b, #0
        \\movi v13.16b, #0
        \\movi v14.16b, #0
        \\movi v15.16b, #0
        \\movi v16.16b, #0
        \\movi v17.16b, #0
        \\movi v18.16b, #0
        \\movi v19.16b, #0
        \\movi v20.16b, #0
        \\movi v21.16b, #0
        \\movi v22.16b, #0
        \\movi v23.16b, #0
        \\movi v24.16b, #0
        \\movi v25.16b, #0
        \\movi v26.16b, #0
        \\movi v27.16b, #0
        \\movi v28.16b, #0
        \\movi v29.16b, #0
        \\movi v30.16b, #0
        \\movi v31.16b, #0
        \\mov x30, x0
        \\mov x28, x1
        \\mov x26, x2
        \\mov x27, x3
        \\adrp x25, _blaze_sfi_cap_gate@PAGE
        \\add x25, x25, _blaze_sfi_cap_gate@PAGEOFF
        \\adrp x24, _blaze_sfi_exit@PAGE
        \\add x24, x24, _blaze_sfi_exit@PAGEOFF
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
        \\ldr x23, [x28, #16]
        \\cbz x23, 2f
        \\adrp x23, _blaze_sfi_timeout@PAGE
        \\add x23, x23, _blaze_sfi_timeout@PAGEOFF
        \\2:
        \\msr nzcv, xzr
        \\mov x29, xzr
        \\br x30
        \\_blaze_sfi_cap_gate:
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
        \\sub sp, sp, #512
        \\stp q0, q1, [sp, #0]
        \\stp q2, q3, [sp, #32]
        \\stp q4, q5, [sp, #64]
        \\stp q6, q7, [sp, #96]
        \\stp q8, q9, [sp, #128]
        \\stp q10, q11, [sp, #160]
        \\stp q12, q13, [sp, #192]
        \\stp q14, q15, [sp, #224]
        \\stp q16, q17, [sp, #256]
        \\stp q18, q19, [sp, #288]
        \\stp q20, q21, [sp, #320]
        \\stp q22, q23, [sp, #352]
        \\stp q24, q25, [sp, #384]
        \\stp q26, q27, [sp, #416]
        \\stp q28, q29, [sp, #448]
        \\stp q30, q31, [sp, #480]
        \\bl _blaze_sfi_host
        \\ldp q0, q1, [sp, #0]
        \\ldp q2, q3, [sp, #32]
        \\ldp q4, q5, [sp, #64]
        \\ldp q6, q7, [sp, #96]
        \\ldp q8, q9, [sp, #128]
        \\ldp q10, q11, [sp, #160]
        \\ldp q12, q13, [sp, #192]
        \\ldp q14, q15, [sp, #224]
        \\ldp q16, q17, [sp, #256]
        \\ldp q18, q19, [sp, #288]
        \\ldp q20, q21, [sp, #320]
        \\ldp q22, q23, [sp, #352]
        \\ldp q24, q25, [sp, #384]
        \\ldp q26, q27, [sp, #416]
        \\ldp q28, q29, [sp, #448]
        \\ldp q30, q31, [sp, #480]
        \\add sp, sp, #512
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
        \\ldr x1, [x28, #16]
        \\cbz x1, 3f
        \\mov x16, xzr
        \\mov x17, xzr
        \\3:
        \\ldp x1, x2, [sp], #160
        \\ret
        \\_blaze_sfi_timeout:
        \\mov x9, #1
        \\str x9, [x28, #8]
        \\mov x0, xzr
        \\b _blaze_sfi_exit
        \\1:
        \\add sp, sp, #160
        \\_blaze_sfi_exit:
        \\ldp d8, d9, [sp, #96]
        \\ldp d10, d11, [sp, #112]
        \\ldp d12, d13, [sp, #128]
        \\ldp d14, d15, [sp, #144]
        \\ldp x21, x22, [sp, #16]
        \\ldp x23, x24, [sp, #32]
        \\ldp x25, x26, [sp, #48]
        \\ldp x27, x28, [sp, #64]
        \\ldp x29, x30, [sp, #80]
        \\ldp x19, x20, [sp], #160
        \\ret
    );
}

const jit = @import("../tier0/tier0_aarch64.zig");
pub const GuestHandle = struct {
    slab: Mapping,
    code: Mapping,
    ctx: SfiHostCtx,

    fn init(comptime policy: Policy) !GuestHandle {
        if (!supported) return error.UnsupportedPlatform;
        const guard = if (policy == .batch) active else 0;
        const slab = try @import("../store/os_fast.zig").mmap(null, (1 << 32) + active + guard + (if (policy == .batch) (1 << 32) else 0), .{}, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0);
        errdefer @import("../store/os_fast.zig").munmap(slab);
        const base = if (policy == .batch) slab.ptr + (std.mem.alignForward(usize, @intFromPtr(slab.ptr) + active, 1 << 32) - @intFromPtr(slab.ptr)) + guard else slab.ptr;
        if (@import("../store/os_fast.zig").mprotect(@ptrCast(@alignCast(base)), active, .{ .READ = true, .WRITE = true }) != 0) return error.GuestCommitFailed;
        const code = try jit.mapJitSlab(active);
        return .{ .slab = slab, .code = code, .ctx = .{ .guest_base = base, .committed_len = active, .strict = @intFromBool(policy != .capabilities) } };
    }
    pub fn heap(self: *GuestHandle) []u8 {
        return self.ctx.guest_base[0..active];
    }
    pub fn deinit(self: *GuestHandle) void {
        if (!supported) return;
        @import("../store/os_fast.zig").munmap(self.code);
        @import("../store/os_fast.zig").munmap(self.slab);
        self.* = undefined;
    }
    fn reset(self: *GuestHandle, reset_bytes: usize) void {
        @memset(self.heap()[0..reset_bytes], 0);
        self.ctx.stdout_len = 0;
        self.ctx.stderr_len = 0;
        self.ctx.fuel_exhausted = 0;
        self.ctx.exiting = 0;
    }
    fn enter(self: *GuestHandle, fuel: u64) u64 {
        return blaze_sfi_enter(@intFromPtr(self.code.ptr), &self.ctx, @intFromPtr(self.ctx.guest_base), fuel);
    }
};

const Staging = [active / 4]u32;
fn snapshot(comptime policy: Policy, staging: *Staging, words: []const u32) ![]u32 {
    if (words.len > staging.len) return if (policy == .batch) error.ImageTooLarge else error.CodeTooLarge;
    const image = staging[0..words.len];
    @memmove(image, words);
    try verify(policy, image);
    return image;
}

pub fn loadGuest(words: []const u32) !GuestHandle {
    if (!supported) return error.UnsupportedPlatform;
    var staging: Staging = undefined;
    const image = try snapshot(.capabilities, &staging, words);
    const guest = try GuestHandle.init(.capabilities);
    jit.publishJitBytes(guest.code, std.mem.sliceAsBytes(image));
    return guest;
}
pub const Result = struct { stdout: []const u8, value: u64, exit_code: i32 };
/// stdout is borrowed until the next invocation or deinit.
pub fn invoke(handle: *GuestHandle, caps: u32, reset_bytes: usize) !Result {
    if (!supported) return error.UnsupportedPlatform;
    if (reset_bytes > active) return error.ResetTooLarge;
    handle.reset(reset_bytes);
    const ctx = &handle.ctx;
    ctx.allowed_caps = caps;
    const value = handle.enter(0);
    return .{ .stdout = ctx.out().slice(), .value = value, .exit_code = @bitCast(@as(u32, @truncate(value))) };
}
pub fn runOnce(words: []const u32, caps: u32) !i32 {
    var h = try loadGuest(words);
    defer h.deinit();
    return (try invoke(&h, caps, active)).exit_code;
}

pub const ExecResult = struct {
    exit_code: u64,
    stdout: []const u8,
    stderr: []const u8,
    fuel_exhausted: bool,
};

pub const SfiEngine = struct {
    guest: GuestHandle,
    staging: Staging = undefined,

    pub fn init(comptime policy: Policy) !SfiEngine {
        if (policy == .capabilities) @compileError("use loadGuest for capability images");
        return .{ .guest = try GuestHandle.init(policy) };
    }
    pub fn deinit(self: *SfiEngine) void {
        self.guest.deinit();
    }
    pub fn execute(self: *SfiEngine, words: []const u32, fuel: u64) !ExecResult {
        if (!supported) return error.UnsupportedPlatform;
        const image = try snapshot(.fuel, &self.staging, words);
        const g = &self.guest;
        jit.publishJitBytes(g.code, std.mem.sliceAsBytes(image));
        g.reset(active);
        const result = g.enter(fuel);
        return .{ .exit_code = result, .stdout = g.ctx.out().slice(), .stderr = g.ctx.err().slice(), .fuel_exhausted = g.ctx.fuel_exhausted != 0 };
    }
    // Compiled images reserve x20 for address and watchdog scratch.
    // Keep x25 immutable across back edges for the typed host gate.
    pub fn prepareBatch(self: *SfiEngine, words: []const u32) !usize {
        const buf = &self.staging;
        const compiled = self.guest.ctx.strict == 2;
        if (words.len > buf.len) return error.ImageTooLarge;
        @memmove(buf[0..words.len], words);
        try @import("guest/verify.zig").check(buf[0..words.len], words.len, false, compiled);
        var end = words.len;
        for (0..words.len) |i| {
            const w = buf[i];
            const direct = w & 0xfc000000 == 0x14000000;
            if (!direct and w & 0x7e000000 != 0x34000000 and w & 0xff000010 != 0x54000000) continue;
            const delta: i32 = if (direct) @as(i26, @truncate(@as(i32, @bitCast(w)))) else @as(i19, @truncate(@as(i32, @bitCast(w)) >> 5));
            if (delta > 0) continue;
            if (end + 7 > buf.len) return error.ImageTooLarge;
            const forward: u32 = @intCast(end - i);
            buf[i] = if (direct) 0x14000000 | forward else (w & 0xff00001f) | (forward << 5);
            const back: u32 = @bitCast(delta - @as(i32, @intCast(forward)) - 6);
            buf[end..][0..7].* = .{
                0xd53b421e, // mrs x30, nzcv
                if (compiled) 0xd53be054 else 0xd53be059,
                if (compiled) 0xeb1b029f else 0xeb1b033f,
                0x54000043, // b.lo +8
                0xd61f02e0, // br x23 (timeout)
                0xd51b421e, // msr nzcv, x30
                0x14000000 | (back & 0x03ffffff),
            };
            end += 7;
        }
        try @import("guest/verify.zig").check(buf[0..end], words.len, true, compiled);
        const bytes = std.mem.sliceAsBytes(buf[0..end]);
        jit.publishJitBytes(self.guest.code, bytes);
        self.guest.reset(active);
        return bytes.len;
    }
};

const clock_gettime_nsec_np = @import("../store/os_fast.zig").clock_gettime_nsec_np;
const posix_spawn = @import("../store/os_fast.zig").posix_spawn;
const waitpid = @import("../store/os_fast.zig").waitpid;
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

test "in-daemon SFI write and fuel exit" {
    if (!supported) return error.SkipZigTest;
    var engine = try SfiEngine.init(.fuel);
    defer engine.deinit();
    var storage: [128]u32 = undefined;
    var b = encoding.SfiBuilder{ .storage = &storage };
    const msg = "hello from in-daemon SFI\n";
    try b.emit(0xd503245f);
    try b.emit(0xf100077b); // subs x27, x27, #1
    try b.emit(0x54000042); // b.hs +8
    try b.emit(exhausted);
    for (msg, 0..) |byte, i| try b.storeByte(@intCast(i), byte);
    try b.movz(0, 1);
    try b.movz(1, 0);
    try b.movz(2, msg.len);
    try b.emit(gate);
    try b.movz(0, 42);
    try b.emit(leave);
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
    try reject(error.EmptyCode, verify(.fuel, &.{}));
    try reject(error.ForbiddenInstruction, verify(.fuel, &.{0xd4000001}));
    for ([_]u32{ 18, 23, 24, 25, 26, 27, 28, 29, 30, 31 }) |r| try reject(error.ForbiddenRegisterClobber, verify(.fuel, &.{0xd2800020 | r}));
    try reject(error.UnconfinedMemoryAccess, verify(.fuel, &.{0xf9400020}));
    try reject(error.BranchOutOfBounds, verify(.fuel, &.{0x17ffffff}));
    try reject(error.BranchOutOfBounds, verify(.fuel, &.{gate}));
    try reject(error.UnsupportedOpcode, verify(.fuel, &.{0xd65f03c0}));
}

test "SFI policies keep watchdog and capability gates separate" {
    try verify(.batch, &.{trap});
    try verify(.fuel, &.{ gate, exhausted });
    try verify(.capabilities, &.{ 0xd2800017, gate, leave });
    for ([_]u32{ gate, exhausted, 0xf100077b }) |w| {
        try std.testing.expectError(error.ReservedGate, verify(.batch, &.{ w, leave }));
    }
    try std.testing.expectError(error.ForbiddenInstruction, verify(.capabilities, &.{exhausted}));
    try std.testing.expectError(error.ForbiddenInstruction, verify(.fuel, &.{trap}));
    try std.testing.expectError(error.ForbiddenRegisterClobber, verify(.batch, &.{ 0xd2800017, leave }));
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
