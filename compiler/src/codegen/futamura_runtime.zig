//! Handles borrow the engine until the next specialization or deinit.
//! Single owner. Quiesce callers before rewriting the executable page.
const std = @import("std");
const builtin = @import("builtin");
const e = @import("aarch64/enc.zig");
pub const native = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
fn now() u64 {
    return if (native) clock_gettime_nsec_np(.UPTIME_RAW) else 0;
}

pub const SpecializedSearchFn = struct {
    needle: []const u8,
    entry: ?*const fn ([*]const u8, usize, [*]const u8) callconv(.c) usize = null,
    pub fn find(s: @This(), h: []const u8) ?usize {
        const n = s.needle.len;
        if (n == 0) return 0;
        if (h.len < n) return null;
        const f = s.entry orelse return std.mem.find(u8, h, s.needle);
        const end = @intFromPtr(h.ptr) + (h.len - n + 1);
        const p = f(h.ptr, end, s.needle.ptr);
        return if (p == end) null else p - @intFromPtr(h.ptr);
    }
};
pub const SpecializedMapFn = struct {
    mul: i64,
    add: i64,
    entry: ?*const fn ([*]i64, usize) callconv(.c) void = null,
    pub fn apply(s: @This(), v: []i64) void {
        if (v.len == 0) return;
        if (s.entry) |f| return f(v.ptr, v.len);
        for (v) |*x| x.* = x.* *% s.mul +% s.add;
    }
};
const Code = struct {
    words: [63]u32 = undefined,
    len: usize = 0,
    fn reserve(c: *Code) usize {
        c.len += 1;
        return c.len - 1;
    }
    fn put(c: *Code, w: u32) void {
        const i = c.reserve();
        c.words[i] = w;
    }
    fn constant(c: *Code, r: u5, v: u64) void {
        c.put(e.movz(r, @truncate(v), 0));
        inline for (1..4) |i| {
            const part: u16 = @truncate(v >> (16 * i));
            if (part != 0) c.put(e.movk(r, part, i));
        }
    }
};
fn delta(to: usize, from: usize) i19 {
    return @as(i19, @intCast(to)) - @as(i19, @intCast(from));
}
const page = 16384;
comptime {
    if (page + @sizeOf(Code) + @sizeOf(RuntimeSpecializer) + @sizeOf(SpecializedMapFn) + @sizeOf(SpecializedSearchFn) >= 40960) @compileError("runtime working set exceeds budget");
}
pub const RuntimeSpecializer = struct {
    slab: ?[]align(std.heap.page_size_min) u8 = null,
    emitted_bytes: usize = 0,
    specialization_us: f64 = 0,
    pub fn deinit(s: *@This()) void {
        if (native) if (s.slab) |mem| std.posix.munmap(mem);
        s.* = .{};
    }
    fn publish(s: *@This(), c: *const Code) !*align(4) u8 {
        if (s.slab == null) {
            if (std.heap.pageSize() > page) return error.UnsupportedPageSize;
            s.slab = try @import("../tier0/tier0_aarch64.zig").mapJitSlab(page);
        }
        const mem = s.slab.?;
        const bytes = std.mem.sliceAsBytes(c.words[0..c.len]);
        {
            pthread_jit_write_protect_np(0);
            defer pthread_jit_write_protect_np(1);
            @memcpy(mem[0..bytes.len], bytes);
        }
        sys_icache_invalidate(mem.ptr, bytes.len);
        s.emitted_bytes = bytes.len;
        return &mem[0];
    }
    /// Keep the borrowed needle immutable for the lifetime of the handle.
    pub fn specializeLiteralSearch(s: *@This(), needle: []const u8) !SpecializedSearchFn {
        const start = now();
        defer s.specialization_us = @as(f64, @floatFromInt(now() - start)) / 1000;
        s.emitted_bytes = 0;
        var result: SpecializedSearchFn = .{ .needle = needle };
        if (!native or needle.len == 0) return result;
        var c: Code = .{};
        c.put(e.BTI_C);
        c.constant(3, needle.len);
        c.put(e.addReg(4, 0, 3));
        c.put(e.subImm(4, 4, 1, false));
        c.put(e.movz(5, needle[0], 0));
        c.put(e.movz(6, needle[needle.len - 1], 0));
        c.put(e.dup16B(0, 5));
        c.put(e.dup16B(1, 6));
        // x0 and x4 advance together. x1 is one past the last legal
        // start, so 16 remaining candidates guarantee two safe loads.
        const loop = c.len;
        c.put(e.subReg(7, 1, 0));
        c.put(e.cmpImm(7, 16));
        const tail = c.reserve();
        c.put(e.ldrQ(2, 0, 0));
        c.put(e.ldrQ(3, 4, 0));
        c.put(e.cmeq16B(2, 2, 0));
        c.put(e.cmeq16B(3, 3, 1));
        c.put(0x4e231c42); // and v2.16b,v2.16b,v3.16b
        c.put(e.umaxv16B(3, 2));
        c.put(e.umovW_B0(7, 3));
        const hit = c.reserve();
        c.put(e.addImm(0, 0, 16, false));
        c.put(e.addImm(4, 4, 16, false));
        c.put(e.b(delta(loop, c.len)));
        c.words[tail] = e.bCond(.cc, delta(c.len, tail));
        c.put(e.cmpReg(0, 1));
        const done = c.reserve();
        if (needle.len > 8) {
            // For expensive verifiers, skip to the earliest candidate.
            // Shift FF bytes to 1. The middle byte of each carryless
            // product gathers eight independent bits in address order.
            const scalar = c.reserve();
            c.words[hit] = e.cbnz(7, delta(c.len, hit));
            c.constant(8, 0x0102040810204080);
            c.put(0x4e080d04); // dup v4.2d,x8
            c.put(0x6f090442); // ushr v2.16b,v2.16b,#7
            c.put(0x0ee4e043); // pmull v3.1q,v2.1d,v4.1d
            c.put(0x4ee4e042); // pmull2 v2.1q,v2.2d,v4.2d
            c.put(0x0e0f3c67); // umov w7,v3.b[7]
            c.put(0x0e0f3c48); // umov w8,v2.b[7]
            c.put(e.orrRegShift(7, 7, 8, false, 8));
            c.put(e.rbit(7, 7));
            c.put(e.clz(7, 7));
            c.put(e.addReg(0, 0, 7));
            c.put(e.addReg(4, 4, 7));
            c.words[scalar] = e.b(delta(c.len, scalar));
        } else {
            c.words[hit] = e.cbnz(7, delta(c.len, hit));
        }
        c.put(e.ldrbImm(7, 0, 0));
        c.put(e.cmpReg(7, 5));
        const miss = c.reserve();
        // Fully unroll short comparisons. Bound longer verifier code size.
        if (needle.len <= 8) {
            for (needle[1..], 1..) |b, i| {
                c.put(e.ldrbImm(7, 0, @intCast(i)));
                c.put(e.cmpImm(7, b));
                c.put(e.bCond(.ne, @intCast(2 + 3 * (needle.len - i - 1))));
            }
        } else {
            c.put(e.movz(7, 1, 0));
            const verify = c.len;
            c.put(e.ldrbReg(8, 0, 7));
            c.put(e.ldrbReg(9, 2, 7));
            c.put(e.cmpReg(8, 9));
            c.put(e.bCond(.ne, 5));
            c.put(e.addImm(7, 7, 1, false));
            c.put(e.cmpReg(7, 3));
            c.put(e.bCond(.ne, delta(verify, c.len)));
        }
        c.words[done] = e.bCond(.eq, delta(c.len, done));
        c.put(e.RET);
        c.words[miss] = e.bCond(.ne, delta(c.len, miss));
        c.put(e.addImm(0, 0, 1, false));
        c.put(e.addImm(4, 4, 1, false));
        c.put(e.b(delta(loop, c.len)));
        result.entry = @ptrCast(try s.publish(&c));
        return result;
    }
    pub fn specializeAffineLoop(s: *@This(), mul_const: i64, add_const: i64) !SpecializedMapFn {
        const start = now();
        defer s.specialization_us = @as(f64, @floatFromInt(now() - start)) / 1000;
        var result: SpecializedMapFn = .{ .mul = mul_const, .add = add_const };
        if (!native) return result;
        var c: Code = .{};
        c.put(e.BTI_C);
        const m: u64 = @bitCast(mul_const);
        const shift = @popCount(m) == 1;
        if (!shift) c.constant(2, m);
        c.constant(3, @bitCast(add_const));
        if (shift) {
            c.put(0x4e080c60); // dup v0.2d,x3
            c.put(e.cmpImm(1, 8));
            const tail = c.reserve();
            const loop = c.len;
            for (1..5) |i| c.put(e.ldrQ(@intCast(i), 0, @intCast(i - 1)));
            for (1..5) |i| {
                const pair: u32 = @intCast(i * 33);
                if (m != 1) c.put(0x4f405400 | (@as(u32, @ctz(m)) << 16) | pair); // shl .2d
                c.put(0x4ee08400 | pair); // add .2d
            }
            for (1..5) |i| c.put(e.strQ(@intCast(i), 0, @intCast(i - 1)));
            c.put(e.addImm(0, 0, 64, false));
            c.put(e.subImm(1, 1, 8, false));
            c.put(e.cmpImm(1, 8));
            c.put(e.bCond(.cs, delta(loop, c.len)));
            c.words[tail] = e.bCond(.cc, delta(c.len, tail));
            c.put(e.cbnz(1, 2));
            c.put(e.RET);
        }
        const scalar = c.len;
        c.put(e.ldr64Imm(4, 0, 0));
        c.put(if (shift) e.addRegLsl(4, 3, 4, @intCast(@ctz(m))) else 0x9b020c84); // madd x4,x4,x2,x3
        c.put(e.str64Imm(4, 0, 0));
        c.put(e.addImm(0, 0, 8, false));
        c.put(e.subsImm(1, 1, 1));
        c.put(e.bCond(.ne, delta(scalar, c.len)));
        c.put(e.RET);
        result.entry = @ptrCast(try s.publish(&c));
        return result;
    }
};
