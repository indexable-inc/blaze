const std = @import("std");
pub const MemchrFn = *const fn ([*]const u8, usize, u8) callconv(.c) usize;
pub const VecAddXor4x32Fn = *const fn (*[16]u32, usize) callconv(.c) void;
pub const NOT_FOUND: usize = std.math.maxInt(usize);

/// Q offsets count 16-byte units. Branch offsets count words from the branch.
pub const NeonEnc = struct {
    fn pair(d: u5, n: u5) u32 {
        return d | (@as(u32, n) << 5);
    }
    pub const PLDL1KEEP: u5 = 0b00000;
    pub const PLDL1STRM: u5 = 0b00001;
    pub const PLDL2KEEP: u5 = 0b00010;
    pub const PLDL2STRM: u5 = 0b00011;
    pub const PSTL1STRM: u5 = 0b10001;

    pub fn prfm(prfop: u5, rn: u5, imm12_scaled8: u12) u32 {
        return 0xf9800000 | (@as(u32, imm12_scaled8) << 10) | pair(prfop, rn);
    }
    fn pairQ(t1: u5, t2: u5, rn: u5, imm7_scaled16: i7) u32 {
        return (@as(u32, @as(u7, @bitCast(imm7_scaled16))) << 15) | (@as(u32, t2) << 10) | pair(t1, rn);
    }
    pub fn ldpQ(t1: u5, t2: u5, rn: u5, imm7_scaled16: i7) u32 {
        return 0xad400000 | pairQ(t1, t2, rn, imm7_scaled16);
    }
    pub fn stnpQ(t1: u5, t2: u5, rn: u5, imm7_scaled16: i7) u32 {
        return 0xac000000 | pairQ(t1, t2, rn, imm7_scaled16);
    }
    pub fn strb(rt: u5, rn: u5, imm12: u12) u32 {
        return 0x39000000 | pair(rt, rn) | (@as(u32, imm12) << 10);
    }
    pub fn cmpW(rn: u5, rm: u5) u32 {
        return 0x6b00001f | (@as(u32, rm) << 16) | (@as(u32, rn) << 5);
    }
    pub fn andByteW(rd: u5, rn: u5) u32 {
        return 0x12001c00 | pair(rd, rn);
    }
    pub fn ldrQ(d: u5, n: u5, v: u12) u32 {
        return 0x3dc00000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn strQ(d: u5, n: u5, v: u12) u32 {
        return 0x3d800000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn ld1_4x16b_post64(d: u5, n: u5) u32 {
        return 0x4cdf2000 | pair(d, n);
    }
    pub fn st1_4x16b_post64(d: u5, n: u5) u32 {
        return 0x4c9f2000 | pair(d, n);
    }
    pub fn dup16B(d: u5, n: u5) u32 {
        return 0x4e010c00 | pair(d, n);
    }
    pub fn cmeq16B(d: u5, n: u5, v: u5) u32 {
        return 0x6e208c00 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn orr16B(d: u5, n: u5, v: u5) u32 {
        return 0x4ea01c00 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn eor16B(d: u5, n: u5, v: u5) u32 {
        return 0x6e201c00 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn umaxv16B(d: u5, n: u5) u32 {
        return 0x6e30a800 | pair(d, n);
    }
    pub fn umovW_B0(d: u5, n: u5) u32 {
        return 0x0e013c00 | pair(d, n);
    }
    pub fn fmovX_D(d: u5, n: u5) u32 {
        return 0x9e660000 | pair(d, n);
    }
    pub fn umovX_D1(d: u5, n: u5) u32 {
        return 0x4e183c00 | pair(d, n);
    }
    pub fn add4S(d: u5, n: u5, v: u5) u32 {
        return 0x4ea08400 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn addImm(d: u5, n: u5, v: u12) u32 {
        return 0x91000000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn subImm(d: u5, n: u5, v: u12) u32 {
        return 0xd1000000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn subsImm(d: u5, n: u5, v: u12) u32 {
        return 0xf1000000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn ldrb(d: u5, n: u5, v: u12) u32 {
        return 0x39400000 | pair(d, n) | (@as(u32, v) << 10);
    }
    pub fn rbit(d: u5, n: u5) u32 {
        return 0xdac00000 | pair(d, n);
    }
    pub fn clz(d: u5, n: u5) u32 {
        return 0xdac01000 | pair(d, n);
    }
    pub fn sub(d: u5, n: u5, v: u5) u32 {
        return 0xcb000000 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn add(d: u5, n: u5, v: u5) u32 {
        return 0x8b000000 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn lsrImm(d: u5, n: u5, v: u6) u32 {
        return 0xd340fc00 | pair(d, n) | (@as(u32, v) << 16);
    }
    pub fn shl4S(d: u5, n: u5, s: u5) u32 {
        return 0x4f005400 | ((32 + @as(u32, s)) << 16) | pair(d, n);
    }
    pub fn ushr4S(d: u5, n: u5, s: u6) u32 {
        std.debug.assert(s >= 1 and s <= 32);
        return 0x6f000400 | ((64 - @as(u32, s)) << 16) | pair(d, n);
    }
    pub fn mov(d: u5, m: u5) u32 {
        return 0xaa0003e0 | (@as(u32, m) << 16) | d;
    }
    pub fn cmpImm(n: u5, i: u12) u32 {
        return subsImm(31, n, i);
    }
    fn disp(i: i19) u32 {
        return @as(u32, @as(u19, @bitCast(i))) << 5;
    }
    pub fn cbz(x: u5, i: i19) u32 {
        return 0xb4000000 | disp(i) | x;
    }
    pub fn cbnz(w: u5, i: i19) u32 {
        return 0x35000000 | disp(i) | w;
    }
    pub fn bCond(cond: u4, i: i19) u32 {
        return 0x54000000 | disp(i) | cond;
    }
    pub fn ret() u32 {
        return 0xd65f03c0;
    }
};

const E = NeonEnc;
const Code = struct {
    buf: []u32,
    pc: u16 = 0,
    fn put(c: *Code, w: u32) void {
        c.buf[c.pc] = w;
        c.pc += 1;
    }
    fn forward(c: *Code, w: u32) u16 {
        const at = c.pc;
        c.put(w);
        return at;
    }
    fn resolve(c: Code, at: u16) void {
        c.buf[at] |= E.disp(c.pc - at);
    }
    fn back(c: Code, target: u16) i19 {
        return -@as(i19, c.pc - target);
    }
    fn mix(c: *Code, a: u5, b: u5, d: u5, r: u5) void {
        c.put(E.add4S(a, a, b));
        c.put(E.eor16B(d, d, a));
        c.put(E.shl4S(4, d, r));
        c.put(E.ushr4S(5, d, 32 - @as(u6, r)));
        c.put(E.orr16B(d, 4, 5));
    }
};

pub const Prefetch = struct {
    op: ?u5 = E.PLDL1STRM,
    // Four 128-byte Apple Silicon cache lines measured fastest on M5 Max.
    lookahead_bytes: u15 = 512,

    fn emit(pref: Prefetch, c: *Code, ptr: u5) void {
        if (pref.op) |op| {
            if (pref.lookahead_bytes % 8 != 0) @panic("PRFM lookahead must be a multiple of 8 bytes");
            c.put(E.prfm(op, ptr, @intCast(pref.lookahead_bytes / 8)));
        }
    }
};

pub const Memchr2Fn = *const fn ([*]const u8, usize, u8, u8) callconv(.c) usize;
pub const MemcpyFn = *const fn ([*]u8, [*]const u8, usize) callconv(.c) [*]u8;
pub const MEMCHR64_MIN_WORDS: usize = 72;
pub const MEMCHR2_64_MIN_WORDS: usize = 96;
pub const MEMCPY_STRM64_MIN_WORDS: usize = 40;
pub const VEC_ADDXOR4X32_MIN_WORDS: usize = 32;

pub fn emitNeonMemchr64(buf: []u32) []const u32 {
    return emitNeonMemchr64WithPrefetch(buf, .{});
}
pub fn emitNeonMemchr64WithPrefetch(buf: []u32, pref: Prefetch) []const u32 {
    if (buf.len < MEMCHR64_MIN_WORDS) @panic("emitNeonMemchr64 requires at least 72 words");
    return emitSearch(buf, pref, 1);
}
pub fn emitNeonMemchr2_64(buf: []u32) []const u32 {
    return emitNeonMemchr2_64WithPrefetch(buf, .{});
}
pub fn emitNeonMemchr2_64WithPrefetch(buf: []u32, pref: Prefetch) []const u32 {
    if (buf.len < MEMCHR2_64_MIN_WORDS) @panic("emitNeonMemchr2_64 requires at least 96 words");
    return emitSearch(buf, pref, 2);
}

// Keep x0 as the base. Scratch registers start just past the last needle.
fn emitSearch(buf: []u32, pref: Prefetch, comptime count: usize) []const u32 {
    const ptr = 2 + count;
    const rem = ptr + 1;
    var c = Code{ .buf = buf };
    inline for (0..count) |i| c.put(E.andByteW(2 + i, 2 + i));
    c.put(E.mov(ptr, 0));
    c.put(E.mov(rem, 1));
    inline for (0..count) |i| c.put(E.dup16B(4 + i, 2 + i));
    c.put(E.cmpImm(rem, 64));
    const tail = c.forward(E.bCond(3, 0));
    const block = c.pc;
    pref.emit(&c, ptr);
    inline for (0..4) |i| c.put(E.ldrQ(i, ptr, i));
    if (count == 2) {
        inline for (0..4) |i| c.put(E.cmeq16B(16 + i, i, 4));
        inline for (0..4) |i| c.put(E.cmeq16B(i, i, 5));
        inline for (0..4) |i| c.put(E.orr16B(i, i, 16 + i));
    } else {
        inline for (0..4) |i| c.put(E.cmeq16B(i, i, 4));
    }
    c.put(E.orr16B(6, 0, 1));
    c.put(E.orr16B(7, 2, 3));
    c.put(E.orr16B(6, 6, 7));
    c.put(E.umaxv16B(7, 6));
    c.put(E.umovW_B0(9, 7));
    const hit = c.forward(E.cbnz(9, 0));
    c.put(E.addImm(ptr, ptr, 64));
    c.put(E.subImm(rem, rem, 64));
    c.put(E.cmpImm(rem, 64));
    c.put(E.bCond(2, c.back(block)));

    c.resolve(tail);
    const miss = c.forward(E.cbz(rem, 0));
    const scalar = c.pc;
    c.put(E.ldrb(9, ptr, 0));
    var equal: [count]u16 = undefined;
    inline for (0..count) |i| {
        c.put(E.cmpW(9, 2 + i));
        equal[i] = c.forward(E.bCond(0, 0));
    }
    c.put(E.addImm(ptr, ptr, 1));
    c.put(E.subsImm(rem, rem, 1));
    c.put(E.bCond(1, c.back(scalar)));
    c.resolve(miss);
    c.put(0x92800000); // movn x0, #0
    c.put(E.ret());
    for (equal) |at| c.resolve(at);
    c.put(E.sub(0, ptr, 0));
    c.put(E.ret());
    c.resolve(hit);
    emitFirstMatchOffset(&c, ptr);
    return buf[0..c.pc];
}

// Each rejected half advances the base by eight. The last must match.
fn emitFirstMatchOffset(c: *Code, ptr_reg: u5) void {
    c.put(E.sub(0, ptr_reg, 0));
    var found: [7]u16 = undefined;
    inline for (0..8) |i| {
        c.put(if (i % 2 == 0) E.fmovX_D(9, i / 2) else E.umovX_D1(9, i / 2));
        if (i < 7) {
            found[i] = c.forward(E.cbnz(9, 0) | 0x80000000); // X form
            c.put(E.addImm(0, 0, 8));
        }
    }
    for (found) |at| c.resolve(at);
    c.put(E.rbit(9, 9));
    c.put(E.clz(9, 9));
    c.put(E.lsrImm(9, 9, 3));
    c.put(E.add(0, 0, 9));
    c.put(E.ret());
}

pub fn emitNeonMemcpyStrm64(buf: []u32) []const u32 {
    return emitNeonMemcpyStrm64WithPrefetch(buf, .{});
}
pub fn emitNeonMemcpyStrm64WithPrefetch(buf: []u32, pref: Prefetch) []const u32 {
    if (buf.len < MEMCPY_STRM64_MIN_WORDS) @panic("emitNeonMemcpyStrm64 requires at least 40 words");
    var c = Code{ .buf = buf };
    inline for (0..3) |i| c.put(E.mov(3 + i, i));
    c.put(E.cmpImm(5, 64));
    const tail = c.forward(E.bCond(3, 0));
    const block = c.pc;
    pref.emit(&c, 4);
    c.put(E.ldpQ(0, 1, 4, 0));
    c.put(E.ldpQ(2, 3, 4, 2));
    c.put(E.stnpQ(0, 1, 3, 0));
    c.put(E.stnpQ(2, 3, 3, 2));
    c.put(E.addImm(4, 4, 64));
    c.put(E.addImm(3, 3, 64));
    c.put(E.subImm(5, 5, 64));
    c.put(E.cmpImm(5, 64));
    c.put(E.bCond(2, c.back(block)));
    c.resolve(tail);
    const done = c.forward(E.cbz(5, 0));
    const scalar = c.pc;
    c.put(E.ldrb(9, 4, 0));
    c.put(E.strb(9, 3, 0));
    c.put(E.addImm(4, 4, 1));
    c.put(E.addImm(3, 3, 1));
    c.put(E.subsImm(5, 5, 1));
    c.put(E.bCond(1, c.back(scalar)));
    c.resolve(done);
    c.put(E.ret());
    return buf[0..c.pc];
}

/// Supply at least `VEC_ADDXOR4X32_MIN_WORDS` (32) words of scratch space.
pub fn emitNeonVecAddXor4x32(buf: []u32) []const u32 {
    if (buf.len < VEC_ADDXOR4X32_MIN_WORDS) @panic("emitNeonVecAddXor4x32 requires at least 32 words");
    var c = Code{ .buf = buf };
    const done = c.forward(E.cbz(1, 0));
    inline for (0..4) |i| c.put(E.ldrQ(i, 0, i));
    const loop = c.pc;
    c.mix(0, 1, 3, 16);
    c.mix(2, 3, 1, 12);
    c.mix(0, 1, 3, 8);
    c.mix(2, 3, 1, 7);
    c.put(E.subsImm(1, 1, 1));
    c.put(E.bCond(1, c.back(loop)));
    inline for (0..4) |i| c.put(E.strQ(i, 0, i));
    c.resolve(done);
    c.put(E.ret());
    return buf[0..c.pc];
}

const pthread_jit_write_protect_np = @import("../store/os_fast.zig").pthread_jit_write_protect_np;
const sys_icache_invalidate = @import("../store/os_fast.zig").sys_icache_invalidate;

const builtin = @import("builtin");
pub const supports_jit = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
pub const JitCode = if (supports_jit) struct {
    mapping: []align(std.heap.page_size_min) u8,
    pub fn init(words: []const u32) !JitCode {
        if (words.len == 0) return error.EmptyCode;
        const bytes = std.mem.sliceAsBytes(words);
        const mem = try @import("../store/os_fast.zig").mmap(null, bytes.len, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        pthread_jit_write_protect_np(0);
        @memcpy(mem, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, bytes.len);
        return .{ .mapping = mem };
    }
    pub fn entry(self: JitCode, comptime T: type) T {
        return @ptrCast(self.mapping.ptr);
    }
    pub fn deinit(self: JitCode) void {
        @import("../store/os_fast.zig").unmapPages(self.mapping);
    }
} else void;

test {
    _ = @import("neon_kernels_tests.zig");
}
