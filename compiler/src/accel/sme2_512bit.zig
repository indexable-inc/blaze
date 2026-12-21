const std = @import("std");
const builtin = @import("builtin");
const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const cpu_features = @import("../cpu_features.zig");

pub fn hasSme2() bool {
    return supported and cpu_features.native().sme2;
}

/// Hardware support alone cannot establish that this process or a given
/// allocation has tag checking enabled. Never issue tag stores on this basis.
pub fn hasMte4TagIsolationHardware() bool {
    const features = cpu_features.native();
    return supported and features.mte and features.mte4 and features.mte_canonical_tags;
}

const JitPage = struct {
    bytes: []align(std.heap.page_size_min) u8,
    fn init(words: []const u32) !JitPage {
        if (!supported) return error.UnsupportedPlatform;
        const src = std.mem.sliceAsBytes(words);
        const page = try @import("../tier0/tier0_aarch64.zig").loadJitBytes(src);
        return .{ .bytes = page };
    }
    fn deinit(self: JitPage) void {
        if (!supported) return;
        std.posix.munmap(self.bytes);
    }
};

fn streamingLength() !usize {
    if (!hasSme2()) return 0;
    const page = try JitPage.init(&probe);
    defer page.deinit();
    const call: *const fn () callconv(.c) usize = @ptrCast(page.bytes.ptr);
    return call();
}

pub fn probeSvlBytes() usize {
    return streamingLength() catch 0;
}

pub const Memchr = struct {
    page: JitPage,
    pub fn run(self: Memchr, ptr: [*]const u8, len: usize, needle: u8) usize {
        const call: *const fn ([*]const u8, usize, u8) callconv(.c) usize = @ptrCast(self.page.bytes.ptr);
        return call(ptr, len, needle);
    }
    pub fn deinit(self: Memchr) void {
        self.page.deinit();
    }
};

pub fn emitSme2Memchr256() !Memchr {
    if (try streamingLength() != 64) return error.UnsupportedSvl;
    return .{ .page = try JitPage.init(&mem) };
}

pub fn memchr(input: []const u8, needle: u8) !usize {
    if (!hasSme2()) return scalarMemchr(input.ptr, input.len, needle);
    const kernel = try emitSme2Memchr256();
    defer kernel.deinit();
    return kernel.run(input.ptr, input.len, needle);
}

pub const ByteClassScan = struct {
    page: JitPage,
    /// Output must hold len bytes. Exact in-place operation is supported.
    pub fn run(self: ByteClassScan, ptr: [*]const u8, len: usize, out: [*]u8) void {
        const call: *const fn ([*]const u8, usize, [*]u8, *const [64]u8) callconv(.c) void = @ptrCast(self.page.bytes.ptr);
        call(ptr, len, out, &zt);
    }
    pub fn deinit(self: ByteClassScan) void {
        self.page.deinit();
    }
};

pub fn emitSme2ByteClassScan() !ByteClassScan {
    if (try streamingLength() != 64) return error.UnsupportedSvl;
    return .{ .page = try JitPage.init(&cls) };
}

// Low-nibble candidate flags for a tokenizer. Intersect with high-nibble
// tests for decimal (1), hex letter (2), horizontal/line whitespace (4).
const classes: [16]u8 = .{ 5, 3, 3, 3, 3, 3, 3, 1, 1, 5, 4, 4, 4, 4, 0, 0 };
// Each nibble selects a four-byte group in ZT0. Replicate its flag byte.
const zt: [64]u8 align(64) = blk: {
    var bytes: [64]u8 = undefined;
    for (0..64) |i| bytes[i] = classes[i / 4];
    break :blk bytes;
};

pub fn scalarByteClassScan(ptr: [*]const u8, len: usize, out: [*]u8) void {
    for (0..len) |i| out[i] = classes[ptr[i] & 15];
}

const V = @Vector(16, u8);
pub fn neonByteClassScan(ptr: [*]const u8, len: usize, out: [*]u8) void {
    if (comptime builtin.cpu.arch != .aarch64) return scalarByteClassScan(ptr, len, out);
    var i: usize = 0;
    const table: V = classes[0..16].*;
    while (len - i >= 16) : (i += 16) {
        const input: V = ptr[i..][0..16].*;
        const result: V = asm ("tbl %[dst].16b, {%[table].16b}, %[index].16b"
            : [dst] "=w" (-> V),
            : [table] "w" (table),
              [index] "w" (input & @as(V, @splat(15))),
        );
        out[i..][0..16].* = result;
    }
    scalarByteClassScan(ptr + i, len - i, out + i);
}

pub fn scalarMemchr(ptr: [*]const u8, len: usize, needle: u8) usize {
    for (0..len) |i| if (ptr[i] == needle) return i;
    return len;
}

pub fn neonMemchr64(ptr: [*]const u8, len: usize, needle: u8) usize {
    var i: usize = 0;
    const target: V = @splat(needle);
    while (len - i >= 64) : (i += 64) {
        var hit: V = @splat(0);
        inline for (0..4) |j| {
            const v: V = ptr[i + j * 16 ..][0..16].*;
            hit |= @select(u8, v == target, @as(V, @splat(255)), @as(V, @splat(0)));
        }
        if (@reduce(.Or, hit) != 0) return i + scalarMemchr(ptr + i, 64, needle);
    }
    return i + scalarMemchr(ptr + i, len - i, needle);
}

// Assembled with Apple clang -target arm64-apple-macos -march=armv9-a+sme2.
// Comments from objdump -d --mattr=+sme2. Streaming transitions clear
// SIMD registers, so all entry points spill the preserved D registers.
const probe = [_]u32{
    0x6dbc27e8, // stp d8, d9, [sp, #-0x40]!
    0x6d012fea, // stp d10, d11, [sp, #0x10]
    0x6d0237ec, // stp d12, d13, [sp, #0x20]
    0x6d033fee, // stp d14, d15, [sp, #0x30]
    0xd503437f, // smstart sm
    0x04bf5820, // rdsvl x0, #0x1
    0xd503427f, // smstop sm
    0x6d433fee, // ldp d14, d15, [sp, #0x30]
    0x6d4237ec, // ldp d12, d13, [sp, #0x20]
    0x6d412fea, // ldp d10, d11, [sp, #0x10]
    0x6cc427e8, // ldp d8, d9, [sp], #0x40
    0xd65f03c0, // ret
};
// The unsigned minimum is zero iff at least one XOR byte is zero.
// Only reload and resolve vector order on a hit. CMPEQ sets NZCV.
// Keep x3 at the start of each 8 KiB block until all 32 groups miss.
// On a hit, rescan with the 256-byte loop to recover first-match order.
const mem = [_]u32{
    0x6dbc27e8, // stp d8, d9, [sp, #-0x40]!
    0x6d012fea, // stp d10, d11, [sp, #0x10]
    0x6d0237ec, // stp d12, d13, [sp, #0x20]
    0x6d033fee, // stp d14, d15, [sp, #0x30]
    0xd503437f, // smstart sm
    0x2518e3e0, // ptrue p0.b
    0x05203844, // mov z4.b, w2
    0xd2800003, // mov x3, #0x0 ; =0
    0xd34dfc27, // lsr x7, x1, #13
    0xb4000327, // cbz x7, 0x88 <ltmp0+0x88>
    0x25207810, // ptrue pn8.b
    0x8b030006, // add x6, x0, x3
    0xd2800405, // mov x5, #0x20 ; =32
    0x2538dfe8, // mov z8.b, #0xff ; =255
    0x2538dfe9, // mov z9.b, #0xff ; =255
    0x2538dfea, // mov z10.b, #0xff ; =255
    0x2538dfeb, // mov z11.b, #0xff ; =255
    0xa04080c0, // ld1b { z0.b - z3.b }, pn8/z, [x6]
    0x910400c6, // add x6, x6, #0x100
    0x04a43000, // eor z0.d, z0.d, z4.d
    0x04a43021, // eor z1.d, z1.d, z4.d
    0x04a43042, // eor z2.d, z2.d, z4.d
    0x04a43063, // eor z3.d, z3.d, z4.d
    0xc120b829, // umin { z8.b - z11.b }, { z8.b - z11.b }, { z0.b - z3.b }
    0xf10004a5, // subs x5, x5, #0x1
    0x54ffff01, // b.ne 0x44 <ltmp0+0x44>
    0x040b0128, // umin z8.b, p0/m, z8.b, z9.b
    0x040b016a, // umin z10.b, p0/m, z10.b, z11.b
    0x040b0148, // umin z8.b, p0/m, z8.b, z10.b
    0x25008101, // cmpeq p1.b, p0/z, z8.b, #0x0
    0x54000081, // b.ne 0x88 <ltmp0+0x88>
    0x91400863, // add x3, x3, #0x2, lsl #12 ; =0x2000
    0xf10004e7, // subs x7, x7, #0x1
    0x54fffd41, // b.ne 0x2c <ltmp0+0x2c>
    0xcb030025, // sub x5, x1, x3
    0xd348fca5, // lsr x5, x5, #8
    0xb4000245, // cbz x5, 0xd8 <ltmp0+0xd8>
    0x8b030006, // add x6, x0, x3
    0x858040c0, // ldr z0, [x6]
    0x858044c1, // ldr z1, [x6, #0x1, mul vl]
    0x858048c2, // ldr z2, [x6, #0x2, mul vl]
    0x85804cc3, // ldr z3, [x6, #0x3, mul vl]
    0x04a43000, // eor z0.d, z0.d, z4.d
    0x04a43021, // eor z1.d, z1.d, z4.d
    0x04a43042, // eor z2.d, z2.d, z4.d
    0x04a43063, // eor z3.d, z3.d, z4.d
    0x040b0020, // umin z0.b, p0/m, z0.b, z1.b
    0x040b0062, // umin z2.b, p0/m, z2.b, z3.b
    0x040b0040, // umin z0.b, p0/m, z0.b, z2.b
    0x25008001, // cmpeq p1.b, p0/z, z0.b, #0x0
    0x54000161, // b.ne 0xf4 <ltmp0+0xf4>
    0x91040063, // add x3, x3, #0x100
    0xf10004a5, // subs x5, x5, #0x1
    0x54fffe01, // b.ne 0x94 <ltmp0+0x94>
    0x25211c60, // whilelo p0.b, x3, x1
    0x540003c0, // b.eq 0x154 <ltmp0+0x154>
    0xa4034000, // ld1b { z0.b }, p0/z, [x0, x3]
    0x2404a001, // cmpeq p1.b, p0/z, z0.b, z4.b
    0x540002e1, // b.ne 0x144 <ltmp0+0x144>
    0x91010063, // add x3, x3, #0x40
    0x17fffffa, // b 0xd8 <ltmp0+0xd8>
    0x858040c0, // ldr z0, [x6]
    0x858044c1, // ldr z1, [x6, #0x1, mul vl]
    0x858048c2, // ldr z2, [x6, #0x2, mul vl]
    0x85804cc3, // ldr z3, [x6, #0x3, mul vl]
    0x2404a001, // cmpeq p1.b, p0/z, z0.b, z4.b
    0x2404a022, // cmpeq p2.b, p0/z, z1.b, z4.b
    0x2404a043, // cmpeq p3.b, p0/z, z2.b, z4.b
    0x2404a064, // cmpeq p4.b, p0/z, z3.b, z4.b
    0x2550c020, // ptest p0, p1.b
    0x54000161, // b.ne 0x144 <ltmp0+0x144>
    0x91010063, // add x3, x3, #0x40
    0x25824841, // mov p1.b, p2.b
    0x2550c020, // ptest p0, p1.b
    0x540000e1, // b.ne 0x144 <ltmp0+0x144>
    0x91010063, // add x3, x3, #0x40
    0x25834c61, // mov p1.b, p3.b
    0x2550c020, // ptest p0, p1.b
    0x54000061, // b.ne 0x144 <ltmp0+0x144>
    0x91010063, // add x3, x3, #0x40
    0x25845081, // mov p1.b, p4.b
    0x25904022, // brkb p2.b, p0/z, p1.b
    0x25208045, // cntp x5, p0, p2.b
    0x8b050060, // add x0, x3, x5
    0x14000002, // b 0x158 <ltmp0+0x158>
    0xaa0103e0, // mov x0, x1
    0xd503427f, // smstop sm
    0x6d433fee, // ldp d14, d15, [sp, #0x30]
    0x6d4237ec, // ldp d12, d13, [sp, #0x20]
    0x6d412fea, // ldp d10, d11, [sp, #0x10]
    0x6cc427e8, // ldp d8, d9, [sp], #0x40
    0xd65f03c0, // ret
};
// SME2 includes ZT0 LUTI4 independently of FEAT_LUT and SME_LUTv2.
// Mask each byte, shift each pair right four and OR to pack adjacent
// nibbles into even bytes. UZP1 gathers those bytes from two vectors for one paired LUTI4.
const cls = [_]u32{
    0x6dbc27e8, // stp d8, d9, [sp, #-0x40]!
    0x6d012fea, // stp d10, d11, [sp, #0x10]
    0x6d0237ec, // stp d12, d13, [sp, #0x20]
    0x6d033fee, // stp d14, d15, [sp, #0x30]
    0xd503477f, // smstart
    0xe11f8060, // ldr zt0, [x3]
    0xd348fc24, // lsr x4, x1, #8
    0xb40003c4, // cbz x4, 0x94 <ltmp0+0x94>
    0x85804000, // ldr z0, [x0]
    0x85804401, // ldr z1, [x0, #0x1, mul vl]
    0x85804802, // ldr z2, [x0, #0x2, mul vl]
    0x85804c03, // ldr z3, [x0, #0x3, mul vl]
    0x05800660, // and z0.b, z0.b, #0xf
    0x043c9404, // lsr z4.h, z0.h, #0x4
    0x04643000, // orr z0.d, z0.d, z4.d
    0x05800661, // and z1.b, z1.b, #0xf
    0x043c9425, // lsr z5.h, z1.h, #0x4
    0x04653021, // orr z1.d, z1.d, z5.d
    0x05800662, // and z2.b, z2.b, #0xf
    0x043c9446, // lsr z6.h, z2.h, #0x4
    0x04663042, // orr z2.d, z2.d, z6.d
    0x05800663, // and z3.b, z3.b, #0xf
    0x043c9467, // lsr z7.h, z3.h, #0x4
    0x04673063, // orr z3.d, z3.d, z7.d
    0x05216800, // uzp1 z0.b, z0.b, z1.b
    0x05236842, // uzp1 z2.b, z2.b, z3.b
    0xc08a4000, // luti4 { z0.b, z1.b }, zt0, z0[0]
    0xc08a4042, // luti4 { z2.b, z3.b }, zt0, z2[0]
    0xe5804040, // str z0, [x2]
    0xe5804441, // str z1, [x2, #0x1, mul vl]
    0xe5804842, // str z2, [x2, #0x2, mul vl]
    0xe5804c43, // str z3, [x2, #0x3, mul vl]
    0x91040000, // add x0, x0, #0x100
    0x91040042, // add x2, x2, #0x100
    0xd1040021, // sub x1, x1, #0x100
    0xf1000484, // subs x4, x4, #0x1
    0x54fffc81, // b.ne 0x20 <ltmp0+0x20>
    0x25211c80, // whilelo p0.b, x4, x1
    0x54000140, // b.eq 0xc0 <ltmp0+0xc0>
    0xa4044000, // ld1b { z0.b }, p0/z, [x0, x4]
    0x05800660, // and z0.b, z0.b, #0xf
    0x043c9404, // lsr z4.h, z0.h, #0x4
    0x04643000, // orr z0.d, z0.d, z4.d
    0x05206800, // uzp1 z0.b, z0.b, z0.b
    0xc0ca0000, // luti4 z0.b, zt0, z0[0]
    0xe4044040, // st1b { z0.b }, p0, [x2, x4]
    0x91010084, // add x4, x4, #0x40
    0x17fffff6, // b 0x94 <ltmp0+0x94>
    0xd503467f, // smstop
    0x6d433fee, // ldp d14, d15, [sp, #0x30]
    0x6d4237ec, // ldp d12, d13, [sp, #0x20]
    0x6d412fea, // ldp d10, d11, [sp, #0x10]
    0x6cc427e8, // ldp d8, d9, [sp], #0x40
    0xd65f03c0, // ret
};

test "ZT0 LUTI4 and NEON classify every nibble" {
    if (!hasSme2()) return error.SkipZigTest;
    const kernel = try emitSme2ByteClassScan();
    defer kernel.deinit();
    var input: [273]u8 = undefined;
    for (&input, 0..) |*b, i| b.* = @truncate(i);
    var output: [273]u8 = undefined;
    var expected: [273]u8 = undefined;
    scalarByteClassScan(&input, input.len, &expected);
    kernel.run(&input, input.len, &output);
    try std.testing.expectEqualSlices(u8, &expected, &output);
    neonByteClassScan(&input, input.len, &output);
    try std.testing.expectEqualSlices(u8, &expected, &output);
}

/// One bit per source byte, low bit first. Candidates only, independent
/// of quote escapes, comment nesting and lexical state across blocks.
pub const Masks = extern struct { newline: u64, quote: u64, brace: u64, comment: u64 };

pub fn scalarScan(src: []const u8, out: []Masks) void {
    for (out[0 .. std.math.divCeil(usize, src.len, 64) catch unreachable], 0..) |*mask, i| {
        mask.* = .{ .newline = 0, .quote = 0, .brace = 0, .comment = 0 };
        const rest = src[i * 64 ..];
        for (rest[0..@min(64, rest.len)], 0..) |b, j| {
            const bit = @as(u64, 1) << @intCast(j);
            switch (b) {
                '\n' => mask.newline |= bit,
                '"' => mask.quote |= bit,
                '{', '}' => mask.brace |= bit,
                '/', '*' => mask.comment |= bit,
                else => {},
            }
        }
    }
}

inline fn bits(v: V, comptime b: u8) u16 {
    return @bitCast(v == @as(V, @splat(b)));
}

pub fn neonScan(src: []const u8, out: []Masks) void {
    if (comptime builtin.cpu.arch.endian() != .little) return scalarScan(src, out);
    for (out[0 .. src.len / 64], 0..) |*mask, i| {
        var m = Masks{ .newline = 0, .quote = 0, .brace = 0, .comment = 0 };
        inline for (0..4) |j| {
            const v: V = src[i * 64 + j * 16 ..][0..16].*;
            m.newline |= @as(u64, bits(v, '\n')) << (j * 16);
            m.quote |= @as(u64, bits(v, '"')) << (j * 16);
            m.brace |= @as(u64, bits(v, '{') | bits(v, '}')) << (j * 16);
            m.comment |= @as(u64, bits(v, '/') | bits(v, '*')) << (j * 16);
        }
        mask.* = m;
    }
    scalarScan(src[src.len / 64 * 64 ..], out[src.len / 64 ..]);
}

pub const Structural = struct {
    page: JitPage,
    pub fn init() !Structural {
        if (try streamingLength() != 64) return error.UnsupportedSvl;
        return .{ .page = try JitPage.init(&structural) };
    }
    pub fn deinit(self: Structural) void {
        self.page.deinit();
    }
    pub fn scan(self: Structural, src: []const u8, out: []Masks) void {
        if (src.len == 0) return;
        const dst = out[0 .. 1 + (src.len - 1) / 64];
        const call: *const fn ([*]const u8, usize, [*]Masks) callconv(.c) void = @ptrCast(self.page.bytes.ptr);
        call(src.ptr, src.len, dst.ptr);
    }
};

// Reuse the ABI save/restore around streaming mode. SVL=64 makes each
// predicate store exactly one u64. WHILELO masks the final partial load.
const structural = probe[0..5].* ++ [_]u32{
    0x2538c441, // mov z1.b,#34
    0x2538cf62, // mov z2.b,#123
    0x2538cfa3, // mov z3.b,#125
    0x2538c5e4, // mov z4.b,#47
    0x2538c545, // mov z5.b,#42
    0xd2800003, // mov x3,#0
    0x25211c60, // loop: whilelo p0.b,x3,x1
    0xa4034000, // ld1b {z0.b},p0/z,[x0,x3]
    0x250a8001, // cmpeq p1.b,p0/z,z0.b,#10
    0x2401a002, // cmpeq p2.b,p0/z,z0.b,z1.b
    0x2402a003, // cmpeq p3.b,p0/z,z0.b,z2.b
    0x2403a004, // cmpeq p4.b,p0/z,z0.b,z3.b
    0x2404a005, // cmpeq p5.b,p0/z,z0.b,z4.b
    0x2405a006, // cmpeq p6.b,p0/z,z0.b,z5.b
    0x25844063, // orr p3.b,p0/z,p3.b,p4.b
    0x258640a5, // orr p5.b,p0/z,p5.b,p6.b
    0xe5800041, // str p1,[x2]
    0xe5800442, // str p2,[x2,#1,mul vl]
    0xe5800843, // str p3,[x2,#2,mul vl]
    0xe5800c45, // str p5,[x2,#3,mul vl]
    0x91008042, // add x2,x2,#32
    0x91010063, // add x3,x3,#64
    0xeb01007f, // cmp x3,x1
    0x54fffde3, // b.lo loop
} ++ probe[6..].*;

test "structural candidates all tail lengths" {
    var s: [210]u8 = undefined;
    for (&s, 0..) |*b, i| b.* = "\n{}\"/*x"[i % 7];
    const kernel = if (hasSme2()) try Structural.init() else null;
    defer if (kernel) |k| k.deinit();
    for (0..s.len + 1) |n| {
        var expected: [4]Masks = undefined;
        var actual: [4]Masks = undefined;
        const blocks = (n + 63) / 64;
        scalarScan(s[0..n], &expected);
        neonScan(s[0..n], &actual);
        try std.testing.expectEqualSlices(Masks, expected[0..blocks], actual[0..blocks]);
        if (kernel) |k| {
            @memset(std.mem.asBytes(&actual), 255);
            k.scan(s[0..n], &actual);
            try std.testing.expectEqualSlices(Masks, expected[0..blocks], actual[0..blocks]);
        }
    }
}

test "fast.simd_lex Apple M5 Max SME2p1 MTE4 SHA3 CRC32 and 512-bit SVL" {
    if (comptime !supported) return error.SkipZigTest;
    var brand: [128]u8 = undefined;
    var len: usize = brand.len;
    if (std.c.sysctlbyname("machdep.cpu.brand_string", &brand, &len, null, 0) != 0)
        return error.CpuBrandUnavailable;
    if (!std.mem.eql(u8, std.mem.sliceTo(brand[0..len], 0), "Apple M5 Max")) return error.SkipZigTest;

    const features = cpu_features.native();
    try std.testing.expect(hasSme2());
    try std.testing.expect(features.sme2p1);
    try std.testing.expect(hasMte4TagIsolationHardware());
    try std.testing.expect(features.sha3);
    try std.testing.expect(features.crc32);
    try std.testing.expect(features.cssc and features.hbc);
    try std.testing.expectEqual(@as(u24, 65536), features.l1d_bytes);
    try std.testing.expectEqual(@as(u8, 6), features.perflevel0_cpus);
    try std.testing.expectEqual(@as(usize, 64), try streamingLength());
}

test "fast.simd_lex SME2p1 512-bit streaming SVE ASCII byte scan benchmark" {
    if (!hasSme2() or !cpu_features.native().sme2p1) return error.SkipZigTest;
    if (try streamingLength() != 64) return error.SkipZigTest;
    const now = @import("platform.zig").now;
    const kernel = try emitSme2Memchr256();
    defer kernel.deinit();

    // Exercise the bulk loop and a predicated tail, keeping the input hot.
    var input: [32 * 1024 + 37]u8 align(128) = @splat('a');
    input[input.len - 1] = '\n';
    const expected = scalarMemchr(&input, input.len, '\n');
    try std.testing.expectEqual(expected, kernel.run(&input, input.len, '\n'));
    const iterations = 1024;
    var sum: usize = 0;
    const start = now();
    for (0..iterations) |_| sum += kernel.run(&input, input.len, '\n');
    const ns = now() - start;
    try std.testing.expectEqual(expected * iterations, sum);
    try std.testing.expect(ns > 0);
    std.debug.print("\nSME2p1 512-bit ASCII scan {d:.2} GB/s\n", .{
        @as(f64, input.len * iterations) / @as(f64, @floatFromInt(ns)),
    });
}
