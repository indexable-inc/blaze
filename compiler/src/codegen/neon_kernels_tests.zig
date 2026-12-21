const std = @import("std");
const builtin = @import("builtin");
const K = @import("neon_kernels.zig");
const JitCode = K.JitCode;
const E = K.NeonEnc;
const eq = std.testing.expectEqual;
const NOT_FOUND = K.NOT_FOUND;
const alloc = std.testing.allocator;
const clock_gettime_nsec_np = @import("../store/os_fast.zig").clock_gettime_nsec_np;
test "NEON immediate encodings" {
    try std.testing.expectEqual(0x4f305464, E.shl4S(4, 3, 16));
    try std.testing.expectEqual(0x6f2c0425, E.ushr4S(5, 1, 20));
    try std.testing.expectEqual(0x4cdf2060, E.ld1_4x16b_post64(0, 3));
    try std.testing.expectEqual(0x4c9f2060, E.st1_4x16b_post64(0, 3));
}

test "first match at every position and alignment" {
    if (!K.supports_jit) return error.SkipZigTest;
    var words: [K.MEMCHR64_MIN_WORDS]u32 = undefined;
    const jit = try JitCode.init(K.emitNeonMemchr64(&words));
    defer jit.deinit();
    const search = jit.entry(K.MemchrFn);
    var data: [144]u8 align(16) = undefined;
    for ([_]u8{ 0, 255, 93 }) |needle| {
        for (0..16) |off| {
            for (0..129) |len| {
                const bytes = data[off..][0..len];
                @memset(bytes, ~needle);
                try std.testing.expectEqual(NOT_FOUND, search(bytes.ptr, len, needle));
                for (bytes, 0..) |*byte, pos| {
                    byte.* = needle;
                    try std.testing.expectEqual(pos, search(bytes.ptr, len, needle));
                    byte.* = ~needle;
                }
                // Keep later matches in place while walking backwards.
                var i = len;
                while (i != 0) {
                    i -= 1;
                    bytes[i] = needle;
                    try std.testing.expectEqual(i, search(bytes.ptr, len, needle));
                    bytes[i] = needle;
                }
            }
        }
    }
}

fn reference(state: *[16]u32, rounds: usize) void {
    for (0..4) |i| {
        var a = state[i];
        var b = state[i + 4];
        var c = state[i + 8];
        var d = state[i + 12];
        for (0..rounds) |_| {
            a +%= b;
            d = std.math.rotl(u32, d ^ a, 16);
            c +%= d;
            b = std.math.rotl(u32, b ^ c, 12);
            a +%= b;
            d = std.math.rotl(u32, d ^ a, 8);
            c +%= d;
            b = std.math.rotl(u32, b ^ c, 7);
        }
        state[i] = a;
        state[i + 4] = b;
        state[i + 8] = c;
        state[i + 12] = d;
    }
}

const seed = [16]u32{ 0, 1, 0xffffffff, 0x80000000, 3, 0xfffffffe, 4, 0x12345678, 6, 7, 8, 9, 10, 11, 12, 13 };
test "parallel quarter rounds match wrapping scalar arithmetic" {
    if (!K.supports_jit) return error.SkipZigTest;
    var words: [32]u32 = undefined;
    const jit = try JitCode.init(K.emitNeonVecAddXor4x32(&words));
    defer jit.deinit();
    for ([_][16]u32{ seed, @splat(0xffffffff), @splat(0) }) |input| {
        for ([_]usize{ 0, 1, 2, 10, 20, 100 }) |n| {
            var expected = input;
            var actual = input;
            reference(&expected, n);
            jit.entry(K.VecAddXor4x32Fn)(&actual, n);
            try std.testing.expectEqualSlices(u32, &expected, &actual);
        }
    }
}

fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
fn report(comptime tag: []const u8, bytes: usize, neon: u64, scalar: u64) !void {
    const size: f64 = @floatFromInt(bytes);
    const rate = size / @as(f64, @floatFromInt(neon));
    const slow = size / @as(f64, @floatFromInt(scalar));
    std.debug.print("[" ++ tag ++ "] NEON {d:.2} GB/s vs scalar {d:.2} GB/s ({d:.2}x)\n", .{ rate, slow, rate / slow });
    if (builtin.mode == .fast) try std.testing.expect(rate > 1.2 * slow);
}

test "quarter round throughput in state bytes per round" {
    if (!K.supports_jit) return error.SkipZigTest;
    var words: [32]u32 = undefined;
    const jit = try JitCode.init(K.emitNeonVecAddXor4x32(&words));
    defer jit.deinit();
    const n = 200_000;
    var actual = seed;
    var expected = seed;
    var neon: u64 = std.math.maxInt(u64);
    var scalar = neon;
    for (0..5) |_| {
        const start = now();
        jit.entry(K.VecAddXor4x32Fn)(&actual, n);
        const mid = now();
        reference(&expected, n);
        const end = now();
        try std.testing.expectEqualSlices(u32, &expected, &actual);
        neon = @min(neon, mid - start);
        scalar = @min(scalar, end - mid);
    }
    try report("NEON_VEC_ADDXOR4X32", 64 * n, neon, scalar);
}

test "prefetch and transfer instructions" {
    for ([_]u12{ 0, 32, 48, 64 }, [_]u32{ 0xf9800060, 0xf9808060, 0xf980c060, 0xf9810060 }) |offset, base| {
        try eq(base, E.prfm(E.PLDL1KEEP, 3, offset));
        try eq(base + 1, E.prfm(E.PLDL1STRM, 3, offset));
        try eq(base + 3, E.prfm(E.PLDL2STRM, 3, offset));
    }
    try eq(0xf9800082, E.prfm(E.PLDL2KEEP, 4, 0));
    try eq(0xf9800091, E.prfm(E.PSTL1STRM, 4, 0));
    try eq(0xad400480, E.ldpQ(0, 1, 4, 0));
    try eq(0xad410c82, E.ldpQ(2, 3, 4, 2));
    try eq(0xad7f8480, E.ldpQ(0, 1, 4, -1));
    try eq(0xac000460, E.stnpQ(0, 1, 3, 0));
    try eq(0xac010c62, E.stnpQ(2, 3, 3, 2));
    try eq(0xac200460, E.stnpQ(0, 1, 3, -64));
    try eq(0x39001c69, E.strb(9, 3, 7));
    try eq(0x6b02013f, E.cmpW(9, 2));
    try eq(0x12001c42, E.andByteW(2, 2));
}

test "memchr2 returns earliest match across blocks and tails" {
    if (!K.supports_jit) return error.SkipZigTest;
    var words: [K.MEMCHR2_64_MIN_WORDS]u32 = undefined;
    const jit = try JitCode.init(K.emitNeonMemchr2_64(&words));
    defer jit.deinit();
    const search = jit.entry(K.Memchr2Fn);
    var data: [144]u8 align(16) = @splat(42);
    for ([_][2]u8{ .{ 0, 255 }, .{ '\n', '\r' }, .{ 255, 255 } }) |pair| {
        const a = pair[0];
        const b = pair[1];
        for (0..17) |off| {
            for (0..129) |len| {
                const bytes = data[off..][0..len];
                try eq(NOT_FOUND, search(bytes.ptr, len, a, b));
                for (bytes, 0..) |*byte, pos| {
                    for (pair, 0..) |needle, i| {
                        byte.* = needle;
                        try eq(pos, search(bytes.ptr, len, a, b));
                        if (pos + 1 < len) {
                            bytes[len - 1] = pair[1 - i];
                            try eq(pos, search(bytes.ptr, len, a, b));
                            bytes[len - 1] = 42;
                        }
                    }
                    byte.* = 42;
                }
            }
        }
    }
}

test "streaming copy preserves destination guards and returns base" {
    if (!K.supports_jit) return error.SkipZigTest;
    var words: [K.MEMCPY_STRM64_MIN_WORDS]u32 = undefined;
    const jit = try JitCode.init(K.emitNeonMemcpyStrm64(&words));
    defer jit.deinit();
    const copy = jit.entry(K.MemcpyFn);
    var src: [272]u8 align(16) = undefined;
    for (&src, 0..) |*b, i| b.* = @intCast(i % 251);
    var dst: [400]u8 align(16) = undefined;
    var expected: [400]u8 = undefined;
    for (0..257) |len| {
        for (0..17) |s| {
            for (64..81) |d| {
                @memset(&dst, 255);
                @memset(&expected, 255);
                @memcpy(expected[d..][0..len], src[s..][0..len]);
                try eq(dst[d..].ptr, copy(dst[d..].ptr, src[s..].ptr, len));
                try std.testing.expectEqualSlices(u8, &expected, &dst);
            }
        }
    }
}

const fast = builtin.mode == .fast;
const mib = 1024 * 1024;
const none = K.Prefetch{ .op = null };
const keep = K.Prefetch{ .op = E.PLDL1KEEP };

noinline fn scalarScan(bytes: []const u8, a: u8, b: ?u8) usize {
    for (bytes, 0..) |v, i| if (v == a or v == b) return i;
    return NOT_FOUND;
}

noinline fn scalarCopy(dst: [*]volatile u8, src: [*]const volatile u8, len: usize) void {
    for (0..len) |i| dst[i] = src[i];
}

const Case = enum {
    scan,
    scan2,
    copy,
    scalar,
    scalar2,
    byte_copy,
    memcpy,
    fn compile(case: Case, pref: K.Prefetch) !?JitCode {
        var words: [K.MEMCHR2_64_MIN_WORDS]u32 = undefined;
        return try JitCode.init(switch (case) {
            .scan => K.emitNeonMemchr64WithPrefetch(&words, pref),
            .scan2 => K.emitNeonMemchr2_64WithPrefetch(&words, pref),
            .copy => K.emitNeonMemcpyStrm64WithPrefetch(&words, pref),
            .scalar, .scalar2, .byte_copy, .memcpy => return null,
        });
    }
    fn run(case: Case, jit: ?JitCode, dst: []u8, src: []const u8, needle: u8) usize {
        switch (case) {
            .scan => return jit.?.entry(K.MemchrFn)(src.ptr, src.len, needle),
            .scan2 => return jit.?.entry(K.Memchr2Fn)(src.ptr, src.len, needle, 255),
            .scalar => return scalarScan(src, needle, null),
            .scalar2 => return scalarScan(src, needle, 255),
            .copy => return @intFromPtr(jit.?.entry(K.MemcpyFn)(dst.ptr, src.ptr, src.len)),
            .byte_copy => scalarCopy(dst.ptr, src.ptr, src.len),
            .memcpy => @memcpy(dst, src),
        }
        return @intFromPtr(dst.ptr);
    }
};

fn throughput(case: Case, pref: K.Prefetch, dst: []u8, src: []const u8) !f64 {
    const jit = try case.compile(pref);
    defer if (jit) |code| code.deinit();
    const copying = case == .copy or case == .byte_copy or case == .memcpy;
    @memset(dst, 0);
    var best: u64 = std.math.maxInt(u64);
    for (0..5) |i| {
        const start = now();
        const result = case.run(jit, dst, src, @intCast(i));
        std.mem.doNotOptimizeAway(dst.ptr);
        best = @min(best, now() - start);
        try eq(if (copying) @intFromPtr(dst.ptr) else NOT_FOUND, result);
        if (copying) try std.testing.expect(std.mem.eql(u8, dst, src));
    }
    const hint = if (pref.op) |op| if (op == E.PLDL1KEEP) "PLDL1KEEP" else "PLDL1STRM" else "none";
    const rate = @as(f64, @floatFromInt(src.len)) / @as(f64, @floatFromInt(best));
    std.debug.print("{d} KiB {s} prefetch={s} {d} B: {d:.2} GB/s\n", .{ src.len / 1024, @tagName(case), hint, if (pref.op != null) pref.lookahead_bytes else 0, rate });
    return rate;
}

test "streaming throughput" {
    if (!K.supports_jit) return error.SkipZigTest;
    const sizes = if (fast) [_]usize{ 4 * mib, 32 * mib } else [_]usize{mib / 4};
    for (sizes) |size| {
        const src = try alloc.alloc(u8, size);
        defer alloc.free(src);
        const dst = try alloc.alloc(u8, size);
        defer alloc.free(dst);
        @memset(src, 42);
        _ = try throughput(.scan, none, dst, src);
        for ([_]u5{ E.PLDL1KEEP, E.PLDL1STRM }) |op| {
            for ([_]u15{ 256, 384, 512 }) |distance| {
                if (op == E.PLDL1STRM and distance == 512) continue;
                _ = try throughput(.scan, .{ .op = op, .lookahead_bytes = distance }, dst, src);
            }
        }
        const scan_strm512 = try throughput(.scan, .{}, dst, src);
        const scalar_rate = try throughput(.scalar, none, dst, src);
        const scan2_rate = try throughput(.scan2, .{}, dst, src);
        const scalar2_rate = try throughput(.scalar2, none, dst, src);
        const copy_rate = try throughput(.copy, .{}, dst, src);
        const byte_copy_rate = try throughput(.byte_copy, none, dst, src);
        _ = try throughput(.memcpy, none, dst, src);
        if (fast) {
            try std.testing.expect(scan_strm512 > 5.0 * scalar_rate);
            try std.testing.expect(scan2_rate > 5.0 * scalar2_rate);
            try std.testing.expect(copy_rate > 5.0 * byte_copy_rate);
        }
    }
}

const Table = [512][128 / @sizeOf(usize)]usize;

fn cycle(table: *Table) void {
    for (table, 0..) |*line, i| line[0] = i;
    var state: u64 = 0x3141592653589793;
    var i = table.len - 1;
    while (i > 0) : (i -= 1) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        std.mem.swap(usize, &table[i][0], &table[state % i][0]);
    }
}

noinline fn chase(table: *const volatile Table) usize {
    var index: usize = 0;
    var sum: usize = 0;
    for (0..512) |_| {
        index = table[index][0];
        sum += index;
    }
    std.mem.doNotOptimizeAway(index);
    return sum;
}

test "L1D first reprobe" {
    if (!K.supports_jit) return error.SkipZigTest;
    const size = if (fast) 16 * mib else mib / 2;
    const rounds = if (fast) 16 else 2;
    const src = try alloc.alloc(u8, size);
    defer alloc.free(src);
    const dst = try alloc.alloc(u8, size);
    defer alloc.free(dst);
    @memset(src, 42);
    @memset(dst, 0);
    var table: Table align(128) = undefined;
    cycle(&table);
    const Trial = struct { label: []const u8, case: ?Case = null, pref: K.Prefetch = .{} };
    for ([_]Trial{
        .{ .label = "hot" },
        .{ .label = "memchr no prefetch", .case = .scan, .pref = none },
        .{ .label = "memchr PLDL1KEEP 512", .case = .scan, .pref = keep },
        .{ .label = "memchr PLDL1STRM 512", .case = .scan },
        .{ .label = "memcpy LDP+STNP PLDL1STRM 512", .case = .copy },
    }) |trial| {
        const jit = if (trial.case) |case| try case.compile(trial.pref) else null;
        defer if (jit) |code| code.deinit();
        var elapsed: u64 = 0;
        for (0..rounds) |_| {
            const warm = chase(&table);
            const result = if (trial.case) |case| case.run(jit, dst, src, 0) else NOT_FOUND;
            const start = now();
            const sum = chase(&table);
            std.mem.doNotOptimizeAway(sum);
            elapsed += now() - start;
            try eq(512 * 511 / 2, warm);
            try eq(warm, sum);
            try eq(if (trial.case == .copy) @intFromPtr(dst.ptr) else NOT_FOUND, result);
        }
        if (trial.case == .copy) try std.testing.expectEqualSlices(u8, src, dst);
        std.debug.print("L1D {s}: {d} ns total ({d} x 512 hops), {d:.3} ns/hop\n", .{ trial.label, elapsed, rounds, @as(f64, @floatFromInt(elapsed)) / (rounds * 512) });
    }
}

test "default prefetch targets the moving pointer and null removes it" {
    inline for (.{ K.emitNeonMemchr64, K.emitNeonMemchr2_64, K.emitNeonMemcpyStrm64 }, .{ K.emitNeonMemchr64WithPrefetch, K.emitNeonMemchr2_64WithPrefetch, K.emitNeonMemcpyStrm64WithPrefetch }, [_]u32{ 0xf9810061, 0xf9810081, 0xf9810081 }) |emit, configured, hint| {
        var words: [96]u32 = undefined;
        var plain: [96]u32 = undefined;
        const code = emit(&words);
        const disabled = configured(&plain, none);
        try eq(disabled.len + 1, code.len);
        try eq(1, std.mem.countScalar(u32, code, hint));
        try eq(0, std.mem.countScalar(u32, disabled, hint));
    }
}
