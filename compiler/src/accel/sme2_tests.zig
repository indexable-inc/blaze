const std = @import("std");
const sme = @import("sme2_512bit.zig");
const metal = @import("metal_zerocopy.zig");
const testing = std.testing;
const print = std.debug.print;
const mib = 1024 * 1024;

const now = @import("platform.zig").now;

test "M5 Max streaming vector length" {
    try testing.expect(sme.hasSme2());
    try testing.expectEqual(@as(usize, 2), try sme.memchr("abcabc", 'c'));
    try testing.expectEqual(@as(usize, 64), sme.probeSvlBytes());
}

test "memchr across every alignment, length, and first match" {
    var kernel = try sme.emitSme2Memchr256();
    defer kernel.deinit();
    var storage: [576]u8 align(64) = undefined;
    for (0..64) |offset| {
        const needle: u8 = @truncate(offset * 73);
        @memset(&storage, ~needle);
        for (0..513) |len| {
            const data = storage[offset..][0..len];
            // A hit just outside the slice must not affect the result.
            storage[offset + len] = needle;
            try testing.expectEqual(sme.scalarMemchr(data.ptr, len, needle), kernel.run(data.ptr, len, needle));
            storage[offset + len] = ~needle;
            for (data, 0..) |*byte, i| {
                byte.* = needle;
                const first = sme.scalarMemchr(data.ptr, len, needle);
                try testing.expectEqual(first, kernel.run(data.ptr, len, needle));
                if (i + 1 < len) {
                    data[len - 1] = needle;
                    try testing.expectEqual(first, kernel.run(data.ptr, len, needle));
                    data[len - 1] = ~needle;
                }
                byte.* = ~needle;
            }
        }
    }
}

test "memchr reduction rejects disjoint nonzero differences and preserves vector order" {
    var kernel = try sme.emitSme2Memchr256();
    defer kernel.deinit();
    var data: [2 * 8192 + 257]u8 = undefined;
    for (0..256) |n| {
        const needle: u8 = @intCast(n);
        for (&data, 0..) |*byte, i| byte.* = needle ^ (@as(u8, 1) << @as(u3, @truncate(i / 64)));
        try testing.expectEqual(data.len, kernel.run(&data, data.len, needle));
        // Later vectors have hits in earlier lanes, including the final tail.
        for ([_]usize{ 16640, 16384, 16383, 12345, 8193, 8192, 8191, 1024, 960, 897, 834, 771, 767, 0 }) |index| {
            data[index] = needle;
            try testing.expectEqual(index, kernel.run(&data, data.len, needle));
        }
    }
}

test "byte classes across all values, alignments and tails" {
    var kernel = try sme.emitSme2ByteClassScan();
    defer kernel.deinit();
    var input: [576]u8 align(64) = undefined;
    var expected: [640]u8 align(64) = undefined;
    var actual: [640]u8 align(64) = undefined;
    for (&input, 0..) |*b, i| b.* = @truncate(i * 137);
    for (0..64) |offset| {
        const src = input[offset..].ptr;
        const start = 64 - offset;
        for (0..514) |len| {
            @memset(&expected, 0xab);
            @memset(&actual, 0xab);
            sme.scalarByteClassScan(src, len, expected[start..].ptr);
            kernel.run(src, len, actual[start..].ptr);
            try testing.expectEqualSlices(u8, &expected, &actual);
            @memset(&actual, 0xab);
            sme.neonByteClassScan(src, len, actual[start..].ptr);
            try testing.expectEqualSlices(u8, &expected, &actual);
        }
    }
}

// One warm-up then median latency. The memory barrier keeps repeated
// read-only searches and repeated writes observable to the optimizer.
fn medianNs(comptime func: anytype, args: anytype) f64 {
    const samples = if (@import("builtin").mode == .fast) 11 else 5;
    var times: [samples]u64 = undefined;
    for (0..times.len + 1) |i| {
        asm volatile ("" ::: .{ .memory = true });
        const start = now();
        const result = @call(.auto, func, args);
        if (@TypeOf(result) != void) std.mem.doNotOptimizeAway(result);
        asm volatile ("" ::: .{ .memory = true });
        const elapsed = now() - start;
        if (i != 0) times[i - 1] = elapsed;
    }
    std.mem.sort(u64, &times, {}, std.sort.asc(u64));
    return @floatFromInt(times[times.len / 2]);
}

fn rate(comptime func: anytype, args: anytype) f64 {
    return @as(f64, @floatFromInt(args[args.len - 2])) / medianNs(func, args);
}

fn report(name: []const u8, len: usize, scalar: f64, neon: f64, stream: f64) void {
    print("\n{s} {d} MiB input GB/s  scalar {d:.2}  NEON {d:.2}  SME2 {d:.2}  SME2/scalar {d:.2}x  SME2/NEON {d:.2}x", .{ name, len / mib, scalar, neon, stream, stream / scalar, stream / neon });
}

test "streaming vs NEON and scalar" {
    var search = try sme.emitSme2Memchr256();
    defer search.deinit();
    var classify = try sme.emitSme2ByteClassScan();
    defer classify.deinit();
    const alloc = testing.allocator;
    const input = try alloc.alloc(u8, 32 * mib);
    defer alloc.free(input);
    const out = try alloc.alloc(u8, input.len);
    defer alloc.free(out);
    for (input, 0..) |*b, i| b.* = @intCast(i % 255);
    for ([_]usize{ 4 * mib, 32 * mib }) |len| {
        const needle: u8 = 255;
        const find = .{ input.ptr, len, needle };
        const scan = .{ input.ptr, len, out.ptr };
        try testing.expectEqual(len, @call(.auto, sme.neonMemchr64, find));
        try testing.expectEqual(len, search.run(input.ptr, len, needle));
        report("memchr miss", len, rate(sme.scalarMemchr, find), rate(sme.neonMemchr64, find), rate(@TypeOf(search).run, .{search} ++ find));
        const scalar = rate(sme.scalarByteClassScan, scan);
        const neon = rate(sme.neonByteClassScan, scan);
        const stream = rate(@TypeOf(classify).run, .{classify} ++ scan);
        report("byte class", len, scalar, neon, stream);
        print("  SME2 R+W {d:.2} GB/s", .{2 * stream});
    }
    print("\n", .{});
}

fn gpuReport(name: []const u8, m: anytype) void {
    print("\n{s} dispatch {d:.4} ms  GPU {d:.4} ms  total {d:.4} ms  GPU input {d:.2} GB/s  R+W {d:.2} GB/s  CPU 1 thread {d:.4} ms ({d:.2}x)  {d} threads {d:.4} ms ({d:.2}x)", .{
        name, m.dispatch_ms, m.gpu_ms, m.total_ms, m.throughput_gbps, m.traffic_gbps, m.single_ms, m.single_ms / m.total_ms, m.threads, m.multi_ms, m.multi_ms / m.total_ms,
    });
}

test "Metal shared buffers vs CPU, partial groups and 64 MiB" {
    var ctx = try metal.MetalContext.init();
    defer ctx.deinit();
    try testing.expect(ctx.device_name.len > 0);
    print("\n{s}  MSL compile {d:.3} ms  speedups vs warm wall time", .{ ctx.device_name, ctx.compile_ms });
    for ([_]usize{ 4, 68, 16452, 64 * mib }) |size| {
        const m = try ctx.benchmark(testing.allocator, size);
        print("\n{d} bytes", .{size});
        gpuReport("byte_scan_64", m.scan);
        gpuReport("hash_mix_u32", m.hash);
    }
    print("\n", .{});
}

test "bulk workspace masks and BLAKE3 warm median GB/s" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64 or builtin.mode != .fast) return error.SkipZigTest;
    if (!sme.hasSme2() or sme.probeSvlBytes() != 64) return error.SkipZigTest;

    var stream = try sme.Structural.init();
    defer stream.deinit();
    var ctx = try metal.MetalContext.init();
    defer ctx.deinit();
    const alloc = std.heap.page_allocator;
    const input = try alloc.alloc(u8, 64 * mib);
    defer alloc.free(input);
    const reference = try alloc.alloc(sme.Masks, input.len / 64);
    defer alloc.free(reference);
    const scratch = try alloc.alloc(sme.Masks, reference.len);
    defer alloc.free(scratch);

    // Vary line lengths and chunk contents so reordering blocks is observable.
    var offset: usize = 0;
    while (input.len - offset >= 128) {
        const line = try std.fmt.bufPrint(input[offset..], "fn f{d}() {{ /* range */ log(\"item {x}\"); }} // generated\n", .{ offset, offset });
        offset += line.len;
    }
    @memset(input[offset..], ' ');

    const Path = enum { scalar, neon, sme2, metal_scan, cpu_blake3, metal_blake3 };
    print("\n{s} warm median wall GB/s (5 samples, including dispatch and completion)\n", .{ctx.device_name});
    for ([_]usize{ 1, 16, 64 }) |size| {
        const src = input[0 .. size * mib];
        const expected = reference[0 .. src.len / 64];
        const actual = scratch[0..expected.len];
        var digest: [32]u8 = undefined;
        var gpu_digest: [32]u8 = undefined;
        print("{d} MiB", .{size});
        inline for (comptime std.meta.tags(Path)) |path| {
            @memset(std.mem.sliceAsBytes(actual), 0xab);
            var times: [5]u64 = undefined;
            for (0..times.len + 1) |i| {
                asm volatile ("" ::: .{ .memory = true });
                const start = now();
                switch (path) {
                    .scalar => sme.scalarScan(src, expected),
                    .neon => sme.neonScan(src, actual),
                    .sme2 => stream.scan(src, actual),
                    .metal_scan => try ctx.scan(src, actual),
                    .cpu_blake3 => std.crypto.hash.Blake3.hash(src, &digest, .{}),
                    .metal_blake3 => gpu_digest = try ctx.blake3(src),
                }
                asm volatile ("" ::: .{ .memory = true });
                const elapsed = now() - start;
                if (i != 0) times[i - 1] = elapsed;
                switch (path) {
                    .scalar, .cpu_blake3 => {},
                    .neon, .sme2, .metal_scan => try testing.expectEqualSlices(u8, std.mem.sliceAsBytes(expected), std.mem.sliceAsBytes(actual)),
                    .metal_blake3 => try testing.expectEqualSlices(u8, &digest, &gpu_digest),
                }
            }
            std.mem.sort(u64, &times, {}, std.sort.asc(u64));
            const gbps = @as(f64, @floatFromInt(src.len)) / @as(f64, @floatFromInt(times[times.len / 2]));
            print("  {s} {d:.3}", .{ @tagName(path), gbps });
        }
        print("\n", .{});
    }
}

const Matrix = @import("../sema/trait_index.zig").SupertraitMatrix;

fn batch(comptime func: anytype, args: anytype, count: usize) void {
    for (0..count) |_| {
        @call(.auto, func, args);
        asm volatile ("" ::: .{ .memory = true });
    }
}

fn closeBatch(comptime func: anytype, seed: *const Matrix, count: usize) void {
    for (0..count) |_| {
        var m = seed.*;
        func(&m);
        std.mem.doNotOptimizeAway(&m);
    }
}

// zig build test-bench -Dfilter="M5 tile" -Doptimize=ReleaseFast
test "M5 tile warm throughput and closure latency" {
    if (!sme.hasTile() or !@import("../cpu_features.zig").native().sha3) return error.SkipZigTest;
    var rng = std.Random.DefaultPrng.init(42);
    var src: sme.Tile = undefined;
    var dst: sme.Tile = undefined;
    rng.random().bytes(std.mem.asBytes(&src));
    const scalar = medianNs(batch, .{ sme.transposeScalar, .{ &dst, &src }, 256 });
    const za = medianNs(batch, .{ sme.transpose64x64Za, .{ &dst, &src }, 256 });
    print("\n64x64 input GB/s scalar {d:.2} ZA {d:.2}\n", .{ mib / scalar, mib / za });
    inline for (.{ .sparse, .dense }) |shape| {
        const seed = @import("../sema/trait_index.zig").testMatrix(rng.random(), shape);
        const before = medianNs(closeBatch, .{ Matrix.closeScalar, &seed, 32 }) / 32;
        const after = medianNs(closeBatch, .{ Matrix.close, &seed, 32 }) / 32;
        print("128 traits {s} ns incl reset scalar {d:.1} SME2 {d:.1}\n", .{ @tagName(shape), before, after });
    }
    var state: sme.GState = undefined;
    var msg: sme.GMessage = undefined;
    rng.random().bytes(std.mem.asBytes(&state));
    rng.random().bytes(std.mem.asBytes(&msg));
    const ns = medianNs(batch, .{ sme.blake3G4xSha3, .{ &state, &msg }, 32768 });
    print("SHA3 G4x message GB/s {d:.2}\n", .{mib / ns});
}
