const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const SsaBuilder = ssa.SsaBuilder;

const gpu = @import("../codegen/gpu/mod.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;
const Kernel = enum { scaledAdd, repeatAdd };

fn gpuKernel(kernel: Kernel) !ssa.Function {
    var b = try SsaBuilder.init(testing.allocator, @tagName(kernel), &.{ .ptr, .ptr, .ptr, .u32 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(3);
    const x = try b.load32(try b.gep(try b.param(0), tid, 4), 0);
    const y = try b.load32(try b.gep(try b.param(1), tid, 4), 0);
    const out = try b.gep(try b.param(2), tid, 4);
    const three = try b.constTyped(.u32, 3);
    if (kernel == .repeatAdd) {
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const zero = try b.constTyped(.u32, 0);
        const one = try b.constTyped(.u32, 1);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, try b.binop(.add, .u32, y, zero));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const sum = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, three), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        try b.writeVar(0, body, try b.binop(.add, .u32, i, one));
        try b.writeVar(1, body, try b.binop(.add, .u32, sum, x));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.store32(out, sum, 0);
    } else {
        const product = try b.binop(.mul, .u32, x, three);
        try b.store32(out, try b.binop(.add, .u32, product, y), 0);
    }
    try b.ret(null);
    return b.finish();
}

test "GPU SSA scaled add and loop emit on all targets" {
    const a = testing.allocator;
    for (meta.tags(Kernel)) |kernel| {
        errdefer debug.print("GPU kernel {s} failed\n", .{@tagName(kernel)});
        var f = try gpuKernel(kernel);
        defer f.deinit(a);
        if (kernel == .repeatAdd) try testing.expectEqual(4, f.phi_incomings.items.len);
        inline for (comptime meta.tags(gpu.GpuTarget)) |target| {
            const bytes = try gpu.emitKernel(a, &f, target);
            defer a.free(bytes);
            switch (target) {
                .spirv => {
                    try gpu.validateSpirv(bytes);
                    try testing.expectEqual(0x07230203, mem.readInt(u32, bytes[0..4], .little));
                    try testing.expectEqual(0x00010600, mem.readInt(u32, bytes[4..8], .little));
                    const words = mem.bytesAsSlice(u32, bytes);
                    var cursor: usize = 5;
                    while (cursor < words.len and words[cursor] & 65535 != 251) cursor += words[cursor] >> 16;
                    try testing.expect(cursor + 2 < words.len);
                    const default_label = words[cursor + 2];
                    words[cursor + 2] = 18; // Loop merge cannot double as a switch case.
                    try testing.expectError(error.InvalidSpirv, gpu.validateSpirv(bytes));
                    words[cursor + 2] = default_label;
                    @memset(bytes[20..24], 0);
                    try testing.expectError(error.InvalidSpirv, gpu.validateSpirv(bytes));
                },
                .metal_msl, .wgsl, .nvidia_ptx => {
                    const marker = switch (target) {
                        .metal_msl => "kernel void ",
                        .wgsl => "@compute @workgroup_size(64)",
                        .nvidia_ptx => ".version 8.4",
                        .spirv => unreachable,
                    };
                    try testing.expect(mem.find(u8, bytes, marker) != null);
                    if (target == .nvidia_ptx) try testing.expect(mem.find(u8, bytes, "mad.wide.u32") != null);
                    try testing.expect(mem.find(u8, bytes, f.name) != null);
                },
            }
        }
    }
}

test "GPU SSA refuses host operations before target selection" {
    var f = try gpuKernel(.scaledAdd);
    defer f.deinit(testing.allocator);
    for ([_]ssa.Op{ .syscall, .extern_addr }) |op| {
        f.insts.items(.op)[1] = op;
        for (meta.tags(gpu.GpuTarget)) |t| {
            try testing.expectError(error.UnsupportedGpuOp, gpu.emitKernel(testing.allocator, &f, t));
        }
    }
}

test "GPU SSA live Metal zero-copy parity" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const n = 1 << 20;
    const pages = heap.page_allocator;
    const x = try pages.alloc(u32, n);
    defer pages.free(x);
    const y = try pages.alloc(u32, n);
    defer pages.free(y);
    const out = try pages.alloc(u32, n);
    defer pages.free(out);
    for (x, y, 0..) |*p, *q, i| {
        p.* = @as(u32, @intCast(i)) *% 0x9e3779b9;
        q.* = @as(u32, @intCast(i)) ^ 0xcafebabe;
    }
    const a = testing.allocator;
    for (meta.tags(Kernel)) |kernel| {
        errdefer debug.print("GPU kernel {s} failed\n", .{@tagName(kernel)});
        var f = try gpuKernel(kernel);
        defer f.deinit(a);
        const source = try gpu.emitKernel(a, &f, .metal_msl);
        defer a.free(source);
        @memset(out, 0);
        const us = try gpu.msl.run(
            a,
            testing.io,
            source,
            f.name,
            &.{ mem.sliceAsBytes(x), mem.sliceAsBytes(y), mem.sliceAsBytes(out) },
            n,
        );
        for (x, y, out) |p, q, r| try testing.expectEqual(p *% 3 +% q, r);
        debug.print("Metal {s} {d}/{d} elements, {d:.2} us, {d:.2} GB/s\n", .{
            f.name,               n, n, us,
            n * 12 / (us * 1000),
        });
    }
}

test "GPU SSA contended atomic increment" {
    const a = testing.allocator;
    var b = try SsaBuilder.init(a, "countThreads", &.{ .ptr, .u32 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    _ = try b.atomicRmwAdd(.u32, try b.param(0), try b.constTyped(.u32, 1));
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    const ptx = try gpu.emitKernel(a, &f, .nvidia_ptx);
    defer a.free(ptx);
    try testing.expect(mem.find(u8, ptx, "atom.acq_rel.gpu.global.add.u32") != null);
    const source = try gpu.emitKernel(a, &f, .metal_msl);
    defer a.free(source);
    const builtin = @import("builtin");
    if (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64) {
        const page = try heap.page_allocator.alloc(u32, heap.pageSize() / 4);
        defer heap.page_allocator.free(page);
        page[0] = 0;
        _ = try gpu.msl.run(a, testing.io, source, f.name, &.{mem.sliceAsBytes(page)}, 4096);
        try testing.expectEqual(4096, page[0]);
    }
}

test "GPU archive cold and warm" {
    try gpu.archive_cache.benchmark();
}

test "GPU tiles reduction transpose and GEMM" {
    try gpu.tiles.checkTargets();
    try gpu.tiles.benchmark();
}

test "GPU producer consumer fusion" {
    try gpu.fuse.checkTargets();
    try gpu.fuse.benchmark();
}

test "GPU CLI Rust to Metal" {
    try @import("../cli/gpu_cmd.zig").liveTest();
}

test "GPU CLI WGSL maps f32 parameters to separate storage buffers" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const a = testing.allocator;
    const io = testing.io;
    const cli = @import("../cli/gpu_cmd.zig");
    const file = "distance.bl";
    try tmp.dir.writeFile(io, .{ .sub_path = file, .data =
        \\pub fn kernel(x: f32, y: f32, radius: f32) -> f32 {
        \\    (x * x + y * y) / 2.0 - radius * radius
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, file, a);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try testing.expectEqual(0, try cli.command(a, io, &.{ "emit", "--target=wgsl", path }, &out.writer));
    const text = out.written();
    try testing.expectEqual(4, mem.count(u8, text, "@binding("));
    const guard = mem.find(u8, text, "if tid.x >= arrayLength(&buf3) { return; }") orelse return error.MissingMapBounds;
    try testing.expect(guard < (mem.find(u8, text, "= buf") orelse return error.MissingInput));
    for ([_][]const u8{
        "= buf0[",                   "= buf1[",         "= buf2[",
        "buf3[",                     ":f32;",           " * ",
        " + ",                       " / ",             " - ",
        "bitcast<f32>(1073741824u)", "= bitcast<u32>(",
    }) |part|
        try testing.expect(mem.find(u8, text, part) != null);
    try testing.expectEqual(3, mem.count(u8, text, "= bitcast<f32>(v"));
    const len = text.len;
    try testing.expectEqual(0, try cli.command(a, io, &.{ "emit", "--target=wgsl", path }, &out.writer));
    try testing.expectEqualSlices(u8, out.written()[0..len], out.written()[len..]);
}

test "GPU CLI WGSL rejects mixed types and wider arithmetic" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const cli = @import("../cli/gpu_cmd.zig");
    const a = testing.allocator;
    for ([_][]const u8{
        "pub fn kernel(x: f32, y: u32) -> f32 { x }",
        "pub fn kernel(x: f64) -> f64 { x * x }",
        "pub fn kernel(x: f32) -> u32 { 0 }",
        "pub fn kernel(x: f32) -> f32 { (x as f64 * 2.0) as f32 }",
    }) |source| {
        try tmp.dir.writeFile(testing.io, .{ .sub_path = "bad.bl", .data = source });
        const path = try tmp.dir.realPathFileAlloc(testing.io, "bad.bl", a);
        defer a.free(path);
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        try testing.expectError(
            error.Diagnosed,
            cli.command(a, testing.io, &.{ "emit", "--target=wgsl", path }, &out.writer),
        );
        try testing.expectEqual(0, out.written().len);
    }
}

test "GPU persistent batched shared slots" {
    const a = testing.allocator;
    const n = 1 << 20;
    const bytes = n * 4;
    var pool = try gpu.ring_pool.Pool.init(a, testing.io, &.{ bytes, bytes, bytes });
    defer pool.deinit();
    const x = pool.words(0);
    const y = pool.words(1);
    for (x, y, 0..) |*v, *w, i| {
        v.* = @intCast(i);
        w.* = 17;
    }
    if (!gpu.msl.supported) {
        try testing.expectError(error.UnsupportedPlatform, pool.begin());
        return;
    }
    var f = try gpuKernel(.scaledAdd);
    defer f.deinit(a);
    const source = try gpu.emitKernel(a, &f, .metal_msl);
    defer a.free(source);
    const pipe = try pool.pipeline(source, f.name);
    try testing.expectEqual(pipe, try pool.pipeline(source, f.name));
    try testing.expectError(error.NoBatch, pool.finish());
    const repeats = 16;
    for (0..2) |batch| {
        try pool.begin();
        try testing.expectError(error.BatchActive, pool.begin());
        try testing.expectError(error.InvalidBuffer, pool.dispatch(pipe, &.{ 0, 1, 3 }, n, 256));
        for (0..repeats) |i| try pool.dispatch(pipe, if (i % 2 == 0) &.{ 0, 1, 2 } else &.{ 2, 1, 0 }, n, 256);
        const us = try pool.finish();
        if (batch == 1) {
            debug.print("Metal batch {d:.2} us, {d:.2} us/dispatch, {d:.2} GB/s\n", .{
                us,                                us / repeats,
                bytes * 3 * repeats / (us * 1000),
            });
        }
    }
    var scale: u32 = 1;
    var bias: u32 = 0;
    for (0..2 * repeats) |_| {
        scale *%= 3;
        bias = bias *% 3 +% 17;
    }
    try testing.expectEqual(x.ptr, pool.words(0).ptr);
    for (x, 0..) |v, i| try testing.expectEqual(@as(u32, @intCast(i)) *% scale +% bias, v);
}

test "GPU CLI emits from disk and reads cached results" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = testing.io;
    const a = testing.allocator;
    try tmp.dir.writeFile(io, .{ .sub_path = "map.rs", .data = "pub fn kernel(tid: u32) -> u32 { (tid * 3) ^ 90 }" });
    const path = try tmp.dir.realPathFileAlloc(io, "map.rs", a);
    defer a.free(path);
    const cli = @import("../cli/gpu_cmd.zig");
    for ([_][]const u8{ "--target=ptx", "--target=spirv", "--target=wgsl", "--target=metal" }) |arg| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        for (0..2) |_| try testing.expectEqual(0, try cli.command(a, io, &.{ "emit", arg, path }, &out.writer));
        const bytes = out.written();
        try testing.expect(bytes.len > 0);
        if (mem.eql(u8, arg, "--target=wgsl")) try testing.expect(mem.find(u8, bytes, "arrayLength") == null);
        try testing.expectEqualSlices(u8, bytes[0 .. bytes.len / 2], bytes[bytes.len / 2 ..]);
    }
}
