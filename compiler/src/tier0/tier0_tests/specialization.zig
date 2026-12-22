const std = @import("std");
const builtin = @import("builtin");
const allocator = std.testing.allocator;
const io = std.testing.io;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const Clock = std.Io.Clock.awake;

const runtime = @import("../../codegen/futamura_runtime.zig");

noinline fn genericMap(values: []i64, mul: i64, add: i64) void {
    for (values) |*v| v.* = v.* *% mul +% add;
}

test "futamura first match, vector tails and wrapping affine parity" {
    var engine: runtime.RuntimeSpecializer = .{};
    defer engine.deinit();
    var buf: [160]u8 = undefined;
    for ([_][]const u8{ "", "x", "xx", "aba", "a\x00\xffa", "abcdefgh", "aaaaaaaaaaaaaaab", "0123456789abcdef", "0123456789abcdefg", "a long literal with repeated a long literal" }) |needle| {
        const search = try engine.specializeLiteralSearch(needle);
        try expect(engine.emitted_bytes < 256);
        for (0..65) |offset| {
            @memset(&buf, 'a');
            const end = offset + needle.len;
            @memcpy(buf[offset..end], needle);
            @memcpy(buf[end..][0..needle.len], needle);
            for ([_]usize{ offset, end -| 1, end, buf.len }) |n|
                try equal(std.mem.find(u8, buf[0..n], needle), search.find(buf[0..n]));
        }
    }
    for ([_]i64{ 0, 1, -1, 8, -37, std.math.minInt(i64), 0x123456789abcdef }) |mul| {
        for ([_]i64{ 0, -13, std.math.maxInt(i64) }) |add| {
            const map = try engine.specializeAffineLoop(mul, add);
            for (0..34) |len| {
                var actual: [34]i64 = undefined;
                for (&actual, 0..) |*v, i| v.* = @as(i64, @intCast(i)) *% 0x73219876abcdef01;
                var expected = actual;
                genericMap(expected[0..len], mul, add);
                map.apply(actual[0..len]);
                try std.testing.expectEqualSlices(i64, &expected, &actual);
            }
        }
    }
}

fn reportStencil(name: []const u8, engine: *const runtime.RuntimeSpecializer, bytes: usize, generic: f64, specialized: f64) void {
    const size: f64 = @floatFromInt(bytes);
    std.debug.print("futamura {s} {s} specialization_us={d} emitted_bytes={d} generic={d:.2} GB/s futamura_specialized={d:.2} GB/s speedup={d:.2}x\n", .{ name, @tagName(builtin.mode), engine.specialization_us, engine.emitted_bytes, size / generic, size / specialized, generic / specialized });
}

test "futamura live literal and affine throughput" {
    if (!runtime.native) return error.SkipZigTest;
    var engine: runtime.RuntimeSpecializer = .{};
    defer engine.deinit();
    const corpus = try allocator.alloc(u8, 16 * 1024 * 1024);
    defer allocator.free(corpus);
    const line = "let item = list[index];         ";
    @memcpy(corpus[0..line.len], line);
    var filled: usize = line.len;
    while (filled < corpus.len) : (filled *= 2) @memcpy(corpus[filled..][0..filled], corpus[0..filled]);
    var needle = "literal".*;
    std.mem.doNotOptimizeAway(&needle);
    @memcpy(corpus[corpus.len - needle.len ..], &needle);
    const search = try engine.specializeLiteralSearch(&needle);
    try expect(engine.emitted_bytes > 0 and engine.emitted_bytes < 256);
    var a: f64 = 0;
    var b: f64 = 0;
    const rounds = if (builtin.mode == .debug) 2 else 8;
    for (0..rounds) |_| {
        std.mem.doNotOptimizeAway(corpus.ptr);
        const start = Clock.now(io);
        const expected = std.mem.find(u8, corpus, &needle);
        const mid = Clock.now(io);
        const actual = search.find(corpus);
        const end = Clock.now(io);
        try equal(@as(?usize, corpus.len - needle.len), expected);
        try equal(expected, actual);
        a += @floatFromInt(start.durationTo(mid).nanoseconds);
        b += @floatFromInt(mid.durationTo(end).nanoseconds);
    }
    reportStencil("literal", &engine, corpus.len * rounds, a, b);

    var values: [4096]i64 = undefined;
    for (&values, 0..) |*v, i| v.* = @intCast(i);
    var reference = values;
    var config = [_]i64{ 8, -17 };
    std.mem.doNotOptimizeAway(&config);
    const map = try engine.specializeAffineLoop(config[0], config[1]);
    const repeats = 256;
    const start = Clock.now(io);
    for (0..repeats) |_| genericMap(&reference, config[0], config[1]);
    const mid = Clock.now(io);
    for (0..repeats) |_| map.apply(&values);
    const end = Clock.now(io);
    try std.testing.expectEqualSlices(i64, &reference, &values);
    reportStencil("affine", &engine, @sizeOf(@TypeOf(values)) * repeats, @floatFromInt(start.durationTo(mid).nanoseconds), @floatFromInt(mid.durationTo(end).nanoseconds));
}

const ane = @import("../../codegen/ane/mod.zig");
const ir_ssa = @import("../../ir/ssa/mod.zig");

test "neural backend Rust CLI elementwise package" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "kernel.rs", .data = "pub fn kernel(x: f32, y: f32) -> f32 { x * y + x }" });
    const path = try tmp.dir.realPathFileAlloc(io, "kernel.rs", a);
    const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
    var w: std.Io.Writer.Allocating = .init(a);
    const cmd = @import("../../cli/gpu_cmd.zig");
    try equal(@as(u8, 0), try cmd.command(a, io, &.{ "emit", "--target=ane", path, dest }, &w.writer));
    for ([_][]const u8{ "program(1.3)", "func main<ios16>", "mul(", "add(" }) |s| try expect(std.mem.indexOf(u8, w.written(), s) != null);
    if (builtin.os.tag == .macos) {
        var result: std.Io.Writer.Allocating = .init(a);
        const output = try std.fmt.allocPrint(a, "{s}.run.mlpackage", .{path});
        try equal(@as(u8, 0), try cmd.command(a, io, &.{ "run", "--target=ane", path, output, "3", "4" }, &result.writer));
        try std.testing.expectEqualStrings("15\n", result.written());
    }
}

test "neural backend SSA matrix multiply and elementwise CPU parity" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ir_ssa.SsaBuilder.init(a, "kernel", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const block = try b.createBlock();
    b.switchToBlock(block);
    try b.sealBlock(block);
    const x = try b.param(0);
    const y = try b.param(1);
    const m = try b.call(7, .u64, &.{ x, y });
    try b.ret(try b.fadd(m, try b.constU64(@bitCast(@as(f64, 1)))));
    var f = try b.finish();
    defer f.deinit(a);
    const bindings = [_]ane.mil.Binding{.{ .callee = 7, .op = .matmul }};
    const left = ane.mil.Tensor{ .shape = .{ 2, 3 }, .dtype = .fp16 };
    const right = ane.mil.Tensor{ .shape = .{ 3, 2 }, .dtype = .fp16 };
    try std.testing.expectError(error.InvalidShape, ane.mil.lower(a, &f, &.{ left, left }, &bindings));
    const nodes = try ane.mil.lower(a, &f, &.{ left, right }, &bindings);
    const text = try ane.mil.emit(a, nodes);
    try expect(std.mem.indexOf(u8, text, "tensor<fp16, [2, 2]> v2 = matmul(") != null);
    const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(io, ".", a), "matrix.mlpackage" });
    try ane.package(a, io, path, nodes, text);
    const l = [_]f32{ 1, 2, 3, 4, 5, 6 };
    const r = [_]f32{ 2, 1, 0, 3, 4, 2 };
    const result = ane.predict(a, io, path, nodes, &.{ &l, &r }) catch |err| {
        if (err == error.CoreMLUnavailable) return error.SkipZigTest;
        return err;
    };
    try equal(@as(usize, 4), result.len);
    for (result, 0..) |v, i| {
        var cpu: f32 = 1;
        for (0..3) |k| cpu += l[i / 2 * 3 + k] * r[k * 2 + i % 2];
        try equal(@as(u32, @bitCast(cpu)), @as(u32, @bitCast(v)));
    }
}

test "neural backend poly dedup measures emitted AArch64 bytes and redirects calls" {
    const poly = @import("../../ir/opt/poly_dedup.zig");
    const arm = @import("../../codegen/aarch64.zig");
    var module: ir_ssa.Module = .{};
    defer module.deinit(allocator);
    for ([_][]const u8{ "Vec<u32>::len", "Vec<i32>::len", "Vec<usize>::len", "different", "main" }, 0..) |name, i| {
        var b = try ir_ssa.SsaBuilder.init(allocator, name, &.{.u64}, .u64);
        defer b.deinit();
        const block = try b.createBlock();
        b.switchToBlock(block);
        try b.sealBlock(block);
        const x = try b.param(0);
        try b.ret(if (i == 4) try b.call(2, .u64, &.{x}) else if (i == 3) try b.sub(x, try b.constU64(1)) else try b.add(x, try b.constU64(1)));
        _ = try module.addFunction(allocator, try b.finish());
    }
    var before = try arm.compileModule(allocator, &module, .native, .native());
    defer before.deinit(allocator);
    var sizes: [5]usize = undefined;
    const offsets = before.fn_byte_offsets.items;
    for (&sizes, 0..) |*s, i| s.* = (if (i + 1 < sizes.len) offsets[i + 1] else before.code_words * 4) - offsets[i];
    const report = try poly.deduplicateModule(allocator, &module, .{ .code_sizes = &sizes });
    defer report.deinit(allocator);
    try std.testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2 }, report.aliases);
    try equal(@as(usize, 2), report.folded);
    try equal(@as(usize, 3), module.functions.items.len);
    try expect(sizes[0] > 0);
    try equal(2 * (sizes[0] + sizes[1] + sizes[2]), 3 * report.code_bytes_saved.?);
    const caller = &module.functions.items[2];
    const call = std.mem.indexOfScalar(ir_ssa.Op, caller.insts.items(.op), .call) orelse return error.MissingCall;
    try equal(@as(u32, 0), caller.insts.items(.aux)[call]);
    var after = try arm.compileModule(allocator, &module, .native, .native());
    defer after.deinit(allocator);
    try equal(report.code_bytes_saved.?, (before.code_words - after.code_words) * 4);
}

const KernelCase = struct {
    file: []const u8,
    source: []const u8,
    flags: [4][]const u8,
    operations: []const []const u8,
    inputs: [2][]const u8,
    expected: []const u8,

    fn check(case: KernelCase) !void {
        errdefer std.debug.print("kernel {s} failed\n", .{case.file});
        var tmp = std.testing.tmpDir(.{});
        defer tmp.cleanup();
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const a = arena.allocator();
        try tmp.dir.writeFile(io, .{ .sub_path = case.file, .data = case.source });
        const path = try tmp.dir.realPathFileAlloc(io, case.file, a);
        const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
        var w: std.Io.Writer.Allocating = .init(a);
        const cmd = @import("../../cli/gpu_cmd.zig");
        const flags = [_][]const u8{ "--target=ane", path } ++ case.flags;
        try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"emit"} ++ flags), &w.writer));
        for (case.operations) |op| try expect(std.mem.indexOf(u8, w.written(), op) != null);
        if (builtin.os.tag == .macos) {
            var result: std.Io.Writer.Allocating = .init(a);
            try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"run"} ++ flags ++ [_][]const u8{dest} ++ case.inputs), &result.writer));
            try std.testing.expectEqualStrings(case.expected, result.written());
        }
    }
};

test "neural backend Rust matrix binding and reduction" {
    try KernelCase.check(.{
        .file = "matrix.rs",
        .source =
        \\pub fn dot(x: f32, y: f32) -> f32 { x * y }
        \\pub fn sum(x: f32) -> f32 { x }
        \\pub fn kernel(x: f32, y: f32) -> f32 { sum(dot(x, y)) }
        ,
        .flags = .{ "--shapes=2x3,3x2", "--fp16", "--bind=matmul:dot", "--bind=reduce_sum:sum" },
        .operations = &.{ "reduce_sum(", "matmul(" },
        .inputs = .{ "1,2,3,4,5,6", "2,1,0,3,4,2" },
        .expected = "90\n",
    });
}

test "neural backend shape broadcasting, relu, maximum, division and cast" {
    try KernelCase.check(.{
        .file = "ops.rs",
        .source =
        \\pub fn positive(x: f32) -> f32 { x }
        \\pub fn half(x: f32) -> f32 { x }
        \\pub fn largest(x: f32, y: f32) -> f32 { x }
        \\pub fn kernel(x: f32, y: f32) -> f32 { half(largest(positive(x - y), y) / 2.0f32) }
        ,
        .flags = .{ "--shapes=1x3,1x1", "--bind=relu:positive", "--bind=maximum:largest", "--bind=fp16:half" },
        .operations = &.{ "relu(", "maximum(", "real_div(", "sub(", "cast(" },
        .inputs = .{ "-6,0,6", "-2" },
        .expected = "0,1,4\n",
    });
}

test "neural backend poly dedup pins observable function identities" {
    const poly = @import("../../ir/opt/poly_dedup.zig");
    var m: ir_ssa.Module = .{};
    defer m.deinit(allocator);
    for ([_][]const u8{ "A", "B", "C", "D", "E", "address" }, 0..) |name, i| {
        var b = try ir_ssa.SsaBuilder.init(allocator, name, &.{}, if (i == 5) .ptr else .u64);
        defer b.deinit();
        const block = try b.createBlock();
        b.switchToBlock(block);
        try b.sealBlock(block);
        try b.ret(if (i == 5) try b.fnPtr(3) else try b.constU64(42));
        _ = try m.addFunction(allocator, try b.finish());
    }
    try std.testing.expectError(error.InvalidFunctionReference, poly.deduplicateModule(allocator, &m, .{ .roots = &.{6} }));
    const folded = try poly.deduplicateModule(allocator, &m, .{ .roots = &.{4} });
    defer folded.deinit(allocator);
    try std.testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2, 3 }, folded.aliases);
    const addr = &m.functions.items[3];
    const idx = std.mem.indexOfScalar(ir_ssa.Op, addr.insts.items(.op), .fn_ptr) orelse return error.MissingAddress;
    try equal(@as(u32, 1), addr.insts.items(.aux)[idx]);
}
