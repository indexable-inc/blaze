const std = @import("std");
const builtin = @import("builtin");
const allocator = std.testing.allocator;
const io = std.testing.io;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;

const ane = @import("../codegen/ane/mod.zig");
const ir_ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const Io = std.Io;
const mem = std.mem;
const testing = std.testing;

test "neural backend Rust CLI elementwise package" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{
        .sub_path = "kernel.rs",
        .data = "pub fn kernel(x: f32, y: f32) -> f32 { x * y + x }",
    });
    const path = try tmp.dir.realPathFileAlloc(io, "kernel.rs", a);
    const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
    var w: Io.Writer.Allocating = .init(a);
    const cmd = @import("../cli/gpu_cmd.zig");
    try equal(@as(u8, 0), try cmd.command(a, io, &.{ "emit", "--target=ane", path, dest }, &w.writer));
    for ([_][]const u8{ "program(1.3)", "func main<ios16>", "mul(", "add(" }) |s| {
        try expect(mem.indexOf(u8, w.written(), s) != null);
    }
    if (builtin.os.tag == .macos) {
        var result: Io.Writer.Allocating = .init(a);
        const output = try std.fmt.allocPrint(a, "{s}.run.mlpackage", .{path});
        try equal(
            @as(u8, 0),
            try cmd.command(a, io, &.{ "run", "--target=ane", path, output, "3", "4" }, &result.writer),
        );
        try testing.expectEqualStrings("15\n", result.written());
    }
}

test "neural backend SSA matrix multiply and elementwise CPU parity" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ir_ssa.SsaBuilder.init(a, "kernel", &.{ .f64, .f64 }, .f64);
    defer b.deinit();
    const block = try b.createBlock();
    b.switchToBlock(block);
    try b.sealBlock(block);
    const x = try b.param(0);
    const y = try b.param(1);
    const m = try b.call(7, .f64, &.{ x, y });
    try b.ret(try b.fadd(m, try b.constTyped(.f64, @bitCast(@as(f64, 1)))));
    var f = try b.finish();
    defer f.deinit(a);
    const bindings = [_]ane.mil.Binding{.{ .callee = 7, .op = .matmul }};
    const left = ane.mil.Tensor{ .shape = .{ 2, 3 }, .dtype = .fp16 };
    const right = ane.mil.Tensor{ .shape = .{ 3, 2 }, .dtype = .fp16 };
    try testing.expectError(error.InvalidShape, ane.mil.lower(a, &f, &.{ left, left }, &bindings));
    const nodes = try ane.mil.lower(a, &f, &.{ left, right }, &bindings);
    const text = try ane.mil.emit(a, nodes);
    try expect(mem.indexOf(u8, text, "tensor<fp16, [2, 2]> v2 = matmul(") != null);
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
    const arm = @import("../codegen/aarch64.zig");
    var module: ir_ssa.Module = .{};
    defer module.deinit(allocator);
    for ([_][]const u8{ "Vec<u32>::len", "Vec<i32>::len", "Vec<usize>::len", "different", "main" }, 0..) |name, i| {
        var b = try ir_ssa.SsaBuilder.init(allocator, name, &.{.u64}, .u64);
        defer b.deinit();
        const block = try b.createBlock();
        b.switchToBlock(block);
        try b.sealBlock(block);
        const x = try b.param(0);
        try b.ret(if (i == 4)
            try b.call(2, .u64, &.{x})
        else if (i == 3)
            try b.sub(x, try b.constU64(1))
        else
            try b.add(x, try b.constU64(1)));
        _ = try module.addFunction(allocator, try b.finish());
    }
    var before = try arm.compileModule(allocator, &module, .native, .native());
    defer before.deinit(allocator);
    var sizes: [5]usize = undefined;
    const offsets = before.fn_byte_offsets.items;
    for (&sizes, 0..) |*s, i| s.* = (if (i + 1 < sizes.len) offsets[i + 1] else before.code_words * 4) - offsets[i];
    for (module.functions.items[0..3], [_]u64{ 5, 0, 7 }) |*f, count| f.profile_count = count;
    const report = try opt.deduplicateModule(allocator, &module, .{ .code_sizes = &sizes });
    try equal(@as(u64, 12), module.functions.items[0].profile_count);
    defer report.deinit(allocator);
    try testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2 }, report.aliases);
    try equal(@as(usize, 2), report.folded);
    try equal(@as(usize, 3), module.functions.items.len);
    try expect(sizes[0] > 0);
    try equal(2 * (sizes[0] + sizes[1] + sizes[2]), 3 * report.code_bytes_saved.?);
    const caller = &module.functions.items[2];
    const call = mem.indexOfScalar(ir_ssa.Op, caller.insts.items(.op), .call) orelse return error.MissingCall;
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
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        var arena = std.heap.ArenaAllocator.init(allocator);
        defer arena.deinit();
        const a = arena.allocator();
        try tmp.dir.writeFile(io, .{ .sub_path = case.file, .data = case.source });
        const path = try tmp.dir.realPathFileAlloc(io, case.file, a);
        const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
        var w: Io.Writer.Allocating = .init(a);
        const cmd = @import("../cli/gpu_cmd.zig");
        const flags = [_][]const u8{ "--target=ane", path } ++ case.flags;
        try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"emit"} ++ flags), &w.writer));
        for (case.operations) |op| try expect(mem.indexOf(u8, w.written(), op) != null);
        if (builtin.os.tag == .macos) {
            var result: Io.Writer.Allocating = .init(a);
            try equal(
                @as(u8, 0),
                try cmd.command(
                    a,
                    io,
                    &([_][]const u8{"run"} ++ flags ++ [_][]const u8{dest} ++ case.inputs),
                    &result.writer,
                ),
            );
            try testing.expectEqualStrings(case.expected, result.written());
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
    try testing.expectError(error.InvalidFunctionReference, opt.deduplicateModule(allocator, &m, .{ .roots = &.{6} }));
    m.functions.items[0].profile_count = std.math.maxInt(u64);
    m.functions.items[1].profile_count = 1;
    const folded = try opt.deduplicateModule(allocator, &m, .{ .roots = &.{4} });
    try equal(@as(u64, std.math.maxInt(u64)), m.functions.items[0].profile_count);
    defer folded.deinit(allocator);
    try testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2, 3 }, folded.aliases);
    const addr = &m.functions.items[3];
    const idx = mem.indexOfScalar(ir_ssa.Op, addr.insts.items(.op), .fn_ptr) orelse return error.MissingAddress;
    try equal(@as(u32, 1), addr.insts.items(.aux)[idx]);
}

test "poly dedup body identity is stable while samples accumulate" {
    const f: ir_ssa.Function = .{ .name = "body", .profile_count = 1 };
    var hot = f;
    hot.profile_count = 1 + (@as(u64, 1) << 40);
    try expect(mem.eql(u8, &opt.testing.valId(&f), &opt.testing.valId(&hot)));
}
