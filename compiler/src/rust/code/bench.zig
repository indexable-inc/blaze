//! zig build test -Doptimize=ReleaseFast -Dfilter='rust.code throughput'
//! Input MB counts the statement column only. Each module is small enough
//! that codegen never starts worker lanes.
const std = @import("std");
const builtin = @import("builtin");
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig").lower;
const arm = @import("../../codegen/aarch64.zig");
const x86 = @import("../../codegen/x86_64.zig");
const t = std.testing;

fn compile(arena: *std.heap.ArenaAllocator, ts: ty.Types, body: *const graph.Body) !usize {
    defer _ = arena.reset(.retain_capacity);
    const a = arena.allocator();
    var module: ssa.Module = .{};
    _ = try module.addFunction(a, try lower(a, ts, body));
    const image = switch (builtin.cpu.arch) {
        .aarch64 => try arm.compileModule(a, &module, if (builtin.os.tag == .linux) .linux else .native, .native()),
        .x86_64 => try x86.compileModule(a, &module, if (builtin.os.tag == .windows) .native_windows else .native),
        else => return error.SkipZigTest,
    };
    const bytes = image.asBytes();
    std.mem.doNotOptimizeAway(bytes.ptr);
    return bytes.len;
}

test "rust.code throughput graph to machine code" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();

    const origin = @import("../body/hir.zig").Origin{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
    const locals: [3]graph.LocalInfo = @splat(.{ .ty = .prim(.u64), .mutable = true, .origin = origin });
    const ops = [_]graph.BinaryOp{ .add, .bit_xor, .mul, .sub };
    var statements: [256]graph.Statement = undefined;
    for (&statements, 0..) |*stmt, i| {
        stmt.* = .{ .assign = .{
            .place = .of(.ret),
            .value = .{ .binary = .{
                .op = ops[i % ops.len],
                .lhs = .{ .copy = .of(if (i == 0) @fromBackingInt(1) else .ret) },
                .rhs = .{ .copy = .of(@fromBackingInt(2)) },
            } },
        } };
    }
    const origins: [statements.len]@TypeOf(origin) = @splat(origin);
    const body: graph.Body = .{
        .phase = .lowered,
        .owner = .fromRaw(0),
        .args = 2,
        .locals = &locals,
        .blocks = &.{.{ .statements = .{ .len = statements.len }, .terminator = .return_, .origin = origin }},
        .statements = &statements,
        .statement_origins = &origins,
        .projections = &.{},
        .operands = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    const size = try compile(&arena, ts, &body);
    try t.expect(size != 0);
    if (builtin.mode != .fast) return;

    const clock = std.Io.Clock.awake;
    const start = clock.now(t.io);
    var count: usize = 0;
    const elapsed = while (true) {
        for (0..64) |_| try t.expectEqual(size, try compile(&arena, ts, &body));
        count += 64 * statements.len;
        const ns = start.durationTo(clock.now(t.io)).nanoseconds;
        if (ns >= 500 * std.time.ns_per_ms) break ns;
    };
    const rate = @as(f64, @floatFromInt(count)) * 1e9 / @as(f64, @floatFromInt(elapsed));
    std.debug.print("rust.code {s} warm 1 core {d} statements/body {d} bytes emitted/body {d} statements {d:.0} statements/s {d:.2} MB/s\n", .{
        @tagName(builtin.cpu.arch), statements.len,
        size,                       count,
        rate,                       rate * @sizeOf(graph.Statement) / 1e6,
    });
}
