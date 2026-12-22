const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const native = @import("native_test.zig");
const intrinsics = @import("intrinsics.zig");

const Row = struct {
    op: intrinsics.Op,
    lanes: []const u2,
};

fn array(ts: ty.Types, elem: ty.Ty, n: u32) !ty.Ty {
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
    return ts.make(.{ .array = .{ .elem = elem, .len = len } });
}

fn caller(a: std.mem.Allocator, ts: ty.Types, item: ty.Ty, row: Row) !g.Body {
    const n: u32 = @intCast(row.lanes.len);
    var body = try native.parse(a, "5 u32 u8 u8 u8 u8 usize u8 u32; 6 copy 1; goto 1; 0 copy 7; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[6].ty = try array(ts, .prim(.u8), n);
    const operands = try a.alloc(g.Operand, n + 1);
    body.operands = operands;
    for (row.lanes, operands[0..n]) |source, *operand|
        operand.* = .{ .copy = .of(@fromBackingInt(1 + @as(u32, source))) };
    operands[n] = .{ .copy = .of(@fromBackingInt(6)) };
    const statements = try a.dupe(g.Statement, body.statements);
    body.statements = statements;
    statements[0].assign.value = .{ .aggregate = .{ .kind = .{ .array = .prim(.u8) }, .fields = .{ .len = n } } };
    if (row.op == .widen_add_pairs) {
        locals[7].ty = try array(ts, .prim(.u16), 8);
        locals[0].ty = .prim(.u16);
        body.projections = try a.dupe(g.Projection, &.{.{ .index = @fromBackingInt(5) }});
        statements[1].assign.value.use.copy.path.len = 1;
    }
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .start = n, .len = 1 },
        .dest = .of(@fromBackingInt(7)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    return body;
}

fn reference(row: Row, bytes: [4]u8, index: usize) u32 {
    if (row.op == .widen_add_pairs) {
        const pair = row.lanes[2 * index ..][0..2];
        return @as(u32, bytes[pair[0]]) + bytes[pair[1]];
    }
    var mask: u32 = 0;
    for (row.lanes, 0..) |lane, bit| {
        if (bytes[lane] >= 128) mask |= @as(u32, 1) << @intCast(bit);
    }
    return mask;
}

fn digits(comptime shift: u5) [32]u2 {
    var lanes: [32]u2 = undefined;
    for (&lanes, 0..) |*lane, i| lane.* = @truncate(i >> shift);
    return lanes;
}

test "rust.code byte lane widening pair sums and 32 byte sign masks" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    const rows = comptime [_]Row{
        .{ .op = .widen_add_pairs, .lanes = &.{ 0, 1, 2, 3, 0, 2, 1, 3, 0, 3, 2, 1, 0, 0, 3, 3 } },
        // Distinct base-four digits across the three rows distinguish all 32 bit positions.
        .{ .op = .byte_sign_mask, .lanes = &digits(0) },
        .{ .op = .byte_sign_mask, .lanes = &digits(2) },
        .{ .op = .byte_sign_mask, .lanes = &digits(4) },
    };
    for (rows) |row| {
        var table: intrinsics.Table = .{};
        try table.put(a, item, row.op);
        const body = try caller(a, ts, item, row);
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .intrinsics = &table }));
        try @import("../../ir/opt/validate.zig").validateFunc(a, &module.functions.items[id], &module);
        var code = try native.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64, u64, u64, usize) callconv(.c) u64, id);
        var random = std.Random.DefaultPrng.init(4499);
        const rng = random.random();
        for (0..2064) |i| {
            defer _ = scratch.reset(.retain_capacity);
            var bytes: [4]u8 = undefined;
            rng.bytes(&bytes);
            if (i < 16) @memset(&bytes, if (i < 8) 255 else 0);
            const index = i % 8;
            const expected = reference(row, bytes, index);
            const result = try lower.evaluator.program(scratch.allocator(), ts, &body, &.{ bytes[0], bytes[1], bytes[2], bytes[3], index }, &.{}, 512, .{ .intrinsics = &table });
            try std.testing.expectEqual(@as(u128, expected), result);
            try std.testing.expectEqual(@as(u64, expected), run(bytes[0], bytes[1], bytes[2], bytes[3], index));
        }
    }
}
