const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const native = @import("native_test.zig");
const intrinsics = @import("intrinsics.zig");

fn caller(a: std.mem.Allocator, ts: ty.Types, item: ty.Ty, high: bool) !g.Body {
    var body = try native.parse(a, if (high)
        "2 u64 u128 u32 u128; goto 1; 3 shr 3 2; 0 cast 3; ret"
    else
        "2 u64 u128 u32 u128; goto 1; 0 cast 3; ret");
    body.operands = try a.dupe(g.Operand, &.{ .{ .copy = .of(@fromBackingInt(1)) }, .{ .copy = .of(@fromBackingInt(2)) } });
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .len = 2 },
        .dest = .of(@fromBackingInt(3)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    body.blocks = blocks;
    if (high) {
        const statements = try a.dupe(g.Statement, body.statements);
        const shift = try ts.make(.{ .ct_int = .{ .ty = .prim(.u32), .w0 = 64, .w1 = 0, .w2 = 0, .w3 = 0 } });
        statements[0].assign.value.binary.rhs = .{ .constant = .{ .ty = .prim(.u32), .value = .{ .term = shift } } };
        body.statements = statements;
    }
    return body;
}

test "rust.code u128 rotate intrinsics preserve both limbs across the word boundary" {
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
    for ([_]intrinsics.Op{ .rotate_left, .rotate_right }) |op| {
        var table: intrinsics.Table = .{};
        try table.put(a, item, op);
        for ([_]bool{ false, true }) |high| {
            const body = try caller(a, ts, item, high);
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .intrinsics = &table }));
            try @import("../../ir/opt/validate.zig").validateFunc(a, &module.functions.items[id], &module);
            var code = try native.publish(a, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64, u64, u32) callconv(.c) u64, id);
            var random = std.Random.DefaultPrng.init(3757);
            const rng = random.random();
            for (0..2304) |i| {
                defer _ = scratch.reset(.retain_capacity);
                const x = rng.int(u128);
                const count: u32 = if (i < 256) @intCast(i) else rng.int(u32);
                const doubled = (@as(u256, x) << 128) | x;
                const start: u8 = @truncate((if (op == .rotate_left) 0 -% count else count) & 127);
                const expected: u64 = @truncate(doubled >> (start + @as(u8, if (high) 64 else 0)));
                const result = try lower.evaluator.program(scratch.allocator(), ts, &body, &.{ x, count }, &.{}, 32, .{ .intrinsics = &table });
                try std.testing.expectEqual(@as(u128, expected), result);
                try std.testing.expectEqual(expected, run(@truncate(x), @truncate(x >> 64), count));
            }
        }
    }
}
