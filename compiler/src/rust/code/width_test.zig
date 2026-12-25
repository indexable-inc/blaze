//! Integers of every width against Zig's own, and compiled code against the evaluator.
const std = @import("std");
const t = std.testing;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const Int = @import("scalar_eval.zig").Int;
const native = @import("native_test.zig");
const fmt = std.fmt;
const math = std.math;

fn make(ts: ty.Types, bits: u7, signed: bool) !ty.Ty {
    return ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = bits, .signed = signed } } });
}

fn expectOdd(comptime T: type, int: Int, op: g.BinaryOp, x: T, y: T) !void {
    const N = @bitSizeOf(T);
    const U = @Int(.unsigned, N);
    const a: u128 = int.word(@as(U, @bitCast(x)));
    const b: u128 = int.word(@as(U, @bitCast(y)));
    errdefer std.debug.print("{s} {t} {d} {d}\n", .{ @typeName(T), op, x, y });
    const low = math.minInt(T);
    if (op == .div or op == .rem) {
        if (y == 0) return t.expectError(error.DivisionByZero, int.binary(op, a, b));
        if (low < 0 and x == low and y == -1) return t.expectError(error.DivisionOverflow, int.binary(op, a, b));
    }
    const by: u128 = @as(U, @bitCast(y));
    const shift: math.Log2Int(T) = @intCast(by % N);
    const r = try int.binary(op, a, if (op == .shl or op == .shr) by else b);
    const expected: struct { T, bool } = switch (op) {
        .add => .{ x +% y, @addWithOverflow(x, y)[1] != 0 },
        .sub => .{ x -% y, @subWithOverflow(x, y)[1] != 0 },
        .mul => .{ x *% y, @mulWithOverflow(x, y)[1] != 0 },
        .div => .{ @divTrunc(x, y), false },
        .rem => .{ if (low < 0) @rem(x, y) else @mod(x, y), false },
        .shl => .{ x << shift, by >= N },
        .shr => .{ x >> shift, by >= N },
        .bit_and => .{ x & y, false },
        .bit_or => .{ x | y, false },
        .bit_xor => .{ x ^ y, false },
        else => {
            const yes = switch (op) {
                .eq => x == y,
                .ne => x != y,
                .lt => x < y,
                .le => x <= y,
                .gt => x > y,
                .ge => x >= y,
                else => unreachable,
            };
            return t.expectEqual(@as(u128, @intFromBool(yes)), r.bits);
        },
    };
    try t.expectEqual(int.word(@as(U, @bitCast(expected[0]))), r.bits);
    try t.expectEqual(expected[1], r.overflow);
}

test "rust.code.eval integers of odd widths agree with Zig" {
    var random = std.Random.DefaultPrng.init(2401);
    const rng = random.random();
    inline for (.{ u3, i3, u24, i24, u63, i63, u72, i72, u127, i127 }) |T| {
        const bits = @bitSizeOf(T);
        const size = math.ceilPowerOfTwoAssert(u8, @max(bits, 8));
        const signed = math.minInt(T) < 0;
        const int: Int = .{ .bytes = size / 8, .signed = signed, .spare = size - bits };
        for (std.enums.values(g.BinaryOp)) |op| {
            if (op == .cmp or op == .offset) continue;
            if (bits == 3) {
                for (0..8) |x| {
                    for (0..8) |y| {
                        try expectOdd(T, int, op, @bitCast(@as(u3, @intCast(x))), @bitCast(@as(u3, @intCast(y))));
                    }
                }
                continue;
            }
            const edges = [_]T{ math.minInt(T), math.maxInt(T), 0, 1, if (signed) -1 else 2 };
            for (edges) |x| for (edges) |y| try expectOdd(T, int, op, x, y);
            for (0..256) |_| {
                try expectOdd(T, int, op, rng.int(T), rng.int(T) >> rng.uintLessThan(math.Log2Int(T), bits));
            }
        }
    }
}

test "rust.code integers of odd widths agree with the evaluator" {
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for ([_]u7{ 1, 3, 7, 9, 24, 31, 33, 40, 56, 63, 65, 72, 100, 120, 127 }) |bits| {
        for ([_]bool{ false, true }) |signed| {
            const odd = try make(ts, bits, signed);
            const name = if (signed) "i" else "u";
            for ([_][]const u8{
                "add",     "sub", "mul", "div", "rem", "shl", "shr",    "bit_and", "bit_or",
                "bit_xor", "lt",  "ge",  "eq",  "neg", "not", "switch",
            }, 0..) |op, i| {
                // One signed bit has no half: minus one by minus one overflows.
                if (bits == 1 and signed and (i == 3 or i == 4)) continue;
                defer _ = arena.reset(.retain_capacity);
                const a = arena.allocator();
                errdefer std.debug.print("{s}{d} {s}\n", .{ name, bits, op });
                // Locals 3 to 5 have the odd type. Squares reach its high bits, and the last step brings them down.
                const head = "2 u64 {s}64 {s}64 {s}128 {s}128 {s}128 bool u64; 3 cast 1; 4 cast 2; ";
                const body = switch (i) {
                    // An odd divisor is never zero, and half a value is never the least one.
                    3, 4 => try fmt.allocPrint(
                        a,
                        head ++
                            "6 eq 1 1; 7 cast 6; 5 cast 6; 4 bit_or 4 5; 3 mul 3 3; 3 shr 3 5; 3 {s} 3 4; 0 cast 3; ret",
                        .{ name, name, name, name, name, op },
                    ),
                    5, 6 => try fmt.allocPrint(
                        a,
                        head ++ "3 mul 3 3; 3 {s} 3 2; 7 cast 3; 5 shr 3 2; 0 cast 5; 0 bit_xor 0 7; ret",
                        .{ name, name, name, name, name, op },
                    ),
                    10...12 => try fmt.allocPrint(a, head ++
                        "3 mul 3 4; 6 {s} 3 4; 0 cast 6; ret", .{ name, name, name, name, name, op }),
                    13, 14 => try fmt.allocPrint(
                        a,
                        head ++ "3 {s} 3; 7 cast 3; 5 shr 3 2; 0 cast 5; 0 bit_xor 0 7; ret",
                        .{ name, name, name, name, name, op },
                    ),
                    15 => try fmt.allocPrint(a, head ++
                        "switch 3 1 0 2 1 2; 0 cast 1; ret; 0 cast 3; ret", .{ name, name, name, name, name }),
                    else => try fmt.allocPrint(
                        a,
                        head ++ "3 {s} 3 4; 7 cast 3; 5 shr 3 2; 0 cast 5; 0 bit_xor 0 7; ret",
                        .{ name, name, name, name, name, op },
                    ),
                };
                var graph = try native.parse(a, body);
                const locals = try a.dupe(g.LocalInfo, graph.locals);
                for (locals[3..6]) |*l| l.ty = odd;
                const statements = try a.dupe(g.Statement, graph.statements);
                for (statements) |*s| {
                    if (s.assign.value == .cast) {
                        s.assign.value.cast.ty = locals[@backingInt(s.assign.place.local)].ty;
                    }
                }
                const blocks = try a.dupe(g.BlockInfo, graph.blocks);
                for (blocks) |*b| {
                    if (b.terminator == .switch_int) {
                        b.terminator.switch_int.ty = odd;
                    }
                }
                graph.locals = locals;
                graph.statements = statements;
                graph.blocks = blocks;
                try native.runSome(ts, &graph, false, 128);
            }
        }
    }
}
