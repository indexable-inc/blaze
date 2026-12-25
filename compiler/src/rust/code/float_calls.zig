//! Intrinsics of floats whose library bodies call the C library, or do what no constant may. The evaluator computes
//! them itself, as rustc's does. A program that runs has the library's bodies.
const std = @import("std");
const g = @import("../flow/graph.zig");
const Ty = @import("../types/ty.zig").Ty;
const eval = @import("eval.zig");
const math = std.math;

/// By the names of the intrinsics.
pub const Op = enum { fabs, floor, ceil, trunc, round, round_ties_even, fma, fmuladd };

pub fn evaluate(f: *eval.Frame, op: Op, dest: eval.Slot, args: []const g.Operand) !void {
    var given: [3]u128 = undefined;
    if (args.len != @as(usize, if (op == .fma or op == .fmuladd) 3 else 1)) return error.CallArity;
    for (args, given[0..args.len]) |arg, *to| {
        const v = try f.operand(arg);
        if (v.t != dest.t) return error.InvalidIntrinsic;
        to.* = v.bits;
    }
    inline for (.{ f16, f32, f64, f128 }) |F| {
        if (dest.t == Ty.prim(@field(@import("../types/ty.zig").Prim, @typeName(F)))) {
            return f.write(dest, of(F, op, given));
        }
    }
    return error.InvalidIntrinsic;
}

fn of(comptime F: type, op: Op, given: [3]u128) u128 {
    const Bits = @Int(.unsigned, @bitSizeOf(F));
    var v: [3]F = undefined;
    for (given, &v) |x, *to| to.* = @bitCast(@as(Bits, @truncate(x)));
    const x = v[0];
    return @as(Bits, @bitCast(@as(F, switch (op) {
        .fabs => @abs(x),
        .floor => @floor(x),
        .ceil => @ceil(x),
        .trunc => @trunc(x),
        .round => @round(x),
        // Half of a number that lies between two integers has a nearest integer.
        .round_ties_even => if (@abs(x - @trunc(x)) == 0.5) 2 * @round(x / 2) else @round(x),
        // `fmuladd` may round once or twice. rustc's constants round once.
        // The library of Zig rounds an f16 twice. 128 bits hold every such sum.
        .fma, .fmuladd => if (F == f16) @floatCast(@as(f128, x) * v[1] + v[2]) else @mulAdd(F, x, v[1], v[2]),
    })));
}

test "rust.code floats round and add as IEEE 754 says" {
    const t = std.testing;
    inline for (.{ f16, f32, f64, f128 }) |F| {
        const Bits = @Int(.unsigned, @bitSizeOf(F));
        const same = struct {
            fn check(op: Op, args: [3]F, want: F) !void {
                var bits: [3]u128 = undefined;
                for (args, &bits) |x, *to| to.* = @as(Bits, @bitCast(x));
                try t.expectEqual(@as(u128, @as(Bits, @bitCast(want))), of(F, op, bits));
            }
        }.check;
        inline for (.{ .fabs, .floor, .ceil, .trunc, .round, .round_ties_even }, .{
            .{ 2.5, 0.5, 0.0 },    .{ -3.0, -1.0, -0.0 }, .{ -2.0, -0.0, -0.0 }, .{ -2.0, -0.0, -0.0 },
            .{ -3.0, -1.0, -0.0 }, .{ -2.0, -0.0, -0.0 },
        }) |op, want|
            inline for (.{ -2.5, -0.5, -0.0 }, want) |x, y| try same(op, .{ x, 0, 0 }, y);
        try same(.round_ties_even, .{ 3.5, 0, 0 }, 4);
        try same(.round_ties_even, .{ math.inf(F), 0, 0 }, math.inf(F));
        const e = math.floatEps(F);
        inline for (.{ .fma, .fmuladd }) |op| try same(op, .{ 1 + e, 1 - e, -1 }, -e * e);
        try same(.fabs, .{ -math.nan(F), 0, 0 }, math.nan(F));
    }
    // Just below the middle of two numbers, which 24 bits do not show.
    const sum = of(f16, .fma, .{
        @as(u16, @bitCast(@as(f16, 0x1.004p-5))), @as(u16, @bitCast(@as(f16, 0x1.ff8p-7))),
        0x3c01,
    });
    try t.expectEqual(0x3c01, sum);
}
