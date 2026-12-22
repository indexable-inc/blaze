const std = @import("std");
const defs = @import("../../names/defs.zig");
const ty = @import("../../types/ty.zig");
const hir = @import("../../body/hir.zig");

pub fn suffix(raw: []const u8, end: *usize) ?@FieldType(defs.Res, "arbitrary_int") {
    const start = raw.len -| 4;
    for (raw[start..], start..) |ch, i| {
        if (ch != 'u' and ch != 'i') continue;
        const res = defs.integerName(raw[i..]) orelse return null;
        end.* = i;
        return res.arbitrary_int;
    }
    return null;
}

// An unsuffixed literal may acquire its width only after its last use.
pub fn checkLiteral(c: anytype, e: hir.Expr, t: ty.Term) !void {
    const node = c.b.exprs[@backingInt(e)];
    if (node != .lit or node.lit != .int) return;
    const x = node.lit.int;
    const w = c.ts.get(t).arbitrary_int.value;
    const limit = @as(u128, 1) << (w.bits - @as(u7, @intFromBool(w.signed)));
    if (x.negated and !w.signed) return c.fault(e, .invalid_operand, t, .err);
    if (x.value >= limit and !(x.negated and x.value == limit))
        return c.fault(e, .integer_out_of_range, t, .err);
}

test "rust.ext_types integer literals and shadowing" {
    const check = @import("../../types/solve/source_test.zig").check;
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f()->u1{1}", null },
        .{ "fn f()->u1{2}", .integer_out_of_range },
        .{ "fn f()->u7{0x7f_u7}", null },
        .{ "fn f()->u3{0b1000_u3}", .integer_out_of_range },
        .{ "fn f()->i3{-4i3}", null },
        .{ "fn f()->i3{-5}", .integer_out_of_range },
        .{ "fn f()->i3{4i3}", .integer_out_of_range },
        .{ "fn f()->u24{let x=16777216;x}", .integer_out_of_range },
        .{ "fn f()->u127{170141183460469231731687303715884105727u127}", null },
        .{ "fn f()->u128{340282366920938463463374607431768211455u128}", null },
        .{ "fn f()->u7{1u3}", .mismatched_types },
        .{ "fn f()->u7{true} type u7=bool;", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0]));
    }
}
