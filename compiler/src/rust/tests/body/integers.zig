const std = @import("std");

test "rust.ext_types integer literals and shadowing" {
    const check = @import("../solve.zig").check;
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
