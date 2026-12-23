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

test "rust.ext_types scaled literals run natively" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const rust = @import("../../mod.zig");
    const reduced = rust.mono.reduced;
    const header = reduced[0..std.mem.indexOf(u8, reduced, "pub const fn identity").?];
    const entry = "\n#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { ";
    const Case = struct { i32, []const u8, []const u8 };
    for ([_]Case{
        .{ 10_000, "", "10k" },
        .{ 1_500, "", "1.5k" },
        .{ 2_097_152, "", "let bytes: u64 = 2MiB; bytes as i32" },
        .{ 7, "", "match 4096 { 4KiB => 7, _ => 0 }" },
        .{ 1_000_000, "const N: i32 = 1_000k;", "N" },
        .{ 500, "#[rustc_intrinsic] const fn size_of<T>() -> usize;", "size_of::<[u8; 0.5k]>() as i32" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try std.mem.concat(a, u8, &.{ header, case[1], entry, case[2], " }" });
        var out: rust.mono.Product = .{};
        errdefer std.debug.print("{s} {s}: {?s}\n", .{ case[1], case[2], out.fault });
        try rust.compile.single(a, source, null, &out);
        const code = try @import("../../../codegen/tests/calling.zig").publish(a, &out.module);
        const main = try code.getFn(*const fn () callconv(.c) i32, out.entry);
        try std.testing.expectEqual(case[0], main());
    }
}
