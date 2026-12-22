//! Every stage takes source as deep as rust/nesting.zig says, on the stack that a program has.
const std = @import("std");
const nesting = @import("../nesting.zig");
const programs = @import("programs.zig");

fn deep(open: []const u8, inner: []const u8, close: []const u8, n: usize) ![]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(std.testing.allocator);
    for (0..n) |_| try out.appendSlice(std.testing.allocator, open);
    try out.appendSlice(std.testing.allocator, inner);
    for (0..n) |_| try out.appendSlice(std.testing.allocator, close);
    return out.toOwnedSlice(std.testing.allocator);
}

test "rust.nesting a sum of as many terms as the limit goes through every stage" {
    const n = nesting.limit - 24;
    const source = try deep("", "fn f()->i32{let a=1; a", "+a", n);
    defer std.testing.allocator.free(source);
    const whole = try std.mem.concat(std.testing.allocator, u8, &.{ source, "}" });
    defer std.testing.allocator.free(whole);
    try programs.expectSourceIn(.rust2024, whole, n + 1);
}

test "rust.nesting blocks in each other go through every stage" {
    const source = try deep("if a==1{let _b=a; ", "return 7;", "}", 300);
    defer std.testing.allocator.free(source);
    const whole = try std.mem.concat(std.testing.allocator, u8, &.{ "fn f()->i32{let a=1; ", source, "a}" });
    defer std.testing.allocator.free(whole);
    try programs.expectSourceIn(.rust2024, whole, 7);
}
