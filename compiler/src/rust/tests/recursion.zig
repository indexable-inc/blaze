//! `recursion_limit` decides how deep the solver and auto-deref go. Expected results are rustc's.
const std = @import("std");
const compile = @import("../compile.zig");
const mono = @import("../mono/mod.zig");
const programs = @import("programs.zig");
const t = std.testing;

fn run(comptime limit: []const u8, source: []const u8) !void {
    return programs.expectProgram(limit ++ programs.items, source, 7);
}

fn refused(comptime limit: []const u8, source: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    const whole = try std.mem.concat(a, u8, &.{ limit ++ programs.items, source, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" });
    if (compile.singleEdition(a, whole, null, &product, .rust2024)) return error.DeeperThanTheLimit else |err| if (err == error.OutOfMemory) return err;
}

/// `W<W<..>>`, `n` deep.
fn nested(a: std.mem.Allocator, n: usize) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    for (0..n) |_| try out.appendSlice(a, "W<");
    try out.appendSlice(a, "i32");
    try out.appendNTimes(a, '>', n);
    return out.items;
}

test "rust.recursion a goal goes as deep as the crate says" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const text = "struct W<T>(T); trait N { fn n() -> i32; } impl N for i32 { fn n() -> i32 { 7 } } impl<T: N> N for W<T> { fn n() -> i32 { T::n() } } fn f() -> i32 { <";
    const shallow = try std.mem.concat(a, u8, &.{ text, try nested(a, 100), " as N>::n() }" });
    const deep = try std.mem.concat(a, u8, &.{ text, try nested(a, 200), " as N>::n() }" });
    try run("", shallow);
    try run("#![recursion_limit = \"300\"]", deep);
    try refused("", deep);
    try refused("#![recursion_limit = \"50\"]", shallow);
}
