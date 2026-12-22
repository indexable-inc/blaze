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

test "rust.recursion a proof goes as deep as rustc's" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const one = "struct W<T>(T); trait N { fn n() -> i32 { 7 } } impl N for i32 {} impl<T: N> N for W<T> {} fn f() -> i32 { <";
    // Two impls a level.
    const two = "struct W<T>(T); trait N { fn n() -> i32 { 7 } } trait M {} impl N for i32 {} impl<T: N> M for T {} impl<T: M> N for W<T> {} fn f() -> i32 { <";
    // A bound names an alias, whose value is no goal of its own.
    const alias = "struct W<T>(T); trait P {} impl P for i32 {} trait Q { type R; } trait N { fn n() -> i32 { 7 } } impl Q for i32 { type R = i32; } impl<T: Q> Q for W<T> where <T as Q>::R: P { type R = i32; } impl<T: Q> N for T {} fn f() -> i32 { <";
    inline for (.{
        .{ "", one, 256 },
        .{ "#![recursion_limit = \"50\"]", one, 100 },
        .{ "#![recursion_limit = \"300\"]", one, 600 },
        .{ "#![recursion_limit = \"50\"]", two, 50 },
        .{ "#![recursion_limit = \"50\"]", alias, 99 },
    }) |row| {
        const limit, const text, const deepest = row;
        try run(limit, try std.mem.concat(a, u8, &.{ text, try nested(a, deepest), " as N>::n() }" }));
        try refused(limit, try std.mem.concat(a, u8, &.{ text, try nested(a, deepest + 1), " as N>::n() }" }));
    }
    // The size of a last field is no goal.
    try run("#![recursion_limit = \"20\"]", try std.mem.concat(a, u8, &.{ "struct W<T>(T); fn g<T>() -> i32 { 7 } fn f() -> i32 { g::<", try nested(a, 80), ">() }" }));
}
