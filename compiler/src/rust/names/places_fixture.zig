//! Two crates for the tests of where a macro's tokens stand.
const std = @import("std");
const ids = @import("../ids.zig");
const names = @import("crate.zig");
const Str = []const u8;
const A = std.mem.Allocator;
const t = std.testing;

pub fn read(_: A, _: Str) !Str {
    return error.FileNotFound;
}

/// The crate `caller`, which has the crate `provider` under that name.
pub fn client(a: A, provider: Str, caller: Str) !*names.Crate {
    return clientOf(a, provider, caller, .rust2021);
}

pub fn clientOf(a: A, provider: Str, caller: Str, edition: ids.Edition) !*names.Crate {
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const lib = try a.create(names.Crate);
    lib.* = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = "lib.rs",
        .source = provider,
        .read = read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, lib.faults().len);
    const c = try a.create(names.Crate);
    c.* = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "caller",
        .file = "main.rs",
        .source = caller,
        .read = read,
        .edition = edition,
        .deps = &.{.{ .name = "provider", .crate = lib }},
    });
    return c;
}

/// The buffer that the last macro call gave.
pub fn newest(c: *const names.Crate) ids.Buffer {
    return @fromBackingInt(@as(u32, @intCast(c.sources().len - 1)));
}
