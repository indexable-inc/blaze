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
    return clientOf(a, provider, caller, .{});
}

pub fn clientOf(a: A, provider: Str, caller: Str, options: struct {
    edition: ids.Edition = .rust2021,
    expander: ?@import("proc.zig").Expander = null,
}) !*names.Crate {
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
        .edition = options.edition,
        .expander = options.expander,
        .deps = try a.dupe(names.Dependency, &.{.{ .name = "provider", .crate = lib }}),
    });
    return c;
}

/// The buffer that the last macro call gave.
pub fn newest(c: *const names.Crate) ids.Buffer {
    return @fromBackingInt(@as(u32, @intCast(c.sources().len - 1)));
}

pub const old_assertions = blk: {
    const check = "#[rustc_builtin_macro(assert)] pub macro check() {}";
    const old = "#[rustc_diagnostic_item = \"core_panic_2015_macro\"] pub macro old($x:expr) { { let _ = 1; $x } }";
    break :blk [_]struct { provider: Str, caller: Str }{
        .{ .provider = check ++ old, .caller = "fn f(v: bool) { provider::check!(v, \"message\"); }" },
        .{
            .provider = "",
            .caller = check ++ "#[rustc_macro_transparency = \"transparent\"]" ++ old ++
                "fn f(v: bool) { check!(v, \"message\"); }",
        },
    };
};
