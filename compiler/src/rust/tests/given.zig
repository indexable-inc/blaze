const std = @import("std");
const names = @import("../names/crate.zig");
const Symbols = @import("../symbols.zig").Symbols;

fn unread(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
    return error.NoSource;
}

fn collect(a: std.mem.Allocator, source: []const u8, edition: @import("../ids.zig").Edition) !names.Crate {
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    return names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .source = source,
        .read = unread,
        .edition = edition,
    });
}

test "rust.ext_types given opt-outs belong to the declaring type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const c = try collect(arena.allocator(),
        \\#[blaze::no(Debug)] #[blaze::no(Clone)] struct Secret(u8);
        \\#[blaze::no(Eq)] #[blaze::no(Hash)] #[blaze::no(PartialEq)] enum Event { Ready, Data(u32) }
    , .blaze2027);
    try std.testing.expectEqual(0, c.faults().len);
    var seen: usize = 0;
    for (c.children(c.rootModule().?)) |d| {
        const blocked = c.metadata.items[d.index].no_given;
        if (c.column(d, .kind) == .struct_) {
            try std.testing.expect(blocked.contains(.Debug) and blocked.contains(.Clone) and !blocked.contains(.Eq));
        } else if (c.column(d, .kind) == .enum_) {
            try std.testing.expect(blocked.contains(.Eq) and blocked.contains(.Hash) and blocked.contains(.PartialEq) and !blocked.contains(.Debug));
        } else continue;
        seen += 1;
    }
    try std.testing.expectEqual(2, seen);
}

test "rust.ext_types given opt-outs reject misspellings, choices and wrong targets" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_][]const u8{
        "#[blaze::no(Debgu)] struct S;",
        "#[blaze::no(Copy)] struct S;",
        "#[blaze::no(Ord)] struct S;",
        "#[blaze::no(PartialOrd)] struct S;",
        "#[blaze::no(Default)] struct S;",
        "#[blaze::no()] struct S;",
        "#[blaze::no(Clone, Debug)] struct S;",
        "#[blaze::no(Debug)] union U { x: u8 }",
        "#[blaze::no(Clone)] fn f() {}",
    }) |source| {
        const c = try collect(arena.allocator(), source, .blaze2027);
        try std.testing.expectEqual(1, c.faults().len);
        try std.testing.expect(c.faults()[0].code == .invalid_attribute);
    }
    const dup = try collect(arena.allocator(), "#[blaze::no(Debug)] #[blaze::no(Debug)] struct S;", .blaze2027);
    try std.testing.expectEqual(1, dup.faults().len);
    try std.testing.expect(dup.faults()[0].code == .duplicate);
}
