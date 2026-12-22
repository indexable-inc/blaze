//! The archives that build scripts made for a program: which `cargo:rustc-link-lib` lines ask for one, and where it is.
const std = @import("std");
const names = @import("../rust/names/crate.zig");
const Archive = @import("../rust/mono/mod.zig").Archive;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

/// `[KIND[:MODIFIERS]=]NAME[:RENAME]`, as rustc reads it.
const Wanted = struct {
    name: S,
    /// Without `static` a library of the system may have the name too.
    static: bool = false,
    whole: bool = false,

    fn parse(text: S) ?Wanted {
        var w: Wanted = .{ .name = text };
        if (std.mem.findScalar(u8, text, '=')) |eq| {
            w.name = text[eq + 1 ..];
            var parts = std.mem.splitScalar(u8, text[0..eq], ':');
            w.static = std.mem.eql(u8, parts.first(), "static");
            if (!w.static) return null;
            if (parts.next()) |all| {
                var each = std.mem.splitScalar(u8, all, ',');
                while (each.next()) |m| if (std.mem.eql(u8, m, "+whole-archive")) {
                    w.whole = true;
                };
            }
        }
        if (std.mem.findScalar(u8, w.name, ':')) |colon| w.name = w.name[colon + 1 ..];
        return if (w.name.len == 0) null else w;
    }
};

pub const Missing = struct { crate: S, library: S };

/// Those of `root` and of all that it depends on, each before what it depends on. `missing` is set where a script
/// asks for an archive that is not there.
pub fn find(a: A, io: Io, root: *const names.Crate, missing: *?Missing) ![]const Archive {
    var walk: Walk = .{ .a = a, .io = io };
    try walk.visit(root, missing);
    return walk.found.items;
}

const Walk = struct {
    a: A,
    io: Io,
    seen: std.AutoHashMapUnmanaged(*const names.Crate, void) = .empty,
    paths: std.StringHashMapUnmanaged(void) = .empty,
    found: std.ArrayList(Archive) = .empty,

    fn visit(w: *Walk, c: *const names.Crate, missing: *?Missing) !void {
        if ((try w.seen.getOrPut(w.a, c)).found_existing) return;
        each: for (c.options.links) |text| {
            const wanted = Wanted.parse(text) orelse continue;
            const file = try std.fmt.allocPrint(w.a, "lib{s}.a", .{wanted.name});
            for (c.options.link_dirs) |dir| {
                const path = try std.fs.path.join(w.a, &.{ place(dir) orelse continue, file });
                if ((try w.paths.getOrPut(w.a, path)).found_existing) continue :each;
                const bytes = Io.Dir.cwd().readFileAlloc(w.io, path, w.a, .limited(1 << 30)) catch |err| switch (err) {
                    error.FileNotFound, error.NotDir => {
                        _ = w.paths.remove(path);
                        continue;
                    },
                    else => return err,
                };
                try w.found.append(w.a, .{ .name = wanted.name, .bytes = bytes, .whole = wanted.whole });
                continue :each;
            }
            if (wanted.static and missing.* == null) missing.* = .{ .crate = c.options.name, .library = wanted.name };
        }
        for (c.options.deps) |dep| try w.visit(dep.crate, missing);
    }
};

/// Null for a directory that holds other things.
fn place(text: S) ?S {
    const eq = std.mem.findScalar(u8, text, '=') orelse return text;
    const kind = std.meta.stringToEnum(enum { native, all, dependency, crate, framework }, text[0..eq]) orelse return text;
    return switch (kind) {
        .native, .all => text[eq + 1 ..],
        .dependency, .crate, .framework => null,
    };
}

test "project.archives lines that ask for a library" {
    const t = std.testing;
    for ([_]struct { S, ?Wanted }{
        .{ "static=x", .{ .name = "x", .static = true } },
        .{ "static:+whole-archive,-bundle=x", .{ .name = "x", .static = true, .whole = true } },
        .{ "static=x:y", .{ .name = "y", .static = true } },
        .{ "x", .{ .name = "x" } },
        .{ "dylib=x", null },
        .{ "framework=Security", null },
        .{ "static=", null },
    }) |case| try t.expectEqualDeep(case[1], Wanted.parse(case[0]));
    try t.expectEqualStrings("/a=b", place("/a=b").?);
    try t.expectEqualStrings("/a", place("native=/a").?);
    try t.expectEqual(null, place("dependency=/a"));
}
