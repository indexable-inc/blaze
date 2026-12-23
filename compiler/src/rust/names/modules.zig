//! Rust module search. Paths stay lexical so a symlink followed by ".." is
//! interpreted by the reader, which also enforces the allowed source roots.
const std = @import("std");
const fs = std.fs.path;
const A = std.mem.Allocator;
const Str = []const u8;
pub const Read = *const fn (A, Str) anyerror!Str;

/// Source paths use `/` on every system, so names, records and file!() do not depend on the host.
/// Windows opens them as they are.
pub fn join(a: A, dir: Str, rel: Str) !Str {
    if (dir.len == 0 or fs.isAbsolute(rel)) return a.dupe(u8, rel);
    return std.mem.concat(a, u8, &.{ dir, if (fs.isSep(dir[dir.len - 1])) "" else "/", rel });
}

pub const Child = struct {
    dir: Dir,
    file: ?Str = null,
    source: ?Str = null,
};

pub const Dir = struct {
    /// A plain foo.rs owns foo/ for default lookup, but a path attribute
    /// directly in foo.rs still starts beside the source file.
    explicit: Str,
    implicit: Str,

    pub fn root(file: Str) Dir {
        return both(fs.dirname(file) orelse "");
    }

    fn both(base: Str) Dir {
        return .{ .explicit = base, .implicit = base };
    }

    /// The caller supplies the unescaped path attribute after cfg expansion.
    /// read returns FileNotFound only if this candidate does not exist.
    /// `a` holds the file's name, and `texts` the source and the directory.
    pub fn child(self: Dir, a: A, texts: A, name: Str, path: ?Str, inline_: bool, read: Read) !Child {
        if (path) |p| {
            if (std.mem.findScalar(u8, p, 0) != null) return error.InvalidModulePath;
            const target = try join(texts, self.explicit, p);
            if (inline_) return .{ .dir = both(target) };
            return .{ .dir = root(target), .file = try a.dupe(u8, target), .source = try read(texts, target) };
        }

        const stem = try join(texts, self.implicit, name);
        if (inline_) return .{ .dir = both(stem) };

        for (@import("../paths.zig").extensions) |ext| {
            const plain = try std.mem.concat(texts, u8, &.{ stem, ext });
            const nested = try std.mem.concat(texts, u8, &.{ stem, "/mod", ext });
            const one = try candidate(texts, read, plain);
            const two = try candidate(texts, read, nested);
            if (one) |src| {
                if (two != null) return error.AmbiguousModuleFile;
                return .{
                    .dir = .{ .explicit = self.implicit, .implicit = stem },
                    .file = try a.dupe(u8, plain),
                    .source = src,
                };
            }
            if (two) |src| return .{ .dir = both(stem), .file = try a.dupe(u8, nested), .source = src };
        }
        return error.FileNotFound;
    }
};

fn candidate(a: A, read: Read, path: Str) !?Str {
    return read(a, path) catch |err| switch (err) {
        error.FileNotFound => null,
        else => return err,
    };
}

test "rust.names modules distinguish file, inline, path and default directories" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const read = struct {
        fn open(_: A, path: Str) !Str {
            if (std.mem.eql(u8, path, "locked/mod.rs")) return error.AccessDenied;
            for ([_]Str{
                "plain.rs",
                "plain/nested/mod.rs",
                "plain/nested/leaf.rs",
                "plain/block/other.rs",
                "alt/chosen.rs",
                "alt/leaf.rs",
                "both.rs",
                "both/mod.rs",
                "locked.rs",
                "blaze.bl",
                "blaze/part/mod.bl",
                "blaze/part/old.rs",
            }) |file| {
                if (std.mem.eql(u8, path, file)) return file;
            }
            return error.FileNotFound;
        }
    }.open;

    const root = Dir.root("entry.rs");
    const plain = try root.child(a, a, "plain", null, false, read);
    const nested = try plain.dir.child(a, a, "nested", null, false, read);
    const block = try plain.dir.child(a, a, "block", null, true, read);
    try t.expect(block.file == null and block.source == null);
    const chosen = try plain.dir.child(a, a, "alias", "alt/chosen.rs", false, read);
    const alt = try root.child(a, a, "outer", "alt", true, read);
    const Case = struct { dir: Dir, path: ?Str = null, want: Str };
    for ([_]Case{
        .{ .dir = nested.dir, .want = "plain/nested/leaf.rs" },
        .{ .dir = block.dir, .path = "other.rs", .want = "plain/block/other.rs" },
        .{ .dir = chosen.dir, .want = "alt/leaf.rs" },
        .{ .dir = alt.dir, .want = "alt/leaf.rs" },
    }) |case| {
        const leaf = try case.dir.child(a, a, "leaf", case.path, false, read);
        try t.expectEqualStrings(case.want, leaf.file.?);
        try t.expectEqualStrings(case.want, leaf.source.?);
    }

    const part = try (try root.child(a, a, "blaze", null, false, read)).dir.child(a, a, "part", null, false, read);
    try t.expectEqualStrings("blaze/part/mod.bl", part.file.?);
    try t.expectEqualStrings("blaze/part/old.rs", (try part.dir.child(a, a, "old", null, false, read)).file.?);

    try t.expectError(error.FileNotFound, root.child(a, a, "plain", "missing.rs", false, read));
    try t.expectError(error.FileNotFound, root.child(a, a, "missing", null, false, read));
    try t.expectError(error.AmbiguousModuleFile, root.child(a, a, "both", null, false, read));
    try t.expectError(error.AccessDenied, root.child(a, a, "locked", null, false, read));
}
