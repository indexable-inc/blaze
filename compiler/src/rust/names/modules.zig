//! Rust module search. Paths stay lexical so a symlink followed by ".." is
//! interpreted by the reader, which also enforces the allowed source roots.
const std = @import("std");
const fs = std.fs.path;
const A = std.mem.Allocator;
const Str = []const u8;
pub const Read = *const fn (A, Str) anyerror!Str;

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
    pub fn child(self: Dir, a: A, name: Str, path: ?Str, inline_: bool, read: Read) !Child {
        if (path) |p| {
            if (std.mem.findScalar(u8, p, 0) != null) return error.InvalidModulePath;
            const target = if (fs.isAbsolute(p)) p else try fs.join(a, &.{ self.explicit, p });
            if (inline_) return .{ .dir = both(target) };
            return .{ .dir = root(target), .file = target, .source = try read(a, target) };
        }

        const stem = try fs.join(a, &.{ self.implicit, name });
        if (inline_) return .{ .dir = both(stem) };

        const plain = try std.mem.concat(a, u8, &.{ stem, ".rs" });
        const nested = try fs.join(a, &.{ stem, "mod.rs" });
        const one = try candidate(a, read, plain);
        const two = try candidate(a, read, nested);
        if (one) |src| {
            if (two != null) return error.AmbiguousModuleFile;
            return .{
                .dir = .{ .explicit = self.implicit, .implicit = stem },
                .file = plain,
                .source = src,
            };
        }
        return .{ .dir = both(stem), .file = nested, .source = two orelse return error.FileNotFound };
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
            const s = fs.sep_str;
            if (std.mem.eql(u8, path, "locked" ++ s ++ "mod.rs")) return error.AccessDenied;
            for ([_]Str{
                "plain.rs",
                "plain" ++ s ++ "nested" ++ s ++ "mod.rs",
                "plain" ++ s ++ "nested" ++ s ++ "leaf.rs",
                "plain" ++ s ++ "block" ++ s ++ "other.rs",
                "alt" ++ s ++ "chosen.rs",
                "alt" ++ s ++ "leaf.rs",
                "both.rs",
                "both" ++ s ++ "mod.rs",
                "locked.rs",
            }) |file| {
                if (std.mem.eql(u8, path, file)) return file;
            }
            return error.FileNotFound;
        }
    }.open;

    const root = Dir.root("entry.rs");
    const plain = try root.child(a, "plain", null, false, read);
    const nested = try plain.dir.child(a, "nested", null, false, read);
    const block = try plain.dir.child(a, "block", null, true, read);
    try t.expect(block.file == null and block.source == null);
    const chosen = try plain.dir.child(a, "alias", "alt" ++ fs.sep_str ++ "chosen.rs", false, read);
    const alt = try root.child(a, "outer", "alt", true, read);
    const Case = struct { dir: Dir, path: ?Str = null, want: Str };
    for ([_]Case{
        .{ .dir = nested.dir, .want = "plain/nested/leaf.rs" },
        .{ .dir = block.dir, .path = "other.rs", .want = "plain/block/other.rs" },
        .{ .dir = chosen.dir, .want = "alt/leaf.rs" },
        .{ .dir = alt.dir, .want = "alt/leaf.rs" },
    }) |case| {
        const leaf = try case.dir.child(a, "leaf", case.path, false, read);
        const want = try a.dupe(u8, case.want);
        std.mem.replaceScalar(u8, want, '/', fs.sep);
        try t.expectEqualStrings(want, leaf.file.?);
        try t.expectEqualStrings(want, leaf.source.?);
    }

    try t.expectError(error.FileNotFound, root.child(a, "plain", "missing.rs", false, read));
    try t.expectError(error.FileNotFound, root.child(a, "missing", null, false, read));
    try t.expectError(error.AmbiguousModuleFile, root.child(a, "both", null, false, read));
    try t.expectError(error.AccessDenied, root.child(a, "locked", null, false, read));
}
