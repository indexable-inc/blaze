//! Paths as text. What a person, a record or a generated source sees has `/` on every system.
const std = @import("std");
const mem = std.mem;

/// What a source file's name ends with. A `.rs` file is taken before a `.bl` file of the same name.
pub const extensions = [_]S{ ".rs", ".bl" };

/// Whether this names a source file of the language, with either ending.
pub fn isSource(name: S) bool {
    return for (extensions) |ext| {
        if (mem.endsWith(u8, name, ext)) break true;
    } else false;
}

/// Whether the file is in our own language by its name. It can still be on a Rust edition.
pub fn isBlazeFile(name: S) bool {
    return mem.endsWith(u8, name, ".bl");
}

/// Edition planning from a path. A missing Cargo target path stays Blaze, as a non-`.rs` name did.
pub fn plannedBlaze(name: S) bool {
    return name.len == 0 or isBlazeFile(name);
}

const path = std.fs.path;
const A = std.mem.Allocator;
const S = []const u8;

/// Every source file below `root_dir`, by name.
pub fn collectSources(allocator: A, io: std.Io, root_dir: S) ![][]u8 {
    var dir = if (path.isAbsolute(root_dir))
        try std.Io.Dir.openDirAbsolute(io, root_dir, .{ .iterate = true })
    else
        try std.Io.Dir.cwd().openDir(io, root_dir, .{ .iterate = true });
    defer dir.close(io);
    var walker = try dir.walk(allocator);
    defer walker.deinit();
    var paths: std.ArrayList([]u8) = .empty;
    errdefer {
        for (paths.items) |p| allocator.free(p);
        paths.deinit(allocator);
    }
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file or !isSource(entry.basename)) continue;
        const p = try path.join(allocator, &.{ root_dir, entry.path });
        errdefer allocator.free(p);
        try paths.append(allocator, p);
    }
    const Order = struct {
        fn less(_: void, a: []u8, b: []u8) bool {
            return mem.lessThan(u8, a, b);
        }
    };
    mem.sort([]u8, paths.items, {}, Order.less);
    return paths.toOwnedSlice(allocator);
}

/// A copy with `/` between its parts. Windows opens such a path too.
pub fn slashed(a: A, file: S) A.Error!S {
    return from(a, file, path.sep);
}

fn from(a: A, file: S, sep: u8) A.Error!S {
    const out = try a.dupe(u8, file);
    // Elsewhere a backslash is part of a name.
    if (sep != '/') mem.replaceScalar(u8, out, sep, '/');
    return out;
}

/// The part of `file` below `dir`, or null when it lies elsewhere. Both are canonical.
pub fn below(dir: S, file: S) ?S {
    if (file.len <= dir.len or !mem.startsWith(u8, file, dir) or !path.isSep(file[dir.len])) return null;
    return file[dir.len + 1 ..];
}

/// How a file is named to people: from `dir` when it lies there.
pub fn shown(a: A, dir: S, file: S) A.Error!S {
    return slashed(a, below(dir, file) orelse file);
}

test "rust.session paths are shown with slashes, from the directory they lie in" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualStrings("C:/dep/src/lib.rs", try from(a, "C:\\dep\\src/lib.rs", '\\'));
    try t.expectEqualStrings("a\\b/c", try from(a, "a\\b/c", '/'));
    const root = try path.join(a, &.{ "work", "app" });
    const file = try path.join(a, &.{ root, "src", "lib.rs" });
    try t.expectEqualStrings("src/lib.rs", try shown(a, root, file));
    try t.expectEqualStrings("work/app/src/lib.rs", try shown(a, "other", file));
    try t.expectEqual(null, below(root, root));
    try t.expectEqual(null, below(root, "work/apple"));
}
