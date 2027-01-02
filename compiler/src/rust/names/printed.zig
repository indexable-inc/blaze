//! The names of source files as a program and a message show them.
const std = @import("std");
const paths = @import("../paths.zig");
const add = @import("../../store/file_hash.zig").add;
const number = @import("../../store/file_hash.zig").number;
const mem = std.mem;
const testing = std.testing;
const A = mem.Allocator;
const Str = []const u8;

/// The directory that another name stands for.
pub const Printed = struct {
    dir: Str,
    /// Empty leaves the path below `dir`.
    as: Str,

    const Parts = struct {
        as: Str = "",
        path: Str,
        /// `path` is below `dir`, and printed with `/` on every system. Any other path is printed as it is.
        below: bool = false,
    };

    fn parts(printed: ?Printed, path: Str) Parts {
        const p = printed orelse return .{ .path = path };
        return .{ .as = p.as, .path = paths.below(p.dir, path) orelse return .{ .path = path }, .below = true };
    }

    pub fn file(p: Printed, a: A, path: Str) !Str {
        const x = parts(p, path);
        if (!x.below) return path;
        const rest = try paths.slashed(a, x.path);
        if (x.as.len == 0) return rest;
        defer a.free(rest);
        return mem.concat(a, u8, &.{ x.as, "/", rest });
    }

    /// Hashes the prefix and path separately, applying the same separator rules as `file` without allocating.
    pub fn hash(printed: ?Printed, path: Str, h: anytype) void {
        const x = parts(printed, path);
        add(h, x.as);
        if (!x.below or std.fs.path.sep == '/') return add(h, x.path);
        number(h, x.path.len);
        for (x.path) |c| h.update(&.{if (c == std.fs.path.sep) '/' else c});
    }
};

test "rust.names a printed path replaces only the directory it stands for" {
    const t = testing;
    const p: Printed = .{ .dir = "/a/library", .as = "/rustc/c0/library" };
    inline for (.{
        .{ "/a/library/core/src/lib.rs", "/rustc/c0/library/core/src/lib.rs" },
        .{ "/a/library2/core.rs", "/a/library2/core.rs" },
        .{ "src/lib.rs", "src/lib.rs" },
    }) |case| {
        const got = try p.file(t.allocator, case[0]);
        defer if (got.ptr != @as(Str, case[0]).ptr) t.allocator.free(got);
        try t.expectEqualStrings(case[1], got);
    }
    const own = try (Printed{ .dir = "/a/app", .as = "" }).file(t.allocator, "/a/app/src/main.rs");
    defer t.allocator.free(own);
    try t.expectEqualStrings("src/main.rs", own);
}

test "rust.names the hash of a printed path has no directory that a name stands for" {
    const t = testing;
    const hash = struct {
        fn run(printed: ?Printed, file: Str) [32]u8 {
            var h = std.crypto.hash.sha2.Sha256.init(.{});
            Printed.hash(printed, file, &h);
            return h.finalResult();
        }
    }.run;
    const wt_a = hash(.{ .dir = "/tmp/wt-a", .as = "" }, "/tmp/wt-a/src/lib.rs");
    const wt_b = hash(.{ .dir = "/other/wt-b", .as = "" }, "/other/wt-b/src/lib.rs");
    const other_file = hash(.{ .dir = "/other/wt-b", .as = "" }, "/other/wt-b/src/main.rs");
    const prefixed = hash(.{ .dir = "/lib", .as = "/rustc/abc/library" }, "/lib/src/lib.rs");
    try t.expectEqual(wt_a, wt_b);
    try t.expect(!mem.eql(u8, &wt_a, &other_file));
    try t.expect(!mem.eql(u8, &wt_a, &prefixed));
}
