//! Which files the sources of a package may name, by `include_str!`, `include_bytes!`, `include!`, `#[path]` or a
//! module that is a link. A package of the caller's own workspace may name any file of that workspace. The path stands
//! in the source, so it is the declaration, and the file is an input like the package's own files. A package from
//! anywhere else stays in its own directory: nobody of the workspace wrote its paths, and what it embeds is in a
//! program that it helped to write. A package of git may name files of the repository that it was fetched with, which
//! all come from its author. The rules hold for the path as it is written and for the place that it leads to.
const std = @import("std");
const below = @import("../paths.zig").below;
const path = std.fs.path;
const S = []const u8;

pub const Refusal = error{ OutsideSourceRoot, OutsideWorkspace, HiddenFile, UnforeseenFile };

pub const Reach = struct {
    /// Canonical directories, with all below them, or single files. The first is the package's own.
    dirs: []const S = &.{},
    /// See `Package.workspace`.
    workspace: ?S = null,
    /// A build script, a macro crate or what one of them uses is named by its content before it compiles. So of the
    /// workspace it gets only the files that are in `dirs`, which `host/modules.zig` found in its sources.
    foreseen: bool = false,

    /// The directory of the reach in which `file` lies. It has no `..` in it.
    pub fn check(r: Reach, file: S) Refusal!S {
        for (r.dirs) |dir| {
            if (below(dir, file) != null) return dir;
            if (std.mem.eql(u8, dir, file)) return path.dirname(file) orelse error.OutsideSourceRoot;
        }
        const root = r.workspace orelse return error.OutsideSourceRoot;
        const name = below(root, file) orelse return error.OutsideWorkspace;
        if (hidden(name)) return error.HiddenFile;
        return if (r.foreseen) error.UnforeseenFile else root;
    }
};

/// Keys, tokens and the whole history of a repository have such names.
pub fn hidden(name: S) bool {
    var parts = std.mem.tokenizeAny(u8, name, if (path.sep == '/') "/" else "/\\");
    while (parts.next()) |part| if (part[0] == '.') return true;
    return false;
}

/// The reason, for whoever wrote the path. Null for any other error.
pub fn why(err: anyerror) ?S {
    return switch (err) {
        error.OutsideSourceRoot => "it lies outside this package, and only a package of your own workspace may name files elsewhere in the workspace",
        error.OutsideWorkspace => "it lies outside the workspace, or for a package of git outside its repository, or a link leads there",
        error.HiddenFile => "it is hidden, and no package may name a hidden file outside its own directory",
        error.UnforeseenFile => "a build script, a macro crate and what they use must name a file outside the package as one plain text, such as `include_str!(\"../../assets/a.txt\")`",
        error.SourceChanged => "it changed while it was read",
        else => null,
    };
}

test "rust.package a member names files of its workspace, and another package only its own" {
    if (path.sep != '/') return error.SkipZigTest;
    const t = std.testing;
    const member: Reach = .{ .dirs = &.{ "/ws/app", "/store" }, .workspace = "/ws" };
    const guest: Reach = .{ .dirs = &.{"/ws/vendor/guest"} };
    const script: Reach = .{ .dirs = &.{ "/ws/app", "/ws/shared/a.rs" }, .workspace = "/ws", .foreseen = true };
    for ([_]struct { S, Refusal!S, Refusal!S, Refusal!S }{
        .{ "/ws/app/src/lib.rs", "/ws/app", error.OutsideSourceRoot, "/ws/app" },
        .{ "/ws/app/.made/a.rs", "/ws/app", error.OutsideSourceRoot, "/ws/app" },
        .{ "/ws/shared/a.rs", "/ws", error.OutsideSourceRoot, "/ws/shared" },
        .{ "/ws/shared/b.rs", "/ws", error.OutsideSourceRoot, error.UnforeseenFile },
        .{ "/ws/application/a", "/ws", error.OutsideSourceRoot, error.UnforeseenFile },
        .{ "/ws/vendor/guest/a", "/ws", "/ws/vendor/guest", error.UnforeseenFile },
        .{ "/ws/.env", error.HiddenFile, error.OutsideSourceRoot, error.HiddenFile },
        .{ "/ws/.git/config", error.HiddenFile, error.OutsideSourceRoot, error.HiddenFile },
        .{ "/ws/other/deep/.env", error.HiddenFile, error.OutsideSourceRoot, error.HiddenFile },
        .{ "/ws/other/.cache/deep/a", error.HiddenFile, error.OutsideSourceRoot, error.HiddenFile },
        .{ "/ws", error.OutsideWorkspace, error.OutsideSourceRoot, error.OutsideWorkspace },
        .{ "/ws-other/a", error.OutsideWorkspace, error.OutsideSourceRoot, error.OutsideWorkspace },
        .{ "/etc/passwd", error.OutsideWorkspace, error.OutsideSourceRoot, error.OutsideWorkspace },
        .{ "/store/made.rs", "/store", error.OutsideSourceRoot, error.OutsideWorkspace },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[0]});
        inline for (.{ member, guest, script }, 1..) |reach, i| {
            if (row[i]) |dir| {
                try t.expectEqualStrings(dir, try reach.check(row[0]));
            } else |err| {
                try t.expectError(err, reach.check(row[0]));
            }
        }
    }
}
