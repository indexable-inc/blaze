//! What a build script reads of its workspace beside its own package, because the package says so in its Cargo.toml:
//!   [package.metadata.blaze]
//!   build-reads = ["docs", "Cargo.lock"]
//! Each is a file or a directory by its name in the workspace's directory, and an input of the script as the package is:
//! an edit there runs the script again. A script and its workspace come from the same hand, so the package's own word
//! is enough for what lies in it. It is not enough for anything outside, and a package from elsewhere, such as the
//! registry, gets nothing by it.
const std = @import("std");
const m = @import("model.zig");
const workspace = @import("workspace.zig");
const paths = @import("../paths.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = m.S;

/// The packages with what their scripts read, by absolute paths. `why` says what is wrong with a name.
pub fn settle(a: A, io: Io, root: S, nodes: []m.Node, why: *S) !void {
    for (nodes) |*n| {
        const names = n.pkg.wanted_reads;
        if (names.len == 0 or !try workspace.isMember(a, io, root, n.pkg.dir)) continue;
        const real = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
        const found = try a.alloc(S, names.len);
        for (names, found) |name, *to| {
            to.* = try std.fs.path.resolve(a, &.{ real, name });
            const fault = check(name) orelse try look(a, io, real, name, to.*) orelse continue;
            why.* = try std.fmt.allocPrint(a, "{s}/Cargo.toml: build-reads: `{s}` {s}", .{ n.pkg.dir, name, fault });
            return error.InvalidBuildReads;
        }
        n.pkg.build_reads = found;
    }
}

/// What is wrong with the name alone. `test_writes.zig` asks the same.
pub fn check(name: S) ?S {
    if (name.len == 0 or std.mem.eql(u8, name, ".")) return "is the whole workspace: name the files and directories in it that are needed";
    if (std.fs.path.isAbsolute(name) or std.mem.findAny(u8, name, "\\:\x00") != null) return "is no name in the workspace's directory, such as `docs`";
    var parts = std.mem.splitScalar(u8, name, '/');
    while (parts.next()) |part| {
        if (std.mem.eql(u8, part, "..")) return "leads upwards: write the name from the workspace's directory, such as `docs`";
        if (part.len == 0 or std.mem.eql(u8, part, ".")) return "is no plain name: write it such as `docs/pages`";
        // Keys, tokens and the whole history of the repository.
        if (part[0] == '.') return "is hidden, and nothing hidden is given by its name";
    }
    return null;
}

/// No link on the way, because it could lead out, and what it leads to can change after the check.
pub fn look(a: A, io: Io, real: S, name: S, whole: S) !?S {
    var end: usize = 0;
    while (end < name.len) {
        end = std.mem.findScalarPos(u8, name, end + 1, '/') orelse name.len;
        const stat = Io.Dir.cwd().statFile(io, try std.fs.path.join(a, &.{ real, name[0..end] }), .{ .follow_symlinks = false }) catch |err| switch (err) {
            error.FileNotFound, error.NotDir => return "is not in the workspace",
            else => return err,
        };
        switch (stat.kind) {
            .sym_link => return "has a link in it: name what the link leads to",
            .directory => {},
            .file => if (end != name.len) return "is not in the workspace",
            else => return "is neither a file nor a directory",
        }
    }
    // Where the file system does not tell a from A.
    if (!std.mem.eql(u8, whole, try Io.Dir.cwd().realPathFileAlloc(io, whole, a))) return "is written otherwise in the workspace";
    return null;
}
