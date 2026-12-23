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

/// What is wrong with the name alone.
fn check(name: S) ?S {
    if (name.len == 0 or std.mem.eql(u8, name, ".")) return "is the whole workspace: name the files and directories that the script reads";
    if (std.fs.path.isAbsolute(name) or std.mem.findAny(u8, name, "\\:\x00") != null) return "is no name in the workspace's directory, such as `docs`";
    var parts = std.mem.splitScalar(u8, name, '/');
    while (parts.next()) |part| {
        if (std.mem.eql(u8, part, "..")) return "leads upwards: write the name from the workspace's directory, such as `docs`";
        if (part.len == 0 or std.mem.eql(u8, part, ".")) return "is no plain name: write it such as `docs/pages`";
        // Keys, tokens and the whole history of the repository.
        if (part[0] == '.') return "is hidden, and no script gets a hidden file by its name";
    }
    return null;
}

/// No link on the way, because it could lead out, and what it leads to can change after the check.
fn look(a: A, io: Io, real: S, name: S, whole: S) !?S {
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

test "rust.package a build script reads what its package declares of the workspace, by name" {
    const t = std.testing;
    const graph = @import("mod.zig");
    const modules = @import("../host/modules.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "ws/docs", "ws/crates/a", "ws/apart", "ws/.git", "away", "ws/own" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    for ([_][2]S{
        .{ "ws/docs/note.txt", "1" },
        .{ "ws/Cargo.lock", "" },
        .{ "ws/.env", "TOKEN=1" },
        .{ "away/secret", "" },
        .{ "ws/crates/a/build.rs", "fn main() {}" },
        .{ "ws/crates/a/main.rs", "fn main() {}" },
        .{ "ws/apart/build.rs", "fn main() {}" },
        .{ "ws/apart/lib.rs", "" },
        .{ "away/build.rs", "fn main() {}" },
        .{ "away/lib.rs", "" },
        .{ "ws/Cargo.toml", "[workspace]\nmembers = ['crates/*']\nexclude = ['apart']\n" },
        // Neither is of the workspace, and the second one says that it is.
        .{ "ws/apart/Cargo.toml", "[package]\nname = 'apart'\nversion = '1.0.0'\n[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\nbuild-reads = ['docs']\n" },
        .{ "away/Cargo.toml", "[package]\nname = 'away'\nversion = '1.0.0'\nworkspace = '../ws'\n[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\nbuild-reads = ['docs']\n" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) try tmp.dir.symLink(t.io, "../away", "ws/out", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, "ws", a);
    const Reads = struct {
        fn of(b: A, dir: Io.Dir, home: S, list: S, why: *S) ![]const graph.Unit {
            try dir.writeFile(t.io, .{ .sub_path = "ws/crates/a/Cargo.toml", .data = try std.fmt.allocPrint(b, "[package]\nname = 'a'\nversion = '1.0.0'\n[[bin]]\nname = 'a'\npath = 'main.rs'\n[dependencies]\napart = {{ path = '../../apart' }}\naway = {{ path = '../../../away' }}\n[package.metadata.blaze]\nbuild-reads = {s}\n", .{list}) });
            var c: graph.Cache = .{ .a = b, .io = t.io, .until = null, .index_dir = "", .src_dir = "" };
            defer why.* = c.clash;
            return graph.plan(b, &c, try std.fs.path.join(b, &.{ home, "crates", "a" }), .own);
        }
    };
    var why: S = "";
    var keys: [2][32]u8 = undefined;
    for (&keys, [_]S{ "1", "2" }) |*key, text| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/docs/note.txt", .data = text });
        var scripts: usize = 0;
        for (try Reads.of(a, tmp.dir, root, "['docs', 'Cargo.lock']", &why)) |unit| {
            if (unit.target.kind != .build) continue;
            scripts += 1;
            const reads = try modules.siblings(a, t.io, unit);
            if (!std.mem.eql(u8, unit.package.name, "a")) {
                try t.expectEqual(0, reads.len);
                continue;
            }
            try t.expectEqual(2, reads.len);
            for (reads, [_]S{ "docs", "Cargo.lock" }) |path, name| try t.expectEqualStrings(try std.fs.path.join(a, &.{ root, name }), path);
            var planner: modules.Planner = .{ .a = a, .io = t.io };
            key.* = try planner.next(unit, &.{}, null);
        }
        try t.expectEqual(3, scripts);
    }
    // An edit runs the script again.
    try t.expect(!std.mem.eql(u8, &keys[0], &keys[1]));
    for ([_][2]S{
        .{ "['.']", "whole workspace" },
        .{ "['']", "whole workspace" },
        .{ "['../../docs']", "leads upwards" },
        .{ "['docs/../../away']", "leads upwards" },
        .{ "['docs/']", "no plain name" },
        .{ "['/etc/passwd']", "no name in the workspace" },
        .{ "['.env']", "hidden" },
        .{ "['.git']", "hidden" },
        .{ "['docs', 'absent']", "not in the workspace" },
        .{ "['docs/note.txt/deeper']", "not in the workspace" },
        .{ "['out']", "a link in it" },
        .{ "['out/secret']", "a link in it" },
    }) |case| {
        if (@import("builtin").os.tag == .windows and std.mem.startsWith(u8, case[0], "['out")) continue;
        try t.expectError(error.InvalidBuildReads, Reads.of(a, tmp.dir, root, case[0], &why));
        errdefer std.debug.print("{s}: {s}\n", .{ case[0], why });
        try t.expect(std.mem.find(u8, why, case[1]) != null);
    }
    for ([_]S{ "'docs'", "[1]" }) |list| try t.expectError(error.InvalidBuildReads, Reads.of(a, tmp.dir, root, list, &why));
}
