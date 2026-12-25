//! Where the tests of a package write beside the folders that each test has, because the package says so once:
//!   [package.metadata.blaze]
//!   test-writes = ["target/fixtures"]
//! or in its package.bl `test_writes: ["target/fixtures"]`. Each is a file or a directory by its name in the
//! workspace's directory, and is there already.
//!
//! Its own word is enough for what lies in its workspace, as with `build_reads.zig`. What nobody can give this way: a
//! place outside the workspace, also through a link; a hidden name, such as `.git`, whose hooks others start; the whole
//! workspace; anything to a package from elsewhere; and what a later build takes for an instruction, which is a
//! manifest, a build script, a package's source or what a build made. Otherwise one run of the tests decides what the
//! next build does.
const std = @import("std");
const m = @import("model.zig");
const reads = @import("build_reads.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = m.S;
const workspace = @import("workspace.zig");
const fs = std.fs;
const mem = std.mem;

/// The packages whose tests run, with where these write, by absolute paths. `why` says what is wrong with a name.
pub fn settle(a: A, io: Io, root: S, from: enum { cargo, project }, nodes: []m.Node, why: *S) !void {
    for (nodes) |*n| {
        const names = n.pkg.wanted_test_writes;
        if (!n.root) continue;
        // Only a member of a project gets here with names. A Cargo package can claim a workspace that has no such
        // member.
        if (from == .cargo and !try workspace.isMember(a, io, root, n.pkg.dir)) continue;
        const real = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
        const found = try a.alloc(S, names.len);
        for (names, found) |name, *to| {
            to.* = try fs.path.resolve(a, &.{ real, name });
            const fault = reads.check(name) orelse
                try reads.look(a, io, real, name, to.*) orelse
                try instructs(a, io, real, to.*, nodes) orelse
                continue;
            why.* = try std.fmt.allocPrint(a, "{s}: `{s}` of the tests' writes {s}", .{ n.pkg.dir, name, fault });
            return error.InvalidTestWrites;
        }
        n.pkg.test_writes = .{ .root = real, .paths = found, .project = from == .project };
    }
}

const manifests = std.StaticStringMap(void).initComptime(.{
    .{"Cargo.toml"}, .{"Cargo.lock"}, .{"package.bl"}, .{"project.bl"}, .{"blaze.lock"}, .{"build.rs"},
});

/// Why a later build would obey what is written in `to`, a place in the workspace at `root`.
fn instructs(a: A, io: Io, root: S, to: S, nodes: []const m.Node) !?S {
    const within = workspace.within;
    const join = fs.path.join;
    if (manifests.has(fs.path.basename(to))) return "is what the next build goes by";
    const built = try join(a, &.{ root, "target" });
    if (mem.eql(u8, to, built) or within(try join(a, &.{ built, "blaze" }), to)) {
        return "holds what builds made: name a folder of your own in `target`";
    }
    for (nodes) |n| {
        for (n.pkg.targets) |t| if (within(to, try fs.path.resolve(a, &.{ n.pkg.dir, t.path }))) return source;
    }
    // Below the `src` of the package that it lies in.
    var at = to;
    while (at.len > root.len) : (at = fs.path.dirname(at).?) {
        if (!mem.eql(u8, fs.path.basename(at), "src")) continue;
        const package = fs.path.dirname(at).?;
        for ([_]S{ "Cargo.toml", "package.bl" }) |name| {
            if (try there(io, try join(a, &.{ package, name }))) return source;
        }
    }
    var dir = Io.Dir.cwd().openDir(io, to, .{ .iterate = true, .follow_symlinks = false }) catch |err|
        return if (err == error.NotDir) null else err;
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |entry| {
        if (entry.kind != .directory and manifests.has(entry.basename)) {
            const package = fs.path.dirname(try join(a, &.{ to, entry.path })).?;
            // A package that a test is about may be left out of the workspace.
            if (mem.endsWith(u8, entry.basename, ".bl") or
                workspace.isMember(a, io, root, package) catch |err|
                    if (err == error.OutOfMemory) return error.OutOfMemory else true)
            {
                return "holds a package of the workspace";
            }
        }
    }
    return null;
}

const source = "holds source of the workspace, which the next build compiles";

fn there(io: Io, file: S) !bool {
    Io.Dir.cwd().access(io, file, .{}) catch |err| return if (err == error.FileNotFound) false else err;
    return true;
}

test "rust.package only a member says where its tests write, and only by a plain name in the workspace" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const graph = @import("mod.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{
        "ws/a/src/made", "ws/a/kept",   "ws/b/src",      "ws/all/c/src", "ws/target/blaze/x",
        "ws/target/own", "ws/out/deep", "ws/.git/hooks", "ws/apart",     "away",
    }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
    }
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "ws/Cargo.toml",
        .data = "[workspace]\nmembers = ['a', 'b', 'all/c']\nexclude = ['apart']\n",
    });
    for ([_]S{ "ws/b/Cargo.toml", "ws/all/c/Cargo.toml" }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "[package]\nname = 'q'\nversion = '1.0.0'\n" });
    }
    for ([_]S{
        "ws/a/lib.rs",       "ws/apart/lib.rs",     "away/lib.rs", "ws/b/src/lib.rs",
        "ws/all/c/build.rs", "ws/all/c/src/lib.rs",
    }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "" });
    }
    try tmp.dir.symLink(t.io, "../away", "ws/link", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, "ws", a);
    const Case = struct { S, S, ?S };
    for ([_]Case{
        .{ "ws/a", "['out/deep', 'a/kept', 'target/own']", null },
        // What a later build goes by.
        .{ "ws/a", "['Cargo.toml']", "next build goes by" },
        .{ "ws/a", "['all/c/build.rs']", "next build goes by" },
        .{ "ws/a", "['a']", "holds source" },
        .{ "ws/a", "['a/lib.rs']", "holds source" },
        .{ "ws/a", "['a/src/made']", "holds source" },
        .{ "ws/a", "['b/src']", "holds source" },
        .{ "ws/a", "['b']", "holds" },
        .{ "ws/a", "['all']", "holds" },
        .{ "ws/a", "['target']", "what builds made" },
        .{ "ws/a", "['target/blaze/x']", "what builds made" },
        .{ "ws/a", "['.']", "whole workspace" },
        .{ "ws/a", "['']", "whole workspace" },
        .{ "ws/a", "['../away']", "leads upwards" },
        .{ "ws/a", "['out/../../away']", "leads upwards" },
        .{ "ws/a", "['/tmp']", "no name in the workspace" },
        .{ "ws/a", "['.git/hooks']", "hidden" },
        .{ "ws/a", "['link']", "link in it" },
        .{ "ws/a", "['link/x']", "link in it" },
        .{ "ws/a", "['missing']", "not in the workspace" },
        // Neither is of the workspace, and the second one says that it is.
        .{ "ws/apart", "['a']", "not in the workspace" },
        .{ "away", "['a']", "" },
    }) |case| {
        const dir, const names, const fault = case;
        const claim = if (mem.eql(u8, dir, "away")) "workspace = '../ws'\n" else "";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ dir, "Cargo.toml" }),
            .data = try std.fmt.allocPrint(
                a,
                "[package]\nname = 'p'\nversion = '1.0.0'\n{s}[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\ntest-writes = {s}\n",
                .{ claim, names },
            ),
        });
        var c: graph.Cache = .{ .a = a, .io = t.io, .until = null, .index_dir = "", .src_dir = "" };
        const whole = try tmp.dir.realPathFileAlloc(t.io, dir, a);
        const units = graph.plan(a, &c, whole, .{
            .host = m.machine,
            .target = m.machine,
            .testing = true,
        }) catch |err| {
            errdefer std.debug.print("{s}: {s}\n", .{ names, c.clash });
            if (fault == null or fault.?.len == 0) return err;
            try t.expectEqual(error.InvalidTestWrites, err);
            try t.expect(mem.find(u8, c.clash, fault.?) != null);
            continue;
        };
        try t.expect(fault == null or fault.?.len == 0);
        for (units) |u| {
            const given = u.package.test_writes.paths;
            try t.expectEqual(@as(usize, if (fault == null) 3 else 0), given.len);
            if (fault == null) try t.expectEqualStrings(try fs.path.join(a, &.{ root, "out/deep" }), given[0]);
        }
    }
}
