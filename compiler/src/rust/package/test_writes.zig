//! Where the tests of a package write beside the folders that each test has, because the package says so once:
//!   [package.metadata.blaze]
//!   test-writes = ["target/fixtures"]
//! or in its package.bl `test_writes: ["target/fixtures"]`. Each is a file or a directory by its name in the workspace's
//! directory, and is there already.
//!
//! Its own word is enough for what lies in its workspace, as with `build_reads.zig`. A test with such a right can change
//! the source and the built programs there, so the names say how much. What nobody can give this way: a place outside
//! the workspace, also through a link; a hidden name, such as `.git`, whose hooks others start; the whole workspace; and
//! anything to a package from elsewhere.
const std = @import("std");
const m = @import("model.zig");
const reads = @import("build_reads.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = m.S;

/// The packages whose tests run, with where these write, by absolute paths. `why` says what is wrong with a name.
pub fn settle(a: A, io: Io, root: S, from: enum { cargo, project }, nodes: []m.Node, why: *S) !void {
    for (nodes) |*n| {
        const names = n.pkg.wanted_test_writes;
        if (!n.root) continue;
        // Only a member of a project gets here with names. A Cargo package can claim a workspace that has no such member.
        if (from == .cargo and !try @import("workspace.zig").isMember(a, io, root, n.pkg.dir)) continue;
        const real = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
        const found = try a.alloc(S, names.len);
        for (names, found) |name, *to| {
            to.* = try std.fs.path.resolve(a, &.{ real, name });
            const fault = reads.check(name) orelse try reads.look(a, io, real, name, to.*) orelse continue;
            why.* = try std.fmt.allocPrint(a, "{s}: `{s}` of the tests' writes {s}", .{ n.pkg.dir, name, fault });
            return error.InvalidTestWrites;
        }
        n.pkg.test_writes = .{ .root = real, .paths = found, .project = from == .project };
    }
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
    for ([_]S{ "ws/a", "ws/out/deep", "ws/.git/hooks", "ws/apart", "away" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/Cargo.toml", .data = "[workspace]\nmembers = ['a']\nexclude = ['apart']\n" });
    for ([_]S{ "ws/a/lib.rs", "ws/apart/lib.rs", "away/lib.rs" }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "" });
    try tmp.dir.symLink(t.io, "../away", "ws/link", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, "ws", a);
    const Case = struct { S, S, ?S };
    for ([_]Case{
        .{ "ws/a", "['out/deep', 'a']", null },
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
        const claim = if (std.mem.eql(u8, dir, "away")) "workspace = '../ws'\n" else "";
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ dir, "Cargo.toml" }), .data = try std.fmt.allocPrint(a, "[package]\nname = 'p'\nversion = '1.0.0'\n{s}[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\ntest-writes = {s}\n", .{ claim, names }) });
        var c: graph.Cache = .{ .a = a, .io = t.io, .until = null, .index_dir = "", .src_dir = "" };
        const whole = try tmp.dir.realPathFileAlloc(t.io, dir, a);
        const units = graph.plan(a, &c, whole, .{ .host = m.machine, .target = m.machine, .testing = true }) catch |err| {
            errdefer std.debug.print("{s}: {s}\n", .{ names, c.clash });
            if (fault == null or fault.?.len == 0) return err;
            try t.expectEqual(error.InvalidTestWrites, err);
            try t.expect(std.mem.find(u8, c.clash, fault.?) != null);
            continue;
        };
        try t.expect(fault == null or fault.?.len == 0);
        for (units) |u| {
            const given = u.package.test_writes.paths;
            if (fault != null) for (given) |path| {
                // A package apart is its own workspace, and so may name what is in its own folder.
                try t.expect(@import("workspace.zig").within(whole, path));
            } else {
                try t.expectEqual(2, given.len);
                try t.expectEqualStrings(try std.fs.path.join(a, &.{ root, "out/deep" }), given[0]);
            };
        }
    }
}
