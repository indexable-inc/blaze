//! Checkouts of git dependencies, in Cargo's `git/checkouts`. A checkout is
//! used only when its own HEAD is the whole locked commit, so one made by
//! Cargo or by us is equally good and a directory name is never trusted.
const std = @import("std");
const os_fast = @import("os_fast.zig");
const gh_fetch = @import("gh_fetch.zig");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const S = []const u8;

/// Written last by Cargo and by `fetch`: without it a checkout is partial.
const marker = ".cargo-ok";

/// The checkout of `commit`, or null when there is none.
pub fn find(a: A, io: Io, cargo: S, commit: S) !?S {
    const base = try std.fs.path.join(a, &.{ cargo, "git", "checkouts" });
    var repos = cwd().openDir(io, base, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    defer repos.close(io);
    var it = repos.iterate();
    while (try it.next(io)) |repo| {
        if (repo.kind != .directory) continue;
        var revs = try repos.openDir(io, repo.name, .{ .iterate = true });
        defer revs.close(io);
        var names = revs.iterate();
        while (try names.next(io)) |rev| {
            // Cargo names a checkout by a short form of its commit.
            if (rev.kind != .directory or rev.name.len < 4 or !std.mem.startsWith(u8, commit, rev.name)) continue;
            var dir = try revs.openDir(io, rev.name, .{});
            defer dir.close(io);
            if (try isAt(io, dir, commit)) return try std.fs.path.join(a, &.{ base, repo.name, rev.name });
        }
    }
    return null;
}

fn isAt(io: Io, dir: Io.Dir, commit: S) !bool {
    var buffer: [80]u8 = undefined;
    const head = dir.readFile(io, ".git/HEAD", &buffer) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    if (!std.mem.eql(u8, std.mem.trimEnd(u8, head, "\r\n"), commit)) return false;
    dir.access(io, marker, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

/// Git checks every object against its name, so a fetched commit is verified.
pub fn fetch(a: A, io: Io, cargo: S, url: S, commit: S) !void {
    const dest = try std.fs.path.join(a, &.{ cargo, "git", "checkouts", "blaze", commit });
    const tmp = try gh_fetch.stage(a, io, dest);
    errdefer cwd().deleteTree(io, tmp) catch {};
    var env = try environment(a);
    const git = Git{ .a = a, .io = io, .dir = tmp, .env = &env };
    try git.run(&.{ "init", "--quiet" });
    try git.run(&.{ "remote", "add", "origin", url });
    // Some servers refuse to send a commit by its name. Then take all of it.
    git.run(&.{ "fetch", "--quiet", "--depth", "1", "origin", commit }) catch |err| switch (err) {
        error.FetchCommandFailed => try git.run(&.{ "fetch", "--quiet", "--tags", "origin" }),
        else => return err,
    };
    try git.run(&.{ "checkout", "--quiet", "--detach", commit });
    try git.run(&.{ "submodule", "--quiet", "update", "--init", "--recursive" });
    try cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(a, &.{ tmp, marker }), .data = "" });
    try gh_fetch.publish(io, tmp, dest, try std.fs.path.join(a, &.{ dest, marker }));
}

const Git = struct {
    a: A,
    io: Io,
    dir: S,
    env: *const std.process.Environ.Map,

    fn run(g: Git, args: []const S) !void {
        const argv = try std.mem.concat(g.a, S, &.{ &.{"git"}, args });
        const res = try std.process.run(g.a, g.io, .{ .argv = argv, .cwd = .{ .path = g.dir }, .environ_map = g.env });
        if (res.term != .exited or res.term.exited != 0) return error.FetchCommandFailed;
    }
};

/// Only what git needs to reach a server. A `GIT_DIR` or `GIT_INDEX_FILE`
/// from a hook would turn these commands on the user's own repository.
fn environment(a: A) !std.process.Environ.Map {
    var env = std.process.Environ.Map.init(a);
    inline for (.{
        "PATH",          "HOME",         "USERPROFILE",       "SystemRoot",     "TEMP",       "TMP",         "TMPDIR",
        "APPDATA",       "LOCALAPPDATA", "XDG_CONFIG_HOME",   "SSH_AUTH_SOCK",  "http_proxy", "https_proxy", "all_proxy",
        "no_proxy",      "HTTP_PROXY",   "HTTPS_PROXY",       "ALL_PROXY",      "NO_PROXY",   "PROGRAMDATA", "PATHEXT",
        "SSL_CERT_FILE", "SSL_CERT_DIR", "NIX_SSL_CERT_FILE", "GIT_SSL_CAINFO",
    }) |name| if (os_fast.getenv(name)) |value| try env.put(name, std.mem.span(value));
    try env.put("GIT_TERMINAL_PROMPT", "0"); // Fail, never wait for a password.
    return env;
}

test "store git checkout is fetched once and only trusted at its commit" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.createDirPath(io, "repo");
    try tmp.dir.writeFile(io, .{ .sub_path = "repo/file", .data = "one" });
    var env = try environment(a);
    const git = Git{ .a = a, .io = io, .dir = try std.fs.path.join(a, &.{ root, "repo" }), .env = &env };
    git.run(&.{ "init", "--quiet" }) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest, // No git on this host.
        else => return err,
    };
    try git.run(&.{ "add", "file" });
    try git.run(&.{ "-c", "user.name=t", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "one" });
    try git.run(&.{ "checkout", "--quiet", "--detach" });
    var buffer: [80]u8 = undefined;
    const commit = std.mem.trimEnd(u8, try tmp.dir.readFile(io, "repo/.git/HEAD", &buffer), "\n");
    const cargo = try std.fs.path.join(a, &.{ root, "cargo" });
    try t.expect(try find(a, io, cargo, commit) == null);
    const slash = if (@import("builtin").os.tag == .windows) "/" else "";
    const url = try std.fmt.allocPrint(a, "file://{s}{s}/repo", .{ slash, root });
    try fetch(a, io, cargo, url, commit);
    const dir = (try find(a, io, cargo, commit)).?;
    const file = try std.fs.path.join(a, &.{ dir, "file" });
    try t.expectEqualStrings("one", try cwd().readFileAlloc(io, file, a, .limited(16)));
    // A second fetch keeps the first checkout.
    try fetch(a, io, cargo, url, commit);
    // The right name on the wrong commit, or an unfinished one, is not it.
    const head = try std.fs.path.join(a, &.{ dir, ".git", "HEAD" });
    try cwd().writeFile(io, .{ .sub_path = head, .data = "0000000000000000000000000000000000000000" });
    try t.expect(try find(a, io, cargo, commit) == null);
    try cwd().writeFile(io, .{ .sub_path = head, .data = commit });
    try cwd().deleteFile(io, try std.fs.path.join(a, &.{ dir, marker }));
    try t.expect(try find(a, io, cargo, commit) == null);
}
