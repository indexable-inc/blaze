//! A Git repository for a test.
const std = @import("std");
const S = []const u8;
const mem = std.mem;

pub const Repo = struct {
    /// For whoever fetches from it. Nothing that the user set up for Git counts.
    env: std.process.Environ.Map,
    url: S,
    commit: S,
};

/// Makes a repository of what is in `dir`, with one commit. Skips the test on Windows, whose paths have no `file://`
/// form that `package_source.isGitUrl` takes.
pub fn commit(a: mem.Allocator, io: std.Io, dir: S) !Repo {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var env = try t.environ.createMap(a);
    for ([_][2]S{
        .{ "GIT_TERMINAL_PROMPT", "0" },                 .{ "GIT_CONFIG_NOSYSTEM", "1" },
        .{ "GIT_CONFIG_GLOBAL", "/dev/null" },           .{ "GIT_AUTHOR_NAME", "Test" },
        .{ "GIT_AUTHOR_EMAIL", "test@test.invalid" },    .{ "GIT_COMMITTER_NAME", "Test" },
        .{ "GIT_COMMITTER_EMAIL", "test@test.invalid" },
    }) |x| try env.put(x[0], x[1]);
    var said: S = "";
    for ([_][]const S{
        &.{ "init", "--quiet", "-b", "main" },
        &.{ "add", "." },
        &.{ "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "init" },
        &.{ "rev-parse", "HEAD" },
    }) |args| {
        const argv = try mem.concat(a, S, &.{ &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", dir }, args });
        const done = try std.process.run(a, io, .{ .argv = argv, .environ_map = &env });
        try t.expect(done.term == .exited and done.term.exited == 0);
        said = mem.trimEnd(u8, done.stdout, "\r\n");
    }
    return .{ .env = env, .url = try mem.concat(a, u8, &.{ "file://", dir }), .commit = said };
}
