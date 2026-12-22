//! From a branch to main.
const std = @import("std");
const r = @import("run.zig");
const git = @import("git.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev land TITLE BODY.md        land the branch on main: merge main in, `dev gate`, push, pull request, squash merge
    \\  From a clean checkout. It stops at the first failure and leaves the branch with main merged in.
    \\  LAND=merge keeps the commits, for a branch whose author goes on working on it.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 2) return error.Usage;
    const title = args[0];
    const body = d.read(args[1]) catch |err| {
        try d.note("land: {s}: {t}\n", .{ args[1], err });
        return .usage;
    };
    if (title.len == 0 or std.mem.trim(u8, body, " \r\n").len == 0) return error.Usage;
    const how = std.meta.stringToEnum(enum { squash, merge }, d.env.get("LAND") orelse "squash") orelse return error.Usage;
    try git.enter(d);
    const branch = try git.text(d, &.{ "branch", "--show-current" });
    if (branch.len == 0 or r.eql(branch, "main")) {
        try d.note("land: check out a branch first\n", .{});
        return .usage;
    }
    const changed = try git.text(d, &.{ "status", "--short" });
    if (changed.len != 0) {
        try d.note("land: commit or remove these first:\n{s}\n", .{changed});
        return .usage;
    }
    // A stalled transfer fails in 15 s instead of hanging.
    for ([_][2]S{ .{ "GIT_TERMINAL_PROMPT", "0" }, .{ "GIT_HTTP_LOW_SPEED_LIMIT", "1000" }, .{ "GIT_HTTP_LOW_SPEED_TIME", "15" } }) |pair| try d.env.put(pair[0], pair[1]);

    try twice(d, &.{ "git", "fetch", "-q", "origin", "main" });
    // Squashed at the end, so a merge gives the same result and keeps resolved conflicts resolved.
    try git.run(d, &.{ "merge", "-q", "--no-edit", "origin/main" });
    if (!try git.is(d, &.{ "diff", "--quiet", "origin/main", "HEAD", "--", "compiler", "tools" })) {
        // Merged branches are often unformatted. That is not a reason to run the gate twice.
        d.run(.{ .argv = try d.self(&.{ "zig", "fmt", "compiler", "tools/dev" }), .log = if (@import("builtin").os.tag == .windows) "NUL" else "/dev/null" }) catch |err| if (err != error.StepFailed) return err else {
            try d.note("land: a file does not parse\n", .{});
            return .fail;
        };
        if (!try git.is(d, &.{ "diff", "--quiet" })) try git.run(d, &.{ "commit", "-qam", "Format" });
        // What main brought may have changed these tools.
        try d.run(.{ .argv = try d.self(&.{ "zig", "build", "dev" }), .cwd = d.compiler });
        try d.run(.{ .argv = try d.self(&.{"gate"}) });
    }
    try twice(d, &.{ "git", "push", "-q", "-u", "origin", branch });
    // Exit 1: the branch has no pull request yet.
    const open = try d.textFor(.{ .argv = &.{ "gh", "pr", "view", branch, "--json", "url", "--jq", ".url" } }, &.{ 0, 1 });
    if (open[0] == 0) {
        try d.say("{s}\n", .{open[1]});
        // Prints the address again.
        _ = try d.text(.{ .argv = &.{ "gh", "pr", "edit", branch, "--title", title, "--body", body } });
    } else try d.run(.{ .argv = &.{ "gh", "pr", "create", "--head", branch, "--base", "main", "--title", title, "--body", body } });
    try d.run(.{ .argv = &.{ "gh", "pr", "merge", branch, try d.fmt("--{t}", .{how}), "--admin", "--subject", title } });
    const state = try d.text(.{ .argv = &.{ "gh", "pr", "view", branch, "--json", "state", "--jq", ".state" } });
    if (!r.eql(state, "MERGED")) {
        try d.note("land: the pull request is {s}, not merged\n", .{state});
        return .fail;
    }
    try d.say("land: merged\n", .{});
    return .ok;
}

/// For what fails when the network does.
fn twice(d: *Dev, argv: []const S) !void {
    d.run(.{ .argv = argv }) catch |err| {
        if (err != error.StepFailed) return err;
        try d.note("land: again\n", .{});
        try d.run(.{ .argv = argv });
    };
}
