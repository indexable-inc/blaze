//! From a branch to main.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const git = @import("git.zig");
const Dev = r.Dev;
const S = []const u8;

const main_branch = "main";
const head_ref = "HEAD";

pub const usage =
    \\dev land TITLE BODY.md        land the branch on main: merge main in, `zig build quick`, push, pull request, squash merge
    \\  From a clean checkout. It runs no compiler test: CI runs them all on main afterwards, on every system. It stops
    \\  at the first failure and leaves the branch with main merged in. Landings on one machine take turns, so that what was
    \\  checked is what main becomes. When main moves from elsewhere it starts over, 3 times at most. It says when main
    \\  fails its tests, since the next change may be the one that fixes them.
    \\  manual-review on a PR or any issue it closes stops the merge. Only a human clears it.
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
    const how = std.meta.stringToEnum(enum { squash, merge }, d.env.get("LAND") orelse "squash") orelse
        return error.Usage;
    try git.enter(d);
    const branch = try git.text(d, &.{ "branch", "--show-current" });
    if (branch.len == 0 or r.eql(branch, main_branch)) {
        try d.note("land: check out a branch first\n", .{});
        return .usage;
    }
    const changed = try git.text(d, &.{ "status", "--short" });
    if (changed.len != 0) {
        try d.note("land: commit or remove these first:\n{s}\n", .{changed});
        return .usage;
    }
    // A stalled transfer fails in 15 s instead of hanging.
    for ([_][2]S{
        .{ "GIT_TERMINAL_PROMPT", "0" },      .{ "GIT_HTTP_LOW_SPEED_LIMIT", "1000" },
        .{ "GIT_HTTP_LOW_SPEED_TIME", "15" },
    }) |pair| {
        try d.env.put(pair[0], pair[1]);
    }

    try mainState(d);
    // Git shell-quotes %P. The other three paths are Git's temporary files.
    var merged = false;
    var url: S = "";
    var checked: S = "";
    var turn: ?std.Io.File = null;
    defer if (turn) |file| file.close(d.io);
    // The first round has no turn yet: a cold check would keep everyone waiting. The rounds that merge have it.
    for (0..4) |_| {
        try twice(d, &.{ "git", "fetch", "-q", "origin", main_branch });
        // Squashed at the end, so a merge gives the same result and keeps resolved conflicts resolved.
        try git.run(d, &.{ "merge", "-q", "--no-edit", "origin/main" });
        if (!r.eql(checked, try git.text(d, &.{ "rev-parse", head_ref }))) {
            try quick(d);
            checked = try git.text(d, &.{ "rev-parse", head_ref });
            try twice(d, &.{ "git", "push", "-q", "-u", "origin", branch });
            url = try request(d, branch, title, body);
        }
        if (turn == null) {
            turn = try takeTurn(d);
            continue;
        }
        if (!try canLand(d, url)) return .fail;
        const step: r.Step = .{ .argv = &.{
            "gh",                  "pr",                       "merge",
            url,                   try d.fmt("--{t}", .{how}), "--admin",
            "--match-head-commit", checked,                    "--subject",
            title,
        } };
        merged = try d.runFor(step, &.{ 0, 1 }) == 0;
        if (merged) break;
        try twice(d, &.{ "git", "fetch", "-q", "origin", main_branch });
        // GitHub refused it for another reason than a newer main.
        if (try git.is(d, &.{ "merge-base", "--is-ancestor", "origin/main", head_ref })) break;
        try d.note("land: main moved, again\n", .{});
    }
    if (!merged) {
        try d.note("land: GitHub did not merge it\n", .{});
        return .fail;
    }
    const state = try d.text(.{ .argv = &.{ "gh", "pr", "view", url, "--json", "state", "--jq", ".state" } });
    if (!r.eql(state, "MERGED")) {
        try d.note("land: the pull request is {s}, not merged\n", .{state});
        return .fail;
    }
    try d.say("land: merged\n", .{});
    return .ok;
}

/// GitHub merges onto whatever main is by then. Two branches that each compile can break each other, so no other
/// landing may come between the last check and the merge. Held until this process ends, however it ends.
fn takeTurn(d: *Dev) !std.Io.File {
    const name = if (builtin.os.tag == .windows)
        try d.path(&.{ d.home, ".blaze-land.lock" })
    else
        "/tmp/blaze-land.lock";
    const cwd = std.Io.Dir.cwd();
    return cwd.createFile(d.io, name, .{
        .truncate = false,
        .lock = .exclusive,
        .lock_nonblocking = true,
    }) catch |err| {
        if (err != error.WouldBlock) return err;
        try d.note("land: waiting for another landing\n", .{});
        // The system keeps the queue. Whoever asks again and again instead can lose to every newcomer.
        return cwd.createFile(d.io, name, .{ .truncate = false, .lock = .exclusive });
    };
}

/// What a change must pass before it is on main.
fn quick(d: *Dev) !void {
    // The rules also cover the packages and every page.
    if (try git.is(d, &.{ "diff", "--quiet", "origin/main", head_ref, "--", "compiler" })) {
        return d.run(.{ .argv = try d.self(&.{"rules"}) });
    }
    // Merged branches are often unformatted. That is not a reason to run the checks twice.
    d.run(.{
        .argv = try d.self(&.{ "zig", "fmt", "compiler" }),
        .log = if (builtin.os.tag == .windows) "NUL" else "/dev/null",
    }) catch |err| {
        if (err == error.StepFailed) try d.note("land: a file does not parse\n", .{});
        return err;
    };
    if (!try git.is(d, &.{ "diff", "--quiet" })) try git.run(d, &.{ "commit", "-qam", "Format" });
    // What main brought may have changed these tools.
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "dev" }), .cwd = d.compiler });
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "quick" }), .cwd = d.compiler });
}

/// The address of the branch's pull request. `gh pr view BRANCH` also finds one that is merged, and then what was
/// pushed since would count as landed.
fn request(d: *Dev, branch: S, title: S, body: S) !S {
    const open = try d.text(.{ .argv = &.{
        "gh",  "pr",   "list",    "--head", branch, "--base", main_branch, "--state", "open", "--json",
        "url", "--jq", ".[].url",
    } });
    if (open.len == 0) {
        const made = try d.text(.{ .argv = &.{
            "gh",     "pr", "create", "--head", branch, "--base", main_branch, "--title", title,
            "--body", body,
        } });
        try d.say("{s}\n", .{made});
        return made;
    }
    try d.say("{s}\n", .{open});
    // Editing the body could remove a closing reference to a held issue.
    if (!try canLand(d, open)) return error.StepFailed;
    // Prints the address again.
    _ = try d.text(.{ .argv = &.{ "gh", "pr", "edit", open, "--title", title, "--body", body } });
    return open;
}

const Page = struct { hasNextPage: bool };
const Labels = struct {
    nodes: []const struct { name: S },
    pageInfo: Page,

    fn held(labels: Labels) bool {
        for (labels.nodes) |label| if (std.ascii.eqlIgnoreCase(label.name, "manual-review")) return true;
        return labels.pageInfo.hasNextPage;
    }
};
const Review = struct {
    labels: Labels,
    closingIssuesReferences: struct {
        pageInfo: Page,
        nodes: []const struct { url: S, labels: Labels },
    },
};

fn hold(a: std.mem.Allocator, url: S, json: S) !?S {
    const Result = struct { data: struct { resource: Review } };
    const result = try std.json.parseFromSliceLeaky(Result, a, json, .{});
    const pr = result.data.resource;
    if (pr.labels.held() or pr.closingIssuesReferences.pageInfo.hasNextPage) return url;
    for (pr.closingIssuesReferences.nodes) |issue| if (issue.labels.held()) return issue.url;
    return null;
}

fn canLand(d: *Dev, url: S) !bool {
    const query = "query($url:URI!){resource(url:$url){... on PullRequest{" ++
        "labels(first:100){nodes{name} pageInfo{hasNextPage}} " ++
        "closingIssuesReferences(first:50){pageInfo{hasNextPage} nodes{url labels(first:100){nodes{name} pageInfo{hasNextPage}}}}}}}";
    const json = try d.text(.{ .argv = &.{
        "gh",                         "api",             "graphql",
        "-f",                         "query=" ++ query, "-f",
        try d.fmt("url={s}", .{url}),
    } });
    if (try hold(d.a, url, json)) |link| {
        try d.note("land: manual-review or incomplete label data on {s}. Leave it for a human maintainer.\n", .{link});
        return false;
    }
    return true;
}

test "land stops for manual review on the PR, a closing issue or an incomplete answer" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const before = "{\"data\":{\"resource\":{\"labels\":";
    const between =
        ",\"closingIssuesReferences\":{\"pageInfo\":{\"hasNextPage\":false},\"nodes\":[{\"url\":\"issue\",\"labels\":";
    const after = "}]}}}}";
    const clear = "{\"nodes\":[],\"pageInfo\":{\"hasNextPage\":false}}";
    const held = "{\"nodes\":[{\"name\":\"Manual-Review\"}],\"pageInfo\":{\"hasNextPage\":false}}";
    const partial = "{\"nodes\":[],\"pageInfo\":{\"hasNextPage\":true}}";
    try t.expect(try hold(a, "pr", before ++ clear ++ between ++ clear ++ after) == null);
    try t.expectEqualStrings("pr", (try hold(a, "pr", before ++ held ++ between ++ clear ++ after)).?);
    try t.expectEqualStrings("issue", (try hold(a, "pr", before ++ clear ++ between ++ held ++ after)).?);
    try t.expectEqualStrings("issue", (try hold(a, "pr", before ++ clear ++ between ++ partial ++ after)).?);
    try t.expectError(error.MissingField, hold(a, "pr", "{}"));
}

/// Nobody waits for the tests on main, so each landing says when they fail. A run that a newer commit overtook in the
/// queue counts as cancelled and says nothing.
fn mainState(d: *Dev) !void {
    const newest =
        "[.[] | select(.conclusion == \"success\" or .conclusion == \"failure\")][0] | select(.conclusion == \"failure\") | \"\\(.databaseId) at \\(.headSha[0:10])\"";
    const red = try d.textFor(
        .{ .argv = &.{
            "gh",         "run",       "list",
            "--workflow", "ci.yml",    "--branch",
            main_branch,  "--event",   "push",
            "--status",   "completed", "--limit",
            "20",         "--json",    "conclusion,databaseId,headSha",
            "--jq",       newest,
        } },
        &.{ 0, 1 },
    );
    if (red[0] != 0 or red[1].len == 0) return;
    try d.note("land: main fails its tests in run {s}; `dev ci {s}` says which\n", .{
        red[1],
        red[1][0 .. std.mem.findScalar(u8, red[1], ' ') orelse red[1].len],
    });
}

/// For what fails when the network does.
fn twice(d: *Dev, argv: []const S) !void {
    d.run(.{ .argv = argv }) catch |err| {
        if (err != error.StepFailed) return err;
        try d.note("land: again\n", .{});
        try d.run(.{ .argv = argv });
    };
}
