//! Branches that pass alone still break each other: here the one that did it is named before anything lands.
const std = @import("std");
const r = @import("run.zig");
const git = @import("git.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev join BRANCH...            join branches into the current one, one at a time, with all tests after each
    \\  A branch stays only if every test that passed before still passes. Per branch: joined, or left out with its
    \\  conflicts or the tests it broke; exit 1 when any was left out. OUT=dir for the logs (default: a new one).
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len == 0) return error.Usage;
    const out = if (d.env.get("OUT")) |given| try d.makeDir(given) else try d.scratch();
    try git.enter(d);
    if ((try git.text(d, &.{ "status", "--porcelain", "--untracked-files=no" })).len != 0) {
        try d.note("join: commit or remove your changes first\n", .{});
        return .usage;
    }
    var known = try failing(d, try d.path(&.{ out, "start.log" }));
    if (known.len != 0) try d.say("already failing before any join:\n", .{});
    try indented(d, known);
    var exit: r.Exit = .ok;
    for (args) |branch| {
        const before = try git.text(d, &.{ "rev-parse", "HEAD" });
        const name = try d.a.dupe(u8, branch);
        std.mem.replaceScalar(u8, name, '/', '-');
        const merge = try d.path(&.{ out, try d.fmt("{s}.merge", .{name}) });
        if (try d.runFor(.{ .argv = &.{ "git", "merge", "-q", "--no-edit", branch }, .log = merge }, &.{ 0, 1 }) != 0) {
            const files = try git.text(d, &.{ "diff", "--name-only", "--diff-filter=U" });
            // Without a merge that it began git says why.
            const began = try d.runFor(
                .{
                    .argv = &.{ "git", "rev-parse", "-q", "--verify", "MERGE_HEAD" },
                    .log = try d.path(&.{ out, "head" }),
                },
                &.{ 0, 1 },
            ) == 0;
            // `rerere.autoupdate` stages each conflict that it knows and still fails: the tests below judge the result.
            if (began and files.len == 0) {
                try git.run(d, &.{ "commit", "-q", "--no-edit" });
                try d.say("{s}: its conflicts are resolved as they were before\n", .{branch});
            } else {
                exit = .fail;
                if (began) try git.run(d, &.{ "merge", "--abort" });
                try d.say("left out {s}: {s}\n", .{ branch, if (files.len != 0) "conflicts" else "not merged" });
                var lines = r.lines(if (files.len != 0) files else r.tail(try d.read(merge), 3));
                while (lines.next()) |line| try d.say("    {s}\n", .{line});
                continue;
            }
        }
        if (r.eql(before, try git.text(d, &.{ "rev-parse", "HEAD" }))) {
            try d.say("joined {s}: nothing new\n", .{branch});
            continue;
        }
        const log = try d.path(&.{ out, try d.fmt("{s}.log", .{name}) });
        const now = try failing(d, log);
        const broke = try r.without(d.a, now, known);
        if (broke.len != 0) {
            exit = .fail;
            // The joined commit stays reachable for the branch's worker, to fix on the joined code.
            try git.run(d, &.{ "branch", "-f", try d.fmt("join/{s}", .{name}), "HEAD" });
            try git.run(d, &.{ "reset", "-q", "--hard", before });
            try d.say("left out {s}: broke tests; merge join/{s} and fix there; log {s}\n", .{ branch, name, log });
            try indented(d, broke);
            continue;
        }
        known = now;
        try d.say("joined {s}: {s}\n", .{ branch, try r.testSummary(try d.read(log)) });
    }
    return exit;
}

fn indented(d: *Dev, lines: []const S) !void {
    for (lines) |line| try d.say("    {s}\n", .{line});
}

/// The names of failing tests, sorted. A build that stops before the tests gives its first error.
fn failing(d: *Dev, log: S) ![]S {
    d.run(.{
        .argv = try d.self(&.{ "zig", "build", "test" }),
        .cwd = d.compiler,
        .log = log,
        .quiet = true,
    }) catch |err| {
        if (err != error.StepFailed) return err;
        return failed(d, try d.read(log), d.code);
    };
    return &.{};
}

fn failed(d: *Dev, text: S, code: u8) ![]S {
    var names: std.ArrayList(S) = .empty;
    var ran = false;
    var why: ?S = null;
    var lines = r.lines(text);
    while (lines.next()) |line| {
        if (r.has(line, " passed, ")) ran = true;
        if (why == null and r.has(line, "error:")) why = line;
        const name = std.mem.cutPrefix(u8, line, "FAIL ") orelse continue;
        try names.append(d.a, name[0 .. std.mem.findScalar(u8, name, ':') orelse name.len]);
    }
    if (ran and names.items.len > 0) return r.sorted(names.items);
    const told = try d.a.alloc(S, 1);
    told[0] = try d.fmt("{s} (exit {d}): {s}", .{
        if (ran) "fails without a failed test" else "does not build",
        code,
        why orelse r.tail(text, 1),
    });
    return told;
}
