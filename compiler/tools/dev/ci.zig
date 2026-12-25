//! What GitHub's machines said, without the steps' noise.
const std = @import("std");
const r = @import("run.zig");
const git = @import("git.zig");
const Dev = r.Dev;
const S = []const u8;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const testing = std.testing;

pub const usage =
    \\dev ci [--wait] [BRANCH | RUN | JOB] [REGEX]    CI state, and what each failed test printed
    \\  Every job's state, each failed test once with the jobs it failed in, then what each printed before its error. A
    \\  failed job without failed tests: its build errors, or its last 25 lines. BRANCH (default: the current one) means
    \\  the newest run of each workflow at its newest commit. REGEX: the matching log lines of every finished job;
    \\  '^SKIP' lists the tests that each job skipped.
    \\  --wait first waits until every job has ended, 50 minutes at most.
    \\  Exit: 0 passed, 1 failed or cancelled, 2 no run, 3 still running or no jobs yet, whatever has failed so far.
    \\
;

const Job = struct {
    id: u64,
    status: S,
    conclusion: ?S,
    name: S,

    /// Its log says why it failed.
    fn failed(job: Job) bool {
        const end = job.conclusion orelse return false;
        return r.eql(end, "failure") or r.eql(end, "timed_out");
    }

    /// A cancelled one, and any that GitHub adds, is no pass.
    fn passed(job: Job) bool {
        const end = job.conclusion orelse return false;
        for ([_]S{ "success", "skipped", "neutral" }) |good| if (r.eql(end, good)) return true;
        return false;
    }
};

pub fn run(d: *Dev, given: []const S) !r.Exit {
    const wait = given.len > 0 and r.eql(given[0], "--wait");
    const args = if (wait) given[1..] else given;
    if (args.len > 2) return error.Usage;
    const what = if (args.len > 0) args[0] else try git.text(d, &.{ "branch", "--show-current" });
    if (what.len == 0) {
        try d.note("ci: this checkout is on no branch: name one\n", .{});
        return .usage;
    }
    const repo = try d.text(.{ .argv = &.{
        "gh",             "repo", "view", "--json", "nameWithOwner", "--jq",
        ".nameWithOwner",
    } });
    var found = try jobsOf(d, repo, what);
    if (wait) {
        for (0..100) |_| {
            if (found) |jobs| if (state(jobs) != .running) break;
            try d.sleep(30);
            found = try jobsOf(d, repo, what);
        }
    }
    const jobs = found orelse {
        try d.note("ci: no runs for {s} (GitHub lists a new push after a few seconds)\n", .{what});
        return .usage;
    };
    if (jobs.len == 0) try d.note("ci: the run of {s} has no jobs yet\n", .{what});
    const regex: ?S = if (args.len == 2 and args[1].len > 0) args[1] else null;
    var wanted: ArrayList(Job) = .empty;
    for (jobs) |job| {
        if (if (regex == null) job.failed() else r.eql(job.status, "completed")) try wanted.append(d.a, job);
    }
    const dir = try d.scratch();
    defer d.discard(dir);
    const read = try logs(d, repo, dir, wanted.items);
    if (regex) |pattern| {
        for (read) |log| {
            if (log.text.len == 0) continue;
            const file = try d.path(&.{ dir, try d.fmt("{d}.text", .{log.job.id}) });
            try d.write(file, log.text);
            var lines = r.lines((try d.textFor(
                .{ .argv = &.{ "rg", "--no-config", "--color=never", "--", pattern, file } },
                &.{ 0, 1 },
            ))[1]);
            while (lines.next()) |line| {
                if (line.len > 0) try d.say("{s}: {s}\n", .{ log.job.name, line[0..@min(line.len, 400)] });
            }
        }
    } else {
        for (jobs) |job| {
            try d.say("{d}\t{s}\t{s}\t{s}\n", .{ job.id, job.status, job.conclusion orelse "-", job.name });
        }
        try d.say("{s}", .{try report(d.a, read)});
    }
    // A log that is not there answers nothing, and that is no pass.
    if (read.len != wanted.items.len and state(jobs) == .ok) return .fail;
    return state(jobs);
}

fn state(jobs: []const Job) r.Exit {
    // A run that has just begun lists none, which once read as passed.
    if (jobs.len == 0) return .running;
    for (jobs) |job| if (!r.eql(job.status, "completed")) return .running;
    for (jobs) |job| if (!job.passed()) return .fail;
    return .ok;
}

fn get(d: *Dev, comptime T: type, repo: S, path: S, comptime codes: []const u8) !?T {
    const got = try d.textFor(.{ .argv = &.{ "gh", "api", try d.fmt("repos/{s}/{s}", .{ repo, path }) } }, codes);
    if (got[0] != 0) return null;
    return try std.json.parseFromSliceLeaky(T, d.a, got[1], .{ .ignore_unknown_fields = true });
}

const Page = struct { total_count: usize, jobs: []const Job };

/// Null when there is no such run.
fn ofRun(d: *Dev, repo: S, id: u64, comptime codes: []const u8) !?[]const Job {
    var all: ArrayList(Job) = .empty;
    var page: usize = 1;
    while (true) : (page += 1) {
        const got = try get(
            d,
            Page,
            repo,
            try d.fmt("actions/runs/{d}/jobs?per_page=100&page={d}", .{ id, page }),
            codes,
        ) orelse return null;
        try all.appendSlice(d.a, got.jobs);
        if (got.jobs.len == 0 or all.items.len >= got.total_count) break;
    }
    if (all.items.len != 0) return all.items;
    // One that has just begun lists none, which once read as passed. It counts as one job with the state of the run.
    const Run = struct { status: S, conclusion: ?S };
    const of = (try get(d, Run, repo, try d.fmt("actions/runs/{d}", .{id}), &.{0})).?;
    try all.append(d.a, .{
        .id = id,
        .status = of.status,
        .conclusion = of.conclusion,
        .name = "the run, without jobs",
    });
    return all.items;
}

/// Null when there is no run.
fn jobsOf(d: *Dev, repo: S, what: S) !?[]const Job {
    if (std.fmt.parseInt(u64, what, 10)) |id| {
        if (try ofRun(d, repo, id, &.{ 0, 1 })) |jobs| return jobs;
        const job = try d.a.alloc(Job, 1);
        job[0] = (try get(d, Job, repo, try d.fmt("actions/jobs/{d}", .{id}), &.{0})).?;
        return job;
    } else |_| {}
    const Run = struct { id: u64, head_sha: S, workflow_id: u64 };
    const branch = try d.fmt("{f}", .{std.fmt.alt(std.Uri.Component{ .raw = what }, .formatQuery)});
    const got = (try get(
        d,
        struct { workflow_runs: []const Run },
        repo,
        try d.fmt("actions/runs?branch={s}&per_page=30", .{branch}),
        &.{0},
    )).?;
    if (got.workflow_runs.len == 0) return null;
    var jobs: ArrayList(Job) = .empty;
    for (got.workflow_runs, 0..) |one, i| {
        // Newest first.
        if (!r.eql(one.head_sha, got.workflow_runs[0].head_sha)) continue;
        for (got.workflow_runs[0..i]) |newer| {
            if (newer.workflow_id == one.workflow_id and r.eql(newer.head_sha, one.head_sha)) break;
        } else try jobs.appendSlice(d.a, (try ofRun(d, repo, one.id, &.{0})).?);
    }
    return jobs.items;
}

const Log = struct { job: Job, text: S };

/// Of the jobs whose log could be read; the others are named.
fn logs(d: *Dev, repo: S, dir: S, jobs: []const Job) ![]const Log {
    var all: ArrayList(Log) = .empty;
    var at: usize = 0;
    while (at < jobs.len) {
        const some = jobs[at..@min(at + 12, jobs.len)];
        at += some.len;
        var running: [12]r.Running = undefined;
        for (some, running[0..some.len]) |job, *one| one.* = try d.start(.{
            .argv = &.{
                "gh",
                "api",
                "--allow-escape-sequences",
                try d.fmt("repos/{s}/actions/jobs/{d}/logs", .{ repo, job.id }),
            },
            .log = try d.path(&.{ dir, try d.fmt("{d}", .{job.id}) }),
            .quiet = true,
        });
        for (some, running[0..some.len]) |job, *one| {
            const file = one.step.log.?;
            d.finish(one) catch |err| {
                if (err != error.StepFailed) return err;
                try d.note("ci: no log of {s}: {s}\n", .{ job.name, r.tail(try d.read(file), 1) });
                continue;
            };
            try all.append(d.a, .{ .job = job, .text = try clean(d.a, try d.read(file)) });
        }
    }
    return all.items;
}

/// Without time stamps, colour, each step's echoed script and everything after the first error.
fn clean(a: Allocator, raw: S) !S {
    var out: ArrayList(u8) = .empty;
    var lines = r.lines(raw);
    var group = false;
    while (lines.next()) |stamped| {
        const start = out.items.len;
        // The first begins with a byte order mark.
        const whole = mem.cutPrefix(u8, stamped, "\xef\xbb\xbf") orelse stamped;
        const line = whole[@min(whole.len, 29)..];
        var i: usize = 0;
        while (i < line.len) : (i += 1) {
            if (line[i] == '\r') continue;
            if (line[i] == 0x1b and i + 1 < line.len and line[i + 1] == '[') {
                var end = i + 2;
                while (end < line.len and (ascii.isDigit(line[end]) or line[end] == ';' or line[end] == '?')) end += 1;
                if (end < line.len and ascii.isAlphabetic(line[end])) {
                    i = end;
                    continue;
                }
            }
            try out.append(a, line[i]);
        }
        const text = out.items[start..];
        if (r.starts(text, "##[group]")) group = true;
        const ends = r.starts(text, "##[endgroup]");
        if (ends or group or mem.trim(u8, text, " \t").len == 0 or r.starts(text, "##[debug")) {
            if (ends) group = false;
            out.shrinkRetainingCapacity(start);
            continue;
        }
        const last = r.starts(text, "##[error]");
        try out.append(a, '\n');
        if (last) break;
    }
    return out.items;
}

const Failure = struct { what: S, jobs: ArrayList(S) = .empty, said: ?S = null };

fn add(a: Allocator, list: *ArrayList(Failure), what: S, job: S) !*Failure {
    const one = for (list.items) |*one| {
        if (r.eql(one.what, what)) break one;
    } else one: {
        try list.append(a, .{ .what = what });
        break :one &list.items[list.items.len - 1];
    };
    try one.jobs.append(a, job);
    return one;
}

fn report(a: Allocator, read: []const Log) !S {
    var tests: ArrayList(Failure) = .empty;
    var others: ArrayList(Failure) = .empty;
    for (read) |log| {
        var lines: ArrayList(S) = .empty;
        var it = r.lines(log.text);
        while (it.next()) |line| try lines.append(a, line);
        // The line `NAME: Error` closes what that test printed.
        var said: std.StringHashMapUnmanaged(S) = .empty;
        var held: ArrayList(S) = .empty;
        var names: ArrayList(S) = .empty;
        for (lines.items) |line| {
            if (mem.cutPrefix(u8, line, "FAIL ")) |name| {
                try names.append(
                    a,
                    if (mem.endsWith(u8, name, ": failed")) name[0 .. name.len - ": failed".len] else name,
                );
            } else if (r.starts(line, "SKIP ") or r.has(line, "empty stack trace")) {
                continue;
            } else if (closing(line)) |at| {
                try held.append(a, try std.fmt.allocPrint(a, "error: {s}", .{line[at + 2 ..]}));
                try said.put(a, line[0..at], try mem.join(a, "\n", held.items));
                held.clearRetainingCapacity();
            } else {
                if (held.items.len == 8) _ = held.orderedRemove(0);
                try held.append(a, line[0..@min(line.len, 700)]);
            }
        }
        for (names.items) |name| {
            const one = try add(a, &tests, name, log.job.name);
            if (one.said == null) one.said = said.get(name);
        }
        if (names.items.len == 0) _ = try add(a, &others, try errors(a, lines.items), log.job.name);
    }
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    for (others.items) |one| {
        try w.print("\n== no failed test [{s}]\n{s}", .{ try mem.join(a, " ", one.jobs.items), one.what });
    }
    if (tests.items.len > 0) try w.writeByte('\n');
    for (tests.items) |one| try w.print("FAIL {s} [{s}]\n", .{ one.what, try mem.join(a, " ", one.jobs.items) });
    for (tests.items) |one| try w.print("\n-- {s}\n{s}\n", .{ one.what, one.said orelse "(printed nothing)" });
    return out.written();
}

/// Where the name of a test ends in `x.test.a name: ErrorName`.
fn closing(line: S) ?usize {
    const at = mem.findLast(u8, line, ": ") orelse return null;
    const word = line[at + 2 ..];
    if (word.len < 2 or !ascii.isUpper(word[0])) return null;
    for (word) |c| if (!ascii.isAlphanumeric(c) and c != '_') return null;
    const name = mem.find(u8, line[0..at], ".test.") orelse return null;
    if (name == 0 or mem.findAny(u8, line[0..name], " \t") != null) return null;
    return at;
}

/// Compile and link errors with the two lines after each; else the end of the log.
fn errors(a: Allocator, lines: []const S) !S {
    var out: ArrayList(u8) = .empty;
    var near: usize = 0;
    for (lines) |line| {
        if ((r.starts(line, "error: ") or r.has(line, ": error: ")) and !mem.endsWith(u8, line, "compilation errors")) {
            near = 3;
        }
        if (near == 0) continue;
        near -= 1;
        if (r.starts(line, "failed command") or mem.endsWith(u8, line, "compilation errors")) continue;
        try out.print(a, "{s}\n", .{line[0..@min(line.len, 400)]});
    }
    if (out.items.len == 0) {
        for (lines[lines.len -| 25..]) |line| try out.print(a, "{s}\n", .{line[0..@min(line.len, 400)]});
    }
    return out.items;
}

test "only an ended run without a bad job passed" {
    const done: Job = .{ .id = 1, .status = "completed", .conclusion = "success", .name = "a" };
    var other = done;
    try testing.expectEqual(.ok, state(&.{ done, other }));
    other.conclusion = "cancelled";
    try testing.expectEqual(.fail, state(&.{ done, other }));
    other.conclusion = "startup_failure";
    try testing.expectEqual(.fail, state(&.{ done, other }));
    other = .{ .id = 2, .status = "queued", .conclusion = null, .name = "the run, without jobs" };
    try testing.expectEqual(.running, state(&.{ done, other }));
}

test "a failed test is told once, with its jobs and what it printed" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const stamp = "2026-12-22T00:00:00.0000000Z ";
    const raw = stamp ++
        "##[group]Run x\n" ++
        stamp ++
        "FAIL of the script\n" ++
        stamp ++
        "##[endgroup]\n" ++
        stamp ++
        "\x1b[31mexpected 1\x1b[0m, found 2\r\n" ++
        stamp ++
        "a.test.b c: TestExpectedEqual\n" ++
        stamp ++
        "FAIL a.test.b c: failed\n" ++
        stamp ++
        "##[error]exit 1\n" ++
        stamp ++
        "after\n";
    const text = try clean(a, raw);
    try testing.expectEqualStrings(
        "expected 1, found 2\na.test.b c: TestExpectedEqual\nFAIL a.test.b c: failed\n##[error]exit 1\n",
        text,
    );
    const job: Job = .{ .id = 1, .status = "completed", .conclusion = "failure", .name = "mac" };
    var linux = job;
    linux.name = "linux";
    try testing.expectEqualStrings(
        \\
        \\== no failed test [mac]
        \\x.zig:1:1: error: bad
        \\    here
        \\
        \\FAIL a.test.b c [mac linux]
        \\
        \\-- a.test.b c
        \\expected 1, found 2
        \\error: TestExpectedEqual
        \\
    , try report(
        a,
        &.{
            .{ .job = job, .text = text },
            .{ .job = linux, .text = text },
            .{ .job = job, .text = "x.zig:1:1: error: bad\n    here\nerror: 1 compilation errors\n" },
        },
    ));
}

test "a run without jobs has not passed, and a cancelled one has failed" {
    const job: Job = .{ .id = 1, .status = "completed", .conclusion = "success", .name = "tests" };
    var stopped = job;
    stopped.conclusion = "cancelled";
    try testing.expectEqual(.running, state(&.{}));
    try testing.expectEqual(.ok, state(&.{job}));
    try testing.expectEqual(.fail, state(&.{ job, stopped }));
}
