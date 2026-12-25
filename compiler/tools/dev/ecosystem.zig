//! The open-source projects of compiler/tools/ci/ecosystem.json, built and started with the `blaze` on PATH. This runs
//! their code: on a machine of the continuous integration, or on yours when you ask for it.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev ecosystem [PROJECT]       build and start the projects of compiler/tools/ci/ecosystem.json with the `blaze` on PATH; runs their code
    \\  Exit 1 when a "required" project fails. A "climbing" one is only reported.
    \\
;

const Tier = enum { required, climbing };
/// A command of `smoke` is words with one space between them, without quotes. Each reads `input`.
const Project = struct {
    name: S,
    tier: Tier,
    lang: S,
    repo: ?S = null,
    ref: ?S = null,
    path: ?S = null,
    smoke: []const S,
    input: S = "",
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len > 1) return error.Usage;
    const file = try d.read(try d.path(&.{ d.compiler, "tools", "ci", "ecosystem.json" }));
    const all = (try std.json.parseFromSliceLeaky(struct {
        projects: []const Project,
    }, d.a, file, .{ .ignore_unknown_fields = true })).projects;
    const work = try d.scratch();
    defer d.discard(work);
    var table: std.Io.Writer.Allocating = .init(d.a);
    try table.writer.writeAll("| Project | Tier | Result | Seconds |\n|---|---|---|---|\n");
    var ran: usize = 0;
    var failed: usize = 0;
    for (all) |project| {
        if (args.len == 1 and !r.eql(args[0], project.name)) continue;
        ran += 1;
        try d.say("::group::{s} ({t})\n", .{ project.name, project.tier });
        const start = d.now();
        const result = try smoke(d, project, work);
        const seconds = start.durationTo(d.now()).toSeconds();
        if (result) |why| {
            if (project.tier == .required) failed += 1;
            try d.say("::{s}::{s}: {s}\n", .{
                if (project.tier == .climbing) "warning" else "error",
                project.name,
                why,
            });
        }
        try d.say("::endgroup::\n{s}: {s} ({d} s)\n", .{ project.name, result orelse "passed", seconds });
        try table.writer.print("| {s} | {t} | {s} | {d} |\n", .{
            project.name,
            project.tier,
            result orelse "passed",
            seconds,
        });
    }
    if (ran == 0) {
        try d.note("ecosystem: no such project in compiler/tools/ci/ecosystem.json\n", .{});
        return .usage;
    }
    if (d.env.get("GITHUB_STEP_SUMMARY")) |summary| if (summary.len > 0) try d.write(summary, table.written());
    try d.say("{d} projects, {d} required failures\n", .{ ran, failed });
    return if (failed == 0) .ok else .fail;
}

/// Why it failed, or null.
fn smoke(d: *Dev, project: Project, work: S) !?S {
    const dir = if (project.path) |path| try d.path(&.{ d.root, path }) else fetched: {
        const dir = try d.makeDir(try d.path(&.{ work, project.name }));
        const repo = project.repo orelse return error.ProjectWithoutPlace;
        const ref = project.ref orelse return error.ProjectWithoutRef;
        for ([_][]const S{
            &.{ "git", "init", "-q" },
            &.{ "git", "fetch", "-q", "--depth", "1", repo, ref },
            &.{ "git", "checkout", "-q", "FETCH_HEAD" },
        }) |argv| {
            if (!try passes(d, .{ .argv = argv, .cwd = dir })) return try d.fmt("could not fetch {s}", .{ref});
        }
        break :fetched dir;
    };
    const input = try d.path(&.{ work, "input" });
    try d.write(input, project.input);
    for (project.smoke) |command| {
        try d.say("+ {s}\n", .{command});
        var words: std.ArrayList(S) = .empty;
        var it = std.mem.splitScalar(u8, command, ' ');
        while (it.next()) |word| try words.append(d.a, word);
        if (!try passes(d, .{ .argv = words.items, .cwd = dir, .reads = input })) {
            return try d.fmt("failed: {s}", .{command});
        }
    }
    return null;
}

fn passes(d: *Dev, step: r.Step) !bool {
    return (try d.each(&.{step}))[0];
}
