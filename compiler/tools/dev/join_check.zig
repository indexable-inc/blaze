//! What a join of branches must pass before it is pushed.
const std = @import("std");
const r = @import("run.zig");
const mains = @import("mains.zig");
const Dev = r.Dev;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

const build_word = "build";

pub const usage =
    \\dev join-check LEDGER [OUT]   what a join of branches must pass before it is pushed, about 15 minutes
    \\  LEDGER: the last full score. OUT: every log (default /tmp/blaze-join-check). JOBS=4 threads.
    \\  1. `zig build check` for four systems. 2. Both halves of the test suite. 3. A program that an unoptimised and an
    \\  optimised compiler build in turn (`dev two-modes`). 4. Compared with LEDGER, where every function that it had and
    \\  this checkout lost is named: the 300 most used crates through the borrow checker, and to machine code the 60 most
    \\  used and the 100 of compiler/tools/dev/sample100.txt. A smaller choice once missed a refused nom and a crash.
    \\  The end repeats every part, and the last line is PASS or FAIL. Exit 1 when any part failed.
    \\dev join-check --judge LEDGER OUT     only compares the ledgers in OUT again, with the ladder built there
    \\
;

/// What each part said last, for the end: a part that failed long before the last line was once overread.
const Report = struct {
    d: *Dev,
    base: S,
    out: S,
    ladder: S,
    judge: bool,
    passed: ArrayList(S) = .empty,
    failed: ArrayList(S) = .empty,
    lost: usize = 0,

    fn part(p: *Report, ok: bool, text: S) !void {
        try p.d.say("{s} {s}\n", .{ if (ok) "ok  " else "FAIL", text });
        try (if (ok) &p.passed else &p.failed).append(p.d.a, text);
    }

    fn end(p: *Report) !r.Exit {
        const failed = p.failed.items.len;
        try p.d.say("\njoin-check: {d} failed, {d} ok, {d} functions lost; details: {s}\n", .{
            failed,
            p.passed.items.len,
            p.lost,
            p.out,
        });
        for (p.passed.items) |text| try p.d.say("ok   {s}\n", .{text});
        for (p.failed.items) |text| try p.d.say("FAIL {s}\n", .{text});
        // The last line, for whoever reads only that, or loses the exit code in a pipe.
        try p.d.say("join-check: {s}\n", .{if (failed == 0) "PASS" else "FAIL"});
        return if (failed == 0) .ok else .fail;
    }

    fn file(p: *Report, name: S) !S {
        return p.d.path(&.{ p.out, name });
    }

    /// Runs them all at once. Their failures are one part.
    fn stage(p: *Report, name: S, steps: []const r.Step) !void {
        try p.part(mem.findScalar(bool, try p.d.each(steps), false) == null, name);
    }

    /// False when it failed, and then that is a part.
    fn build(p: *Report, failure: S, step: S, prefix: S) !bool {
        p.d.run(.{
            .argv = try p.d.self(&.{ "zig", build_word, step, "--prefix", try p.file(prefix) }),
            .cwd = p.d.compiler,
            .log = try p.file(try p.d.fmt("{s}.log", .{prefix})),
            .tail = 20,
        }) catch |err| {
            if (err != error.StepFailed) return err;
            try p.part(false, failure);
            return false;
        };
        return true;
    }

    fn score(p: *Report, name: S, rung: S, args: []const S) !void {
        const d = p.d;
        const ledger = try p.file(try d.fmt("{s}.ledger", .{name}));
        if (!p.judge) {
            try mains.wait(d);
            const jobs = try d.number("JOBS") orelse 4;
            const argv = try mem.concat(
                d.a,
                S,
                &.{
                    &.{p.ladder},
                    args,
                    &.{
                        "--score",                        "--without-outputs",
                        try d.fmt("--rung={s}", .{rung}), try d.fmt("--ledger={s}", .{ledger}),
                        try d.fmt("--jobs={d}", .{jobs}),
                    },
                },
            );
            // What it refuses is a result and exits 0.
            d.run(.{ .argv = argv, .cwd = d.compiler, .log = try p.file(name), .tail = 5 }) catch |err| switch (err) {
                error.StepFailed => return p.part(
                    false,
                    try d.fmt("{s}: the score ended with exit {d}", .{ name, d.code }),
                ),
                else => return err,
            };
        }
        if (!try d.exists(ledger)) return p.part(false, try d.fmt("{s}: no ledger", .{name}));
        const worse = try p.file(try d.fmt("{s}.worse", .{name}));
        const same = try d.runFor(
            .{ .argv = &.{ p.ladder, "--compare-part", p.base, ledger }, .cwd = d.compiler, .log = worse, .tail = 5 },
            &.{ 0, 1 },
        ) == 0;
        const text = try d.read(worse);
        if (!same) try shown(d, text);
        const sum = summary(text) orelse
            return p.part(false, try d.fmt("{s}: the comparison did not end: {s}", .{ name, r.tail(text, 1) }));
        p.lost += sum.lost;
        try p.part(same and sum.lost == 0, try d.fmt("{s}: {s}", .{ name, sum.line }));
    }

    fn scores(p: *Report) !r.Exit {
        // A crate that waits for the output of a build script is named and judged as far as it goes.
        try p.score("most", "flow", &.{"--ranks=1-300"});
        try p.score("sample", "code", &.{try p.d.fmt("--crates={s}/compiler/tools/dev/sample100.txt", .{p.d.root})});
        try p.score("top", "code", &.{"--ranks=1-60"});
        return p.end();
    }
};

/// Null when the comparison did not end: then it says nothing about losses.
fn summary(text: S) ?struct { line: S, lost: usize } {
    var lines = r.lines(text);
    while (lines.next()) |line| {
        const rest = mem.cutPrefix(u8, line, "compare: ") orelse continue;
        const count, _ = mem.cut(u8, rest, " lost,") orelse continue;
        return .{ .line = line, .lost = std.fmt.parseInt(usize, count, 10) catch continue };
    }
    return null;
}

/// Each kind of loss with the three lines after it, 30 lines at most.
fn shown(d: *Dev, text: S) !void {
    var lines = r.lines(text);
    var after: usize = 0;
    var count: usize = 0;
    while (lines.next()) |line| {
        if (r.starts(line, "LOST") or r.starts(line, "UNLOADED")) after = 4;
        if (r.starts(line, "NO CODE") or r.starts(line, "GONE")) after = @max(after, 1);
        if (after == 0) continue;
        after -= 1;
        count += 1;
        if (count > 30) return;
        try d.say("{s}\n", .{line[0..@min(line.len, 200)]});
    }
}

pub fn run(d: *Dev, given: []const S) !r.Exit {
    const judge = given.len > 0 and r.eql(given[0], "--judge");
    const args = if (judge) given[1..] else given;
    if (args.len == 0 or args.len > 2 or judge and args.len != 2) return error.Usage;
    const base = d.real(args[0]) catch |err| {
        try d.note("join-check: {s}: {t}\n", .{ args[0], err });
        return .usage;
    };
    const place = if (args.len == 2) args[1] else "/tmp/blaze-join-check";
    if (judge and !try d.exists(place)) return error.Usage;
    if (!judge) try d.remove(place);
    const out = try d.makeDir(place);
    var p: Report = .{
        .d = d,
        .base = base,
        .out = out,
        .judge = judge,
        .ladder = try d.path(&.{ out, build_word, "bin", "blaze-ladder" }),
    };
    try d.env.put("ZIG_SLOT", "1");
    if (judge) return p.scores();
    try standard(d);
    if (try conflict(d)) |file| {
        try p.part(false, try d.fmt("a conflict marker is left in {s}", .{file}));
        return p.end();
    }

    const targets = [_]S{ "native", "x86_64-linux", "aarch64-linux", "x86_64-windows" };
    var checks: [targets.len]r.Step = undefined;
    for (&checks, targets) |*step, target| {
        step.* = .{
            .argv = try d.self(&.{ "zig", build_word, "check", try d.fmt("-Dtarget={s}", .{target}) }),
            .cwd = d.compiler,
            .log = try p.file(try d.fmt("check-{s}", .{target})),
        };
    }
    try p.stage("check on four systems", &checks);
    if (p.failed.items.len > 0) {
        try first(d, &checks, "error:", false);
        return p.end();
    }

    // `dev fast` translates its tests, so what needs the sandbox or the Mac's own code runs in a native build.
    var native: ArrayList(S) = .empty;
    try native.appendSlice(d.a, try d.self(&.{ "zig", build_word, "test" }));
    for ([_]S{
        "codegen",  "rust.ext_comptime", "rust.mono", "rust.code", "rust.host",
        "project.", "fast.",             "ir.",       "link",
    }) |filter| {
        try native.append(d.a, try d.fmt("-Dfilter={s}", .{filter}));
    }
    const tests = [_]r.Step{
        .{ .argv = try d.self(&.{ "fast", "test", "gate" }), .log = try p.file("fast") },
        .{ .argv = native.items, .cwd = d.compiler, .log = try p.file("native") },
    };
    try p.stage("tests", &tests);
    try first(d, &tests, "FAIL", true);

    if (!try p.build("the ladder does not build", "ladder-score", build_word)) return p.end();
    if (!try p.build("the unoptimised ladder does not build", "ladder-dev", "dev")) return p.end();
    try mains.wait(d);
    try p.stage(
        "two builds read each other's store",
        &.{.{
            .argv = try d.self(&.{ "two-modes", try d.path(&.{ out, "dev", "bin", "blaze-ladder-dev" }), p.ladder }),
            .log = try p.file("modes"),
            .tail = 5,
        }},
    );
    return p.scores();
}

/// The first 20 different lines of the logs with these words.
fn first(d: *Dev, steps: []const r.Step, words: S, at_start: bool) !void {
    var found: ArrayList(S) = .empty;
    for (steps) |step| {
        var lines = r.lines(try d.read(step.log.?));
        while (lines.next()) |line| {
            if (if (at_start) r.starts(line, words) else r.has(line, words)) try found.append(d.a, line);
        }
    }
    const all = r.sorted(found.items);
    for (all[0..@min(all.len, 20)]) |line| try d.say("{s}\n", .{line});
}

/// Without it "a program that uses std runs" skips on a Mac, and two failures of it once reached CI.
fn standard(d: *Dev) !void {
    if (!d.isSet("BLAZE_STD")) {
        try d.env.put("BLAZE_STD", try d.path(&.{ d.home, ".blaze", "library", try d.libraryDigest(), "library" }));
    }
    const std_ = d.env.get("BLAZE_STD").?;
    if (try d.exists(try d.path(&.{ std_, "std", "src", "lib.rs" }))) return;
    try d.note("join-check: no standard library in {s}\n", .{std_});
    return error.Refused;
}

fn conflict(d: *Dev) !?S {
    var dir = try std.Io.Dir.cwd().openDir(d.io, try d.path(&.{ d.compiler, "src" }), .{ .iterate = true });
    defer dir.close(d.io);
    var walk = try dir.walk(d.a);
    while (try walk.next(d.io)) |entry| {
        if (entry.kind != .file) continue;
        var lines = r.lines(try dir.readFileAlloc(d.io, entry.path, d.a, .unlimited));
        while (lines.next()) |line| {
            for ([_]S{ "<<<<<<<", ">>>>>>>" }) |mark| if (r.starts(line, mark)) return try d.a.dupe(u8, entry.path);
        }
    }
    return null;
}

test "a comparison without its last line is no pass" {
    try std.testing.expectEqual(
        3,
        summary("LOST flow x\ncompare: 3 lost, 0 gap->wrong\ncompare: 1 crates were not scored").?.lost,
    );
    try std.testing.expectEqual(null, summary("LOST flow x\nthread 1 panic: compare: 3 lost,"));
    try std.testing.expectEqual(null, summary(""));
}
