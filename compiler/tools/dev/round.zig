//! One score for many workers: they read OUT and fix causes, and never score everything.
const std = @import("std");
const r = @import("run.zig");
const git = @import("git.zig");
const mains = @import("mains.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;
const testing = std.testing;

const worse = "worse";
const plan_name = "plan";
const run_word = "run";
const score_step = "score";
const ledger_name = "ledger";
const steady_step = "steady";

pub const usage =
    \\dev round OUT                 one scoring round: build the ladder once from this checkout, score one thing at a time
    \\  JOBS=6 threads; ALL=1 scores 5,000 crates in place of the top 300; FULL=1 every crate; SCRIPTS=0 scores with the
    \\  build outputs and macro programs that exist, else build scripts without outputs for this source run first, in
    \\  their sandbox. With the ledger of a last round in OUT it scores the library, the crates that failed, are new or
    \\  are built from something else now, and a tenth of the rest, so that ten rounds see all. What it skipped is named
    \\  and counts as nothing. A landing needs FULL=1, which also builds all programs of OUT/run twice from nothing; else
    \\  a few are. Exit 1 when anything was lost.
    \\  OUT/score: ok, gap and wrong per rung on the library and the crates; whole crates last. OUT/worse: every function
    \\  that the last round had and this one lost, by cause. OUT/reject: rustc's own tests that must not compile, and each
    \\  error that we accept; one that we refused last round is a loss too. OUT/<rung>: every blocker in the library with
    \\  places. OUT/plan: which causes to fix together, best first, for the most whole crates, and the library functions
    \\  most waited for. OUT/slow: the crates and functions that took the most instructions and memory. OUT/run: programs
    \\  compiled and run against rustc's; one that ran last round and fails now is a loss, and so is a program whose
    \\  bytes depend on the process that builds it. OUT/before/: the last round.
    \\
;

const rungs = [_]S{ "names", "items", "bodies", "flow", "code" };

const Round = struct {
    d: *Dev,
    out: S,
    ladder: S,
    jobs: S,
    /// Every loss, for the end: the last line alone says whether there was one.
    lost: std.ArrayList(S) = .empty,

    fn at(p: *Round, name: S) !S {
        return p.d.path(&.{ p.out, name });
    }

    fn old(p: *Round, name: S) !S {
        return p.d.path(&.{ p.out, "before", name });
    }

    fn step(p: *Round, args: []const S, log: S) !r.Step {
        return .{ .argv = try mem.concat(p.d.a, S, &.{ &.{p.ladder}, args }), .log = try p.at(log), .tail = 5 };
    }

    fn loss(p: *Round, what: S) !void {
        try p.lost.append(p.d.a, what);
    }

    fn tell(p: *Round, line: S) !void {
        try p.d.say("{s}\n", .{line});
        try p.append(score_step, try p.d.fmt("{s}\n", .{line}));
    }

    fn append(p: *Round, name: S, more: S) !void {
        const file = try p.at(name);
        const now = if (try p.d.exists(file)) try p.d.read(file) else "";
        try p.d.write(file, try mem.concat(p.d.a, u8, &.{ now, more }));
    }

    /// What the ledger of the last round had and this one lacks goes to OUT/worse.
    fn compare(p: *Round, ledger: S, what: S) !void {
        if (!try p.d.exists(try p.old(ledger))) return;
        const log = "worse.new";
        const code = try p.d.runFor(
            try p.step(&.{ "--compare", try p.old(ledger), try p.at(ledger) }, log),
            &.{ 0, 1 },
        );
        const text = try p.d.read(try p.at(log));
        try p.append(worse, text);
        try p.d.remove(try p.at(log));
        if (code == 0) return;
        try p.loss(what);
        var lines = r.lines(text);
        for (0..40) |_| try p.d.say("{s}\n", .{lines.next() orelse break});
    }
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 1) return error.Usage;
    const out = try d.makeDir(args[0]);
    try std.process.setCurrentPath(d.io, d.compiler);
    var p: Round = .{
        .d = d,
        .out = out,
        .ladder = try d.path(&.{ d.compiler, "zig-out", "bin", "blaze-ladder" }),
        .jobs = try d.fmt("--jobs={d}", .{try d.number("JOBS") orelse 6}),
    };
    try setAside(&p);
    try mains.wait(d);
    // Every worker waits for this score, so its build does not queue behind theirs.
    try d.env.put("ZIG_SLOT", "1");
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "ladder-score" }) });
    const all: []const S = if (d.isSet("ALL")) &.{"--all"} else &.{};
    const full = d.isSet("FULL");
    const last = try d.exists(try p.old(ledger_name));
    const scripts = !r.eql(d.env.get("SCRIPTS") orelse "1", "0");
    if (scripts) try runScripts(&p, all, last);

    var score: std.ArrayList(S) = .empty;
    try score.append(d.a, "--score");
    try score.appendSlice(d.a, all);
    if (!scripts) try score.append(d.a, "--without-outputs");
    if (!full and last) try score.append(d.a, try d.fmt("--since={s}", .{try p.old(ledger_name)}));
    try score.appendSlice(d.a, &.{ try d.fmt("--ledger={s}", .{try p.at(ledger_name)}), p.jobs });
    try d.run(try p.step(score.items, score_step));
    const head = try git.text(d, &.{ "log", "-1", "--date=iso", "--format=%h %cd %s" });
    const scored = try d.fmt("{s}\n{s}", .{ head, try d.read(try p.at(score_step)) });
    try d.write(try p.at(score_step), scored);
    try d.say("{s}", .{scored});

    try d.run(try p.step(&.{ "--slow", try p.at(ledger_name) }, "slow"));
    try d.run(try p.step(&.{ "--plan", try p.at(ledger_name) }, plan_name));
    // A cause in the plan may be fixed since: the plan names the commit that was scored.
    const since = try git.text(
        d,
        &.{
            "log",
            "-1",
            "--date=iso",
            "--format=Scored at %h, %cd. What landed since may have fixed a cause: git log --oneline --no-merges %h.. -- compiler/src/rust",
        },
    );
    const plan = try d.read(try p.at(plan_name));
    try d.write(try p.at(plan_name), try d.fmt("{s}\n{s}", .{ since, plan }));
    try best(d, plan);
    try p.compare(ledger_name, "functions of the score");

    const tests = try rustcTests(d);
    try d.run(try p.step(
        &.{ tests, "--rung=reject", try d.fmt("--ledger={s}", .{try p.at("reject.ledger")}), p.jobs },
        "reject",
    ));
    var lines = r.lines(try d.read(try p.at("reject")));
    for (0..4) |_| try p.tell(lines.next() orelse break);
    try p.compare("reject.ledger", "programs that were refused");

    for (rungs) |rung| {
        try d.run(try p.step(&.{ "--blockers", try p.at(ledger_name), try d.fmt("--rung={s}", .{rung}) }, rung));
    }
    try programs(&p, full);

    for (p.lost.items) |what| try d.say("LOST {s}\n", .{what});
    if (p.lost.items.len != 0) {
        try d.say("round: FAIL; {s}\n", .{try p.at(worse)});
    } else {
        try d.say("round: nothing lost\n", .{});
    }
    return if (p.lost.items.len == 0) .ok else .fail;
}

/// A round that stopped before its ledger does not replace the last one that has it.
fn setAside(p: *Round) !void {
    const d = p.d;
    const before = try p.at("before");
    const whole = try d.exists(try p.at(ledger_name));
    if (whole or !try d.exists(before)) {
        try d.remove(before);
        try std.Io.Dir.cwd().createDirPath(d.io, before);
    }
    for ([_]S{ score_step, ledger_name, plan_name, "slow", worse, "reject", "reject.ledger", run_word, steady_step } ++
        rungs) |name|
    {
        const from = try p.at(name);
        if (!try d.exists(from)) continue;
        if (whole) try std.Io.Dir.cwd().rename(from, .cwd(), try p.old(name), d.io) else try d.remove(from);
    }
}

fn runScripts(p: *Round, all: []const S, last: bool) !void {
    const d = p.d;
    const corpus = try d.path(&.{ d.home, ".blaze", "corpus" });
    // A crate that is for another system needs what its scripts say there. The last score knows which.
    const systems: []const S = if (last) &.{try d.fmt("--systems={s}", .{try p.old(ledger_name)})} else &.{};
    // 1: some scripts have no outputs yet. It says which.
    if (try d.runFor(
        .{ .argv = try mem.concat(d.a, S, &.{ &.{ p.ladder, "--ready", corpus }, all, systems }) },
        &.{ 0, 1 },
    ) == 0) {
        return;
    }
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "host-scripts" }) });
    // 1: a script was refused, and its crates say so.
    const code = try d.runFor(
        try p.step(try mem.concat(d.a, S, &.{ &.{ "--scripts", corpus }, all, systems, &.{p.jobs} }), "scripts"),
        &.{ 0, 1 },
    );
    try d.say("{s}{s}\n", .{
        r.tail(try d.read(try p.at("scripts")), 1),
        if (code == 1) " (some were refused)" else "",
    });
}

/// The first three causes of the plan.
fn best(d: *Dev, plan: S) !void {
    var lines = r.lines(plan);
    var count: usize = 0;
    while (lines.next()) |line| {
        const digits = line.len - mem.trimStart(u8, line, "0123456789").len;
        if (digits == 0 or !r.starts(line[digits..], ". ")) continue;
        try d.say("{s}\n", .{line[0..@min(line.len, 200)]});
        count += 1;
        if (count == 3) return;
    }
}

/// rustc's tests at the commit whose library is pinned. They are data: nothing in them ever runs.
fn rustcTests(d: *Dev) !S {
    const commit = r.between(try d.read("src/rust/probe.zig"), "\nconst commit = \"", "\";") orelse
        return error.NoCommitNamedInProbeZig;
    const all = try d.path(&.{ d.home, ".blaze", "ui" });
    const ui = try d.path(&.{ all, commit });
    if (!try d.exists(ui)) {
        const url = "https://github.com/rust-lang/rust";
        const new = try d.makeDir(try d.path(&.{ all, try d.fmt("new.{d}", .{d.now().toMilliseconds()}) }));
        for ([_][]const S{
            &.{ "init", "-q" },
            &.{ "sparse-checkout", "set", "--no-cone", "/tests/ui/" },
            &.{ "fetch", "-q", "--depth", "1", "--filter=blob:none", url, commit },
            &.{
                "-c",
                "core.hooksPath=" ++ (if (@import("builtin").os.tag == .windows) "NUL" else "/dev/null"),
                "-c",
                "remote.origin.url=" ++ url,
                "-c",
                "remote.origin.promisor=true",
                "checkout",
                "-q",
                commit,
            },
        }) |args| try d.run(.{ .argv = try mem.concat(d.a, S, &.{ &.{ "git", "-C", new }, args }) });
        try std.Io.Dir.cwd().rename(new, .cwd(), ui, d.io);
    }
    return d.path(&.{ ui, "tests", "ui" });
}

fn programs(p: *Round, full: bool) !void {
    const d = p.d;
    const twice: []const S = if (full) &.{"--twice"} else &.{};
    const code = try ended(
        p,
        try p.step(try mem.concat(d.a, S, &.{ &.{ "src/rust/mono", "--rung=run" }, twice, &.{p.jobs} }), run_word),
    );
    // Order can leak in through threads, macros, tables of methods and generics, and these have all of them.
    if (!full) {
        const steady = try ended(
            p,
            try p.step(
                &.{
                    "src/rust/mono",
                    "--rung=run",
                    "--twice",
                    "--only=virtual.rs,closure.rs,std_threads,rayon,derives",
                    p.jobs,
                },
                steady_step,
            ),
        );
        if (steady != 0) {
            try p.loss(try d.fmt("the programs that are built twice: exit {d}; {s}", .{
                steady,
                try p.at(steady_step),
            }));
        }
    }
    const text = try d.read(try p.at(run_word));
    const ran = try good(d.a, text);
    try p.tell(try d.fmt("run: {d} programs as rustc's", .{ran.len}));
    var lines = r.lines(text);
    var whole = false;
    while (lines.next()) |line| {
        if (r.starts(line, "run: ") and r.has(line, " FAILED")) try p.tell(line);
        whole = whole or isTotal(line);
    }
    lines = r.lines(try d.read(try p.at(if (full) run_word else steady_step)));
    var steady_failed = false;
    while (lines.next()) |line| {
        if (r.starts(line, "steady: ")) {
            try p.tell(line);
            steady_failed = steady_failed or r.starts(line, "steady: FAILED");
        }
    }
    if (steady_failed) try p.loss("a program whose bytes differ from build to build");
    // An error that stopped the rung before its last line.
    if (!whole) {
        try p.tell(try d.fmt("run stopped with exit {d}:\n{s}", .{ code, r.tail(text, 3) }));
        try p.loss("the run of the programs did not end");
    }
    if (!try d.exists(try p.old(run_word))) return;
    for (try r.without(d.a, try good(d.a, try d.read(try p.old(run_word))), ran)) |name| {
        const line = try d.fmt("run lost: {s}", .{name});
        try d.say("{s}\n", .{line});
        try p.append(worse, try d.fmt("{s}\n", .{line}));
        try p.loss(try d.fmt("a program that ran: {s}", .{name}));
    }
}

/// Any exit code: what the log lacks then is a loss of its own.
fn ended(p: *Round, step: r.Step) !u8 {
    var quiet = step;
    quiet.quiet = true;
    p.d.run(quiet) catch |err| return if (err == error.StepFailed) p.d.code else err;
    return 0;
}

/// `run: 40/41 programs match rustc, ..`
fn isTotal(line: S) bool {
    const rest = mem.cutPrefix(u8, line, "run: ") orelse return false;
    const count = mem.trimStart(u8, rest, "0123456789");
    if (count.len == rest.len or !r.starts(count, "/")) return false;
    const of = mem.trimStart(u8, count[1..], "0123456789");
    return of.len < count.len - 1 and r.starts(of, " programs");
}

/// The programs that ran as rustc's do: `run: NAME .. rustc`.
fn good(a: mem.Allocator, text: S) ![]S {
    var list: std.ArrayList(S) = .empty;
    var lines = r.lines(text);
    while (lines.next()) |line| {
        const rest = mem.cutPrefix(u8, line, "run: ") orelse continue;
        if (!mem.endsWith(u8, rest, " rustc")) continue;
        try list.append(a, rest[0..mem.findScalar(u8, rest, ' ').?]);
    }
    return r.sorted(list.items);
}

test "the lines of the run rung" {
    const text = "run: a.rs as rustc\nrun: b.rs FAILED\nrun: 1/2 programs match rustc, 3 G instructions\n";
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const names = try good(arena.allocator(), text);
    try testing.expectEqual(1, names.len);
    try testing.expectEqualStrings("a.rs", names[0]);
    try testing.expect(isTotal("run: 1/2 programs match rustc, 3 G instructions") and
        !isTotal("run: 1/x programs") and
        !isTotal("run: b.rs FAILED"));
}
