//! The edit loop on a Mac: 3-4 s from an edit to a running program, where LLVM takes 35-50.
//! Zig's own x86_64 generator, under Rosetta: programs run 2-3 times slower than native, so whole rounds are scored
//! with `zig build ladder-dev` and landed with the gate. Tests of aarch64 code generation are skipped here, and the
//! ladder's run rung has no target. The code rung lowers for arm64 macOS as always.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const mains = @import("mains.zig");
const slot = @import("slot.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev fast test FILTER...       the edit loop on a Mac, 4 s: run the tests whose name contains a filter (`gate`: all)
    \\dev fast check DIR            check a package with this checkout (no native test execution under Rosetta)
    \\dev fast ladder ROOT --rung=bodies    run the ladder (any arguments of `zig build ladder --`)
    \\dev fast steady [PROGRAM.rs]          build it twice from nothing, compare every byte (ladder/steady.zig)
    \\dev fast random SECONDS [SEED]        edit a program at random and compare each check with one from nothing
    \\dev fast random SECONDS SEED DIR...   `blaze check` against `blaze check --fresh` on copies of real packages, two
    \\                                      minutes each in turn
    \\  It needs a Zig of its own, built once per Mac: dev zig-fast
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (builtin.os.tag != .macos) {
        try d.note("fast: only on a Mac; use zig build test -Dfilter=..\n", .{});
        return .usage;
    }
    if (args.len == 0) return error.Usage;
    const What = enum { @"test", check, ladder, steady, random };
    const what = std.meta.stringToEnum(What, args[0]) orelse return error.Usage;
    const rest = args[1..];
    const seconds = if (what != .random) 0 else if (rest.len == 0) return error.Usage else std.fmt.parseInt(i64, rest[0], 10) catch return error.Usage;
    if (what == .random and seconds <= 0 or what == .@"test" and rest.len == 0) return error.Usage;
    const package = if (what == .check) (if (rest.len == 1) try d.real(rest[0]) else return error.Usage) else "";
    try mains.wait(d);
    // The scoring build goes first; see slot.zig. `random` runs for hours beside other work.
    slot.niceTo(if (what == .random) 20 else 10);
    try std.process.setCurrentPath(d.io, d.compiler);
    try d.env.put("ZIG_LIB_DIR", d.env.get("ZIG_LIB_DIR") orelse try d.path(&.{ d.home, ".local", "zig", "lib" }));
    // Rosetta has AVX2 and FMA, and cpuid says so only when asked.
    try d.env.put("ROSETTA_ADVERTISE_AVX", "1");
    try std.Io.Dir.cwd().createDirPath(d.io, dir);
    try leftovers(d);
    if (what == .random and rest.len > 2) return packages(d, seconds, rest[1], rest[2..]);
    const zig = try @import("zig_fast.zig").place(d);
    if (!try d.exists(zig)) {
        try d.note("fast: this Mac has no fast Zig for this checkout's patch; build it once with dev zig-fast\n", .{});
        return .usage;
    }
    const sources = try digests(d);
    // One output per tool and process, so that two runs do not replace each other's program.
    const program = try d.fmt("{s}/{t}.{d}", .{ dir, what, std.c.getpid() });
    defer d.discard(program);
    defer d.discard(d.fmt("{s}.dSYM", .{program}) catch @panic("OOM"));
    var build: std.ArrayList(S) = .empty;
    const optimise: S = switch (what) {
        .@"test", .random => "-Odebug",
        .check, .ladder => "-Osafe",
        // Without safety checks, which fill all new memory with one byte and so hide what reads it unwritten.
        .steady => "-Ofast",
    };
    const tests = what == .@"test" or what == .random;
    const root: S = if (tests) "-Mroot=src/all_tests.zig" else if (what == .check) "-Mroot=src/main.zig" else "-Mroot=src/ladder_main.zig";
    // f16c: without it a conversion to f16 calls a routine that returns in ax, and this generator reads xmm0.
    try build.appendSlice(d.a, &.{ zig, if (tests) "test" else "build-exe", "-fno-llvm", "-target", "x86_64-macos", "-mcpu=baseline+f16c", "-lc", "--stack", "268435456", "--cache-dir", ".zig-cache", optimise, "--dep", "sources", root, sources });
    const any = "rust.reuse after any";
    const filters: []const S = if (what == .random) &.{any} else if (what != .@"test" or rest.len == 1 and r.eql(rest[0], "gate")) &.{} else rest;
    for (filters) |filter| try build.appendSlice(d.a, &.{ "--test-filter", filter });
    if (tests) try build.appendSlice(d.a, &.{ "--test-runner", "test_runner.zig", "--test-no-exec" });
    try build.append(d.a, try d.fmt("-femit-bin={s}", .{program}));
    try d.run(.{ .argv = build.items, .input = true });

    var command: std.ArrayList(S) = .empty;
    try command.append(d.a, program);
    switch (what) {
        .@"test" => for (filters) |filter| try command.append(d.a, try d.fmt("--filter={s}", .{filter})),
        .check => try command.appendSlice(d.a, &.{ "check", package }),
        .steady => {
            try command.append(d.a, "--steady");
            try command.appendSlice(d.a, if (rest.len > 0) rest else &.{"src/ladder/steady.rs"});
        },
        .ladder => {
            try command.appendSlice(d.a, rest);
            try scored(d, &command, rest);
        },
        .random => {
            var seed = if (rest.len > 1) std.fmt.parseInt(u64, rest[1], 10) catch return error.Usage else @as(u64, @intCast(d.now().toSeconds()));
            const end = d.now().toSeconds() + seconds;
            while (true) : (seed += 1) {
                // A budget of time, which load cannot turn into a failure.
                const left = end - d.now().toSeconds();
                if (left <= 0) return .ok;
                try d.say("seed {d}\n", .{seed});
                try d.run(.{ .argv = &.{ program, "--filter=" ++ any }, .env = &.{ .{ "BLAZE_SECONDS", try d.fmt("{d}", .{@min(left, 40)}) }, .{ "BLAZE_SEED", try d.fmt("{d}", .{seed}) } } });
            }
        },
    }
    try d.run(.{ .argv = command.items, .input = true });
    return .ok;
}

const dir = ".zig-cache/fast";

/// What a killed run left: the name ends in its process.
fn leftovers(d: *Dev) !void {
    var all = try std.Io.Dir.cwd().openDir(d.io, dir, .{ .iterate = true });
    defer all.close(d.io);
    var it = all.iterate();
    while (try it.next(d.io)) |entry| {
        var parts = std.mem.splitScalar(u8, entry.name, '.');
        const name = parts.first();
        for ([_]S{ "test", "check", "ladder", "steady", "random" }) |tool| {
            if (r.eql(name, tool)) break;
        } else continue;
        const pid = std.fmt.parseInt(std.c.pid_t, parts.next() orelse continue, 10) catch continue;
        const code = std.c.kill(pid, @fromBackingInt(@intCast(0)));
        if (code != 0 and std.c.errno(code) == .SRCH) try all.deleteTree(d.io, entry.name);
    }
}

fn hash(d: *Dev, file: S) ![16]u8 {
    var sum: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(try d.read(file), &sum, .{});
    return std.fmt.bytesToHex(sum[0..8].*, .lower);
}

/// The module with the digests that name store entries. Its tool is native, so it is built once for each of its versions.
fn digests(d: *Dev) !S {
    const tool = try d.fmt("{s}/sources-{s}", .{ dir, &try hash(d, "sources.zig") });
    if (!try d.exists(tool)) {
        const new = try d.fmt("{s}.{d}", .{ tool, std.c.getpid() });
        try d.run(.{ .argv = &.{ try slot.real(d), "build-exe", "-Osafe", "sources.zig", "--cache-dir", ".zig-cache", try d.fmt("-femit-bin={s}", .{new}) } });
        try std.Io.Dir.cwd().rename(new, .cwd(), tool, d.io);
    }
    try d.run(.{ .argv = &.{ tool, "src", dir ++ "/sources.zig", "0.0.0-dev" } });
    return "-Msources=" ++ dir ++ "/sources.zig";
}

/// A score of this checkout is compared with its own last one, the first with the machine's, and uses the idle cores.
fn scored(d: *Dev, command: *std.ArrayList(S), args: []const S) !void {
    var rung: S = "score";
    var score = false;
    var ledger = false;
    var jobs = false;
    for (args) |arg| {
        if (r.eql(arg, "--score")) score = true;
        if (r.starts(arg, "--ledger=")) ledger = true;
        if (r.starts(arg, "--jobs=")) jobs = true;
        if (std.mem.cutPrefix(u8, arg, "--rung=")) |name| rung = name;
    }
    if (!score) return;
    if (!ledger) {
        const mine = try d.fmt("{s}/score.{s}.ledger", .{ dir, rung });
        const shared = try d.path(&.{ d.home, ".blaze", try d.fmt("ladder-300.{s}.ledger", .{rung}) });
        if (!try d.exists(mine) and try d.exists(shared)) try std.Io.Dir.cwd().copyFile(shared, .cwd(), mine, d.io, .{});
        try command.append(d.a, try d.fmt("--ledger={s}", .{mine}));
    }
    if (!jobs) {
        const load = try d.text(.{ .argv = &.{ "/usr/sbin/sysctl", "-n", "vm.loadavg" } });
        var words = std.mem.tokenizeAny(u8, load, "{ }");
        const idle = @as(f64, @floatFromInt(try std.Thread.getCpuCount())) - try std.fmt.parseFloat(f64, words.next() orelse return error.UnknownLoad);
        try command.append(d.a, try d.fmt("--jobs={d}", .{@as(u32, @intFromFloat(std.math.clamp(idle, 4, 12)))}));
    }
}

fn packages(d: *Dev, seconds: i64, first: S, dirs: []const S) !r.Exit {
    var seed = std.fmt.parseInt(u64, first, 10) catch return error.Usage;
    // These need the optimised ones, which other builds of this checkout replace.
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "ladder-score", "user", "host-scripts" }) });
    const own = try d.fmt("{s}/random.{d}", .{ dir, std.c.getpid() });
    try std.Io.Dir.cwd().createDirPath(d.io, own);
    defer d.discard(own);
    for ([_]S{ "blaze-ladder", "blaze-user", "blaze-host-tool", "blaze-host-worker", "libblaze-host-parents.dylib", "libblaze-macro-host.dylib" }) |name|
        try std.Io.Dir.cwd().copyFile(try d.path(&.{ "zig-out/bin", name }), .cwd(), try d.path(&.{ own, name }), d.io, .{});
    const ladder = try d.path(&.{ own, "blaze-ladder" });
    const user = try d.path(&.{ own, "blaze-user" });
    const end = d.now().toSeconds() + seconds;
    var exit: r.Exit = .ok;
    while (true) : (seed += 1000) for (dirs) |package| {
        if (d.now().toSeconds() >= end) return exit;
        // 1: a difference, which stays on disk. All others end the run.
        if (try d.runFor(.{ .argv = &.{ ladder, "--edits", user, package, "120", try d.fmt("{d}", .{seed}) } }, &.{ 0, 1 }) == 1) exit = .fail;
    };
}
