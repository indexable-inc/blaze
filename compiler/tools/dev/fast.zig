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
const Io = std.Io;
const c = std.c;
const fmt = std.fmt;
const fs = std.fs;
const mem = std.mem;

pub const usage =
    \\dev fast test FILTER...       the edit loop on a Mac, 4 s: run the tests whose name contains a filter (`gate`: all)
    \\                              less is compiled when every filter starts with `ir.` or `codegen.`
    \\dev fast blaze [OUT]          build a fast-iteration blaze binary in ~4 s (default: compiler/.zig-cache/fast/blaze)
    \\dev fast lab [OUT]            build only the optimizer and code generation, for programs that
    \\                              `blaze build --opt speed --freeze FILE` wrote (src/lab_main.zig)
    \\  For blaze and lab, OUT can be a new file in an existing directory. Relative paths start where you run dev.
    \\dev fast ladder ROOT --rung=bodies    run the ladder (any arguments of `zig build ladder --`)
    \\dev fast steady [PROGRAM.rs]          build it twice from nothing, compare every byte (ladder/steady.zig)
    \\dev fast random EDITS [SEED]        edit a program at random and compare each check with one from nothing
    \\dev fast random EDITS SEED DIR...   `blaze check` against `blaze check --fresh` on copies of real packages,
    \\                                      EDITS attempts per package
    \\  It needs a Zig of its own, built once per Mac: dev zig-fast
    \\
;

/// The smallest test program that has every test the filters name.
fn suite(filters: []const S) S {
    var widest: enum { ir, codegen, all } = .ir;
    for (filters) |filter| {
        if (mem.startsWith(u8, filter, "ir.")) continue;
        widest = if (widest != .all and mem.startsWith(u8, filter, "codegen.")) .codegen else .all;
    }
    return switch (widest) {
        .ir => "-Mroot=src/ir_tests.zig",
        .codegen => "-Mroot=src/codegen_tests.zig",
        .all => "-Mroot=src/all_tests.zig",
    };
}

test suite {
    const t = std.testing;
    try t.expectEqualStrings("-Mroot=src/ir_tests.zig", suite(&.{"ir.opt.gvn"}));
    try t.expectEqualStrings("-Mroot=src/codegen_tests.zig", suite(&.{ "codegen.aarch64", "ir.opt" }));
    try t.expectEqualStrings("-Mroot=src/all_tests.zig", suite(&.{ "ir.opt", "rust.mono", "codegen." }));
    try t.expectEqualStrings("-Mroot=src/all_tests.zig", suite(&.{"gvn"}));
}

/// Resolve before entering the checkout. A dangling symlink is an existing entry.
fn output(d: *Dev, name: S) !S {
    _ = Io.Dir.cwd().statFile(d.io, name, .{ .follow_symlinks = false }) catch |err| {
        if (err != error.FileNotFound or name.len == 0 or fs.path.isSep(name[name.len - 1])) return err;
        const parent = try d.real(fs.path.dirname(name) orelse ".");
        return d.path(&.{ parent, fs.path.basename(name) });
    };
    return d.real(name);
}

test "fast resolves new outputs from the caller and keeps existing symlink targets" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env: std.process.Environ.Map = .init(a);
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var d: Dev = .{ .a = a, .io = t.io, .env = &env, .root = root, .compiler = "", .home = "" };
    const cwd = try d.real(".");
    const file = try d.path(&.{ root, "new" });
    const relative = try fs.path.relativeAlloc(a, cwd, null, cwd, file);
    try t.expectEqualStrings(file, try output(&d, relative));
    try t.expectEqualStrings(file, try output(&d, file));
    try t.expect(!try d.exists(file));
    try t.expectError(error.FileNotFound, output(&d, try d.path(&.{ file, "child" })));
    try t.expectError(error.FileNotFound, output(&d, try d.fmt("{s}/", .{file})));
    try tmp.dir.symLink(t.io, "new", "link", .{});
    const link = try d.path(&.{ root, "link" });
    try t.expectError(error.FileNotFound, output(&d, link));
    try d.write(file, "old");
    try t.expectEqualStrings(file, try output(&d, link));
    try t.expectEqualStrings("old", try d.read(file));
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (builtin.os.tag != .macos) {
        try d.note("fast: only on a Mac; use zig build test -Dfilter=..\n", .{});
        return .usage;
    }
    if (args.len == 0) return error.Usage;
    const What = enum { @"test", blaze, lab, ladder, steady, random };
    const what = std.meta.stringToEnum(What, args[0]) orelse return error.Usage;
    const rest = args[1..];
    const fuel = if (what != .random)
        0
    else if (rest.len == 0)
        return error.Usage
    else
        fmt.parseUnsigned(u64, rest[0], 10) catch return error.Usage;
    if (what == .random and fuel == 0 or
        what == .@"test" and rest.len == 0 or
        (what == .blaze or what == .lab) and rest.len > 1)
    {
        return error.Usage;
    }
    const out_override: ?S = if ((what == .blaze or what == .lab) and rest.len == 1) try output(d, rest[0]) else null;
    try @import("git.zig").enter(d);
    try mains.wait(d);
    // The scoring build goes first; see slot.zig. `random` runs for hours beside other work.
    slot.niceTo(if (what == .random) 20 else 10);
    try std.process.setCurrentPath(d.io, d.compiler);
    try d.env.put("ZIG_LIB_DIR", d.env.get("ZIG_LIB_DIR") orelse try d.path(&.{ d.home, ".local", "zig", "lib" }));
    // Rosetta has AVX2 and FMA, and cpuid says so only when asked.
    try d.env.put("ROSETTA_ADVERTISE_AVX", "1");
    try Io.Dir.cwd().createDirPath(d.io, dir);
    try leftovers(d);
    if (what == .random and rest.len > 2) return packages(d, fuel, rest[1], rest[2..]);
    const zig = try @import("zig_fast.zig").place(d);
    if (!try d.exists(zig)) {
        try d.note("fast: this Mac has no fast Zig for this checkout's patch; build it once with dev zig-fast\n", .{});
        return .usage;
    }
    const sources = try digests(d);
    // One output per tool and process, so that two runs do not replace each other's program.
    const stays = what == .blaze or what == .lab;
    const program = if (stays)
        (out_override orelse try d.fmt("{s}/{t}", .{ dir, what }))
    else
        try d.fmt("{s}/{t}.{d}", .{ dir, what, c.getpid() });
    defer if (!stays) d.discard(program);
    defer if (!stays) d.discard(d.fmt("{s}.dSYM", .{program}) catch @panic("OOM"));
    var build: std.ArrayList(S) = .empty;
    const optimise: S = switch (what) {
        .@"test", .random => "-Odebug",
        .ladder => "-Osafe",
        // Without safety checks, which fill all new memory with one byte and so hide what reads it unwritten.
        .blaze, .lab, .steady => "-Ofast",
    };
    const tests = what == .@"test" or what == .random;
    const root: S = if (what == .@"test")
        suite(rest)
    else if (tests)
        "-Mroot=src/all_tests.zig"
    else if (what == .blaze)
        "-Mroot=src/main.zig"
    else if (what == .lab)
        "-Mroot=src/lab_main.zig"
    else
        "-Mroot=src/ladder_main.zig";
    // f16c: without it a conversion to f16 calls a routine that returns in ax, and this generator reads xmm0.
    try build.appendSlice(
        d.a,
        &.{
            zig,           if (tests) "test" else "build-exe", "-fno-llvm",
            "-target",     "x86_64-macos",                     "-mcpu=baseline+f16c",
            "-lc",         "--stack",                          "268435456",
            "--cache-dir", ".zig-cache",                       optimise,
            "--dep",       "sources",                          root,
            sources,
        },
    );
    const any = "rust.reuse after any";
    const filters: []const S = if (what == .random)
        &.{any}
    else if (what != .@"test" or rest.len == 1 and r.eql(rest[0], "gate"))
        &.{}
    else
        rest;
    for (filters) |filter| try build.appendSlice(d.a, &.{ "--test-filter", filter });
    if (tests) try build.appendSlice(d.a, &.{ "--test-runner", "test_runner.zig", "--test-no-exec" });
    try build.append(d.a, try d.fmt("-femit-bin={s}", .{program}));
    try d.run(.{ .argv = build.items, .input = true });
    if (stays) {
        const full = if (out_override) |p| p else try d.path(&.{ d.compiler, program });
        try d.say("{s}\n", .{full});
        return .ok;
    }

    var command: std.ArrayList(S) = .empty;
    try command.append(d.a, program);
    switch (what) {
        .blaze, .lab => unreachable,
        .@"test" => for (filters) |filter| try command.append(d.a, try d.fmt("--filter={s}", .{filter})),
        .steady => {
            try command.append(d.a, "--steady");
            try command.appendSlice(d.a, if (rest.len > 0) rest else &.{"src/ladder/steady.rs"});
        },
        .ladder => {
            try command.appendSlice(d.a, rest);
            try scored(d, &command, rest);
        },
        .random => {
            const seed = if (rest.len > 1) fmt.parseUnsigned(u64, rest[1], 10) catch return error.Usage else 1;
            try d.say("{d} edits, seed {d}\n", .{ fuel, seed });
            try d.run(.{
                .argv = &.{ program, "--filter=" ++ any },
                .env = &.{
                    .{ "BLAZE_EDIT_FUEL", try d.fmt("{d}", .{fuel}) },
                    .{ "BLAZE_SEED", try d.fmt("{d}", .{seed}) },
                },
            });
            return .ok;
        },
    }
    try d.run(.{ .argv = command.items, .input = true });
    return .ok;
}

const dir = ".zig-cache/fast";

/// What a killed run left: the name ends in its process.
fn leftovers(d: *Dev) !void {
    var all = try Io.Dir.cwd().openDir(d.io, dir, .{ .iterate = true });
    defer all.close(d.io);
    var it = all.iterate();
    while (try it.next(d.io)) |entry| {
        var parts = mem.splitScalar(u8, entry.name, '.');
        const name = parts.first();
        for ([_]S{ "test", "ladder", "steady", "random" }) |tool| {
            if (r.eql(name, tool)) break;
        } else continue;
        const pid = fmt.parseInt(c.pid_t, parts.next() orelse continue, 10) catch continue;
        const code = c.kill(pid, @fromBackingInt(@intCast(0)));
        if (code != 0 and c.errno(code) == .SRCH) try all.deleteTree(d.io, entry.name);
    }
}

/// Let Zig track transitive imports of the generator, including the Blaze lexer.
fn digests(d: *Dev) !S {
    try d.run(.{ .argv = &.{
        try slot.real(d),      "run",        "-Osafe", "sources.zig",
        "--cache-dir",         ".zig-cache", "--",     "src",
        dir ++ "/sources.zig", "0.0.0-dev",
    } });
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
        if (ownsLedger(arg)) ledger = true;
        if (r.starts(arg, "--jobs=")) jobs = true;
        if (mem.cutPrefix(u8, arg, "--rung=")) |name| rung = name;
    }
    if (!score) return;
    if (!ledger) {
        const mine = try d.fmt("{s}/score.{s}.ledger", .{ dir, rung });
        const shared = try d.path(&.{ d.home, ".blaze", try d.fmt("ladder-300.{s}.ledger", .{rung}) });
        if (!try d.exists(mine) and try d.exists(shared)) try Io.Dir.cwd().copyFile(shared, .cwd(), mine, d.io, .{});
        try command.append(d.a, try d.fmt("--ledger={s}", .{mine}));
    }
    if (!jobs) {
        const load = try d.text(.{ .argv = &.{ "/usr/sbin/sysctl", "-n", "vm.loadavg" } });
        var words = mem.tokenizeAny(u8, load, "{ }");
        const idle = @as(f64, @floatFromInt(try std.Thread.getCpuCount())) - try fmt.parseFloat(
            f64,
            words.next() orelse return error.UnknownLoad,
        );
        try command.append(d.a, try d.fmt("--jobs={d}", .{@as(u32, @intFromFloat(std.math.clamp(idle, 4, 12)))}));
    }
}

fn ownsLedger(arg: S) bool {
    return r.starts(arg, "--ledger=") or r.starts(arg, "--verify-store=");
}

test "fast ladder leaves both verification ledgers to the scorer" {
    try std.testing.expect(ownsLedger("--verify-store=output"));
    try std.testing.expect(ownsLedger("--ledger=result"));
    try std.testing.expect(!ownsLedger("--score"));
}

fn packages(d: *Dev, fuel: u64, first: S, dirs: []const S) !r.Exit {
    const seed = fmt.parseUnsigned(u64, first, 10) catch return error.Usage;
    // These need the optimised ones, which other builds of this checkout replace.
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "ladder-score", "user", "host-scripts" }) });
    const own = try d.fmt("{s}/random.{d}", .{ dir, c.getpid() });
    try Io.Dir.cwd().createDirPath(d.io, own);
    defer d.discard(own);
    for ([_]S{
        "blaze-ladder",      "blaze-user",                  "blaze-host-tool",
        "blaze-host-worker", "libblaze-host-parents.dylib", "libblaze-macro-host.dylib",
    }) |name|
        try Io.Dir.cwd().copyFile(
            try d.path(&.{ "zig-out/bin", name }),
            .cwd(),
            try d.path(&.{ own, name }),
            d.io,
            .{},
        );
    const ladder = try d.path(&.{ own, "blaze-ladder" });
    const user = try d.path(&.{ own, "blaze-user" });
    var exit: r.Exit = .ok;
    for (dirs) |package| {
        // 1: a difference, which stays on disk. All others end the run.
        if (try d.runFor(
            .{ .argv = &.{ ladder, "--edits", user, package, try d.fmt("{d}", .{fuel}), try d.fmt("{d}", .{seed}) } },
            &.{ 0, 1 },
        ) == 1) {
            exit = .fail;
        }
    }
    return exit;
}
