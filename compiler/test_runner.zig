//! Runs the compiled tests in parallel worker processes, longest known test first.
//!
//! The parent hands one test at a time to each worker, so a slow test never holds back a queue
//! of others. A worker that crashes or hangs costs that one test: it is reported by name and
//! the worker is replaced. Tests share no memory across workers, and may not rely on order.
//!
//! Each `--filter=TEXT` that the tests were compiled with must match a named test. Zig always
//! compiles unnamed test blocks, so a misspelled filter would otherwise pass with those alone.
//!
//! Without a filter every test runs but those of `hardware`.
//!
//! BLAZE_TEST_JOBS sets the number of workers (default: one per CPU, at most 12).
//! BLAZE_TEST_LIMIT sets the seconds one test may take (default 120).
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const testing = std.testing;

pub const std_options: std.Options = .{ .logFn = log };

/// They measure or need special instructions. `zig build test-bench` names them, a gate leaves them out.
const hardware = [_][]const u8{ "accel.", "codegen.sfi.", "codegen.neon_kernels." };

const Verdict = enum(u8) { pass = 'p', skip = 's', fail = 'f', leak = 'l', logged = 'e' };
/// Durations from the last run, `<ms> <name>` per line. Losing it only costs scheduling quality.
const times_path = ".zig-cache/blaze-test-times";

pub fn main(init: std.process.Init) !u8 {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    for (args[1..]) |arg| if (std.mem.eql(u8, arg, "--worker")) return work(init);
    var unmatched = false;
    var filtered = false;
    for (args[1..]) |arg| {
        const filter = std.mem.cutPrefix(u8, arg, "--filter=") orelse continue;
        filtered = true;
        for (builtin.test_functions) |t| {
            if (std.mem.find(u8, t.name, ".test.") != null and std.mem.find(u8, t.name, filter) != null) break;
        } else {
            unmatched = true;
            std.debug.print("no test has \"{s}\" in its name; a name is the file's path under src with dots, .test. and the title (src/all_tests.zig must import the file)\n", .{filter});
        }
    }
    return if (unmatched) 1 else supervise(init, filtered);
}

var errors_logged: usize = 0;
/// What a checker under test asks once the test is over. An error fails the test.
pub var after: std.atomic.Value(?*const fn () anyerror!void) = .init(null);

fn log(comptime level: std.log.Level, comptime scope: @EnumLiteral(), comptime format: []const u8, args: anytype) void {
    if (level == .err) errors_logged += 1;
    if (@backingInt(level) <= @backingInt(testing.log_level))
        std.debug.print("[" ++ @tagName(scope) ++ "] (" ++ @tagName(level) ++ "): " ++ format ++ "\n", args);
}

/// Child side: read a test index, run it, answer with one verdict byte.
fn work(init: std.process.Init) !u8 {
    const io = init.io;
    var in_buffer: [64]u8 = undefined;
    var in = Io.File.stdin().readerStreaming(io, &in_buffer);
    while (try in.interface.takeDelimiter('\n')) |line| {
        const index = try std.fmt.parseUnsigned(usize, line, 10);
        const verdict = runOne(init, index);
        try Io.File.stdout().writeStreamingAll(io, &.{@backingInt(verdict)});
    }
    return 0;
}

fn runOne(init: std.process.Init, index: usize) Verdict {
    testing.allocator_instance = .init(std.heap.page_allocator, .{ .canary = 0xc3a701ba, .check_write_after_free = true });
    testing.io_instance = .init(testing.allocator, .{ .argv0 = .init(init.minimal.args), .environ = init.minimal.environ });
    testing.environ = init.minimal.environ;
    testing.log_level = .warn;
    errors_logged = 0;
    var verdict: Verdict = .pass;
    var result = builtin.test_functions[index].func();
    if (after.swap(null, .monotonic)) |check| check() catch |err| if (result) |_| {
        result = err;
    } else |_| {};
    result catch |err| switch (err) {
        error.SkipZigTest => verdict = .skip,
        else => {
            verdict = .fail;
            std.debug.print("{s}: {t}\n", .{ builtin.test_functions[index].name, err });
            if (@errorReturnTrace()) |trace| std.debug.dumpErrorReturnTrace(trace);
        },
    };
    testing.io_instance.deinit();
    const leaked = testing.allocator_instance.deinit() != 0;
    if (verdict == .fail) return verdict;
    if (leaked) return .leak;
    return if (errors_logged != 0) .logged else verdict;
}

const Outcome = union(enum) { not_run, verdict: Verdict, crashed: std.process.Child.Term, timed_out };
const Result = struct { outcome: Outcome = .not_run, ns: u64 = 0 };

const Run = struct {
    io: Io,
    exe: []const u8,
    environ: *const std.process.Environ.Map,
    order: []const u32,
    results: []Result,
    limit: Io.Duration,
    next: std.atomic.Value(usize) = .init(0),

    /// One supervising thread per worker process.
    fn lane(run: *Run) void {
        var child: ?std.process.Child = null;
        while (true) {
            const at = run.next.fetchAdd(1, .monotonic);
            if (at >= run.order.len) break;
            const index = run.order[at];
            // Forked guests inherit the worker's resident pages. Earlier compiler tests
            // can put them over the memory limit before the action under test starts.
            if (builtin.os.tag == .linux and std.mem.find(u8, builtin.test_functions[index].name, ".linux_acts.test.") != null)
                run.retire(&child);
            const start = Io.Clock.awake.now(run.io);
            const outcome = run.one(&child, index) catch |err|
                std.debug.panic("cannot run test workers: {t}", .{err});
            run.results[index] = .{
                .outcome = outcome,
                .ns = @intCast(start.untilNow(run.io, .awake).toNanoseconds()),
            };
        }
        run.retire(&child);
    }

    fn retire(run: *Run, slot: *?std.process.Child) void {
        if (slot.*) |*c| {
            c.stdin.?.close(run.io);
            c.stdin = null;
            _ = c.wait(run.io) catch |err| std.debug.panic("test worker did not exit: {t}", .{err});
            slot.* = null;
        }
    }

    fn one(run: *Run, slot: *?std.process.Child, index: u32) !Outcome {
        if (slot.* == null) slot.* = try std.process.spawn(run.io, .{
            .argv = &.{ run.exe, "--worker" },
            .environ_map = run.environ,
            .stdin = .pipe,
            .stdout = .pipe,
        });
        const child = &slot.*.?;
        var line: [16]u8 = undefined;
        try child.stdin.?.writeStreamingAll(run.io, try std.fmt.bufPrint(&line, "{d}\n", .{index}));

        var answer: [1]u8 = undefined;
        var buffers: [1][]u8 = .{&answer};
        const got = run.io.operateTimeout(.{ .file_read_streaming = .{
            .file = child.stdout.?,
            .data = &buffers,
        } }, .{ .duration = .{ .raw = run.limit, .clock = .awake } }) catch |err| switch (err) {
            error.Timeout => {
                child.kill(run.io);
                slot.* = null;
                return .timed_out;
            },
            else => |e| return e,
        };
        const n = got.file_read_streaming catch |err| switch (err) {
            error.EndOfStream => 0,
            else => |e| return e,
        };
        if (n == 1) return .{ .verdict = std.enums.fromInt(Verdict, answer[0]) orelse return error.TestWroteToStdout };
        const term = try child.wait(run.io);
        slot.* = null;
        return .{ .crashed = term };
    }
};

fn setting(init: std.process.Init, name: []const u8, default: u32) !u32 {
    const text = init.environ_map.get(name) orelse return default;
    const value = std.fmt.parseUnsigned(u32, text, 10) catch 0;
    if (value == 0) {
        std.debug.print("{s} must be a whole number above zero, not \"{s}\"\n", .{ name, text });
        return error.InvalidSetting;
    }
    return value;
}

fn supervise(init: std.process.Init, filtered: bool) !u8 {
    const io = init.io;
    const arena = init.arena.allocator();
    const tests = builtin.test_functions;
    const jobs = @min(tests.len, try setting(init, "BLAZE_TEST_JOBS", @intCast(@min(12, std.Thread.getCpuCount() catch 1))));
    const limit = try setting(init, "BLAZE_TEST_LIMIT", 120);

    const known = try readTimes(io, arena);
    const cost = try arena.alloc(u64, tests.len);
    // A test never timed before goes first: it may be the long one.
    for (tests, cost) |t, *c| c.* = known.get(t.name) orelse std.math.maxInt(u64);
    var chosen: std.ArrayList(u32) = try .initCapacity(arena, tests.len);
    for (tests, 0..) |t, i| {
        const left_out = !filtered and for (hardware) |prefix| {
            if (std.mem.startsWith(u8, t.name, prefix)) break true;
        } else false;
        if (!left_out) chosen.appendAssumeCapacity(@intCast(i));
    }
    const order = chosen.items;
    std.mem.sort(u32, order, cost, struct {
        fn longer(costs: []u64, a: u32, b: u32) bool {
            return costs[a] > costs[b];
        }
    }.longer);

    const results = try arena.alloc(Result, tests.len);
    @memset(results, .{});
    var run: Run = .{
        .io = io,
        .exe = try std.process.executablePathAlloc(io, arena),
        .environ = init.environ_map,
        .order = order,
        .results = results,
        .limit = .fromSeconds(limit),
    };
    const start = Io.Clock.awake.now(io);
    const lanes = try arena.alloc(std.Thread, jobs);
    for (lanes) |*lane| lane.* = try std.Thread.spawn(.{}, Run.lane, .{&run});
    for (lanes) |lane| lane.join();
    const wall: u64 = @intCast(start.untilNow(io, .awake).toNanoseconds());
    try writeTimes(io, arena, known, results);
    return report(results, order, jobs, wall, limit);
}

fn report(results: []const Result, order: []u32, jobs: usize, wall: u64, limit: u32) u8 {
    const tests = builtin.test_functions;
    var passed: usize = 0;
    var skipped: usize = 0;
    var bad: usize = 0;
    var busy: u64 = 0;
    for (order) |i| {
        const t, const r = .{ tests[i], results[i] };
        busy += r.ns;
        const why: []const u8 = switch (r.outcome) {
            .verdict => |v| switch (v) {
                .pass => {
                    passed += 1;
                    continue;
                },
                .skip => {
                    skipped += 1;
                    std.debug.print("SKIP {s}\n", .{t.name});
                    continue;
                },
                .fail => "failed",
                .leak => "leaked memory",
                .logged => "logged an error",
            },
            .not_run => "never ran",
            .timed_out => "timed out",
            .crashed => "crashed",
        };
        bad += 1;
        std.debug.print("FAIL {s}: {s}", .{ t.name, why });
        switch (r.outcome) {
            .crashed => |term| std.debug.print(" ({f})", .{term}),
            .timed_out => std.debug.print(" after {d} s", .{limit}),
            .not_run, .verdict => {},
        }
        std.debug.print("\n", .{});
    }
    std.mem.sort(u32, order, results, struct {
        fn longer(all: []const Result, a: u32, b: u32) bool {
            return all[a].ns > all[b].ns;
        }
    }.longer);
    std.debug.print("{d} passed, {d} skipped, {d} failed of {d} in {d:.1} s ({d} workers, {d:.1} s of tests)\n", .{
        passed, skipped, bad, order.len, seconds(wall), jobs, seconds(busy),
    });
    for (order[0..@min(5, order.len)]) |i| if (results[i].ns > std.time.ns_per_s)
        std.debug.print("  {d:5.1} s  {s}\n", .{ seconds(results[i].ns), tests[i].name });
    return @intFromBool(bad != 0);
}

fn seconds(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / std.time.ns_per_s;
}

const Times = std.StringArrayHashMapUnmanaged(u64);

fn readTimes(io: Io, arena: std.mem.Allocator) !Times {
    var times: Times = .empty;
    const text = Io.Dir.cwd().readFileAlloc(io, times_path, arena, .limited(16 << 20)) catch |err| switch (err) {
        error.FileNotFound => return times,
        else => |e| return e,
    };
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const gap = std.mem.findScalar(u8, line, ' ') orelse continue;
        try times.put(arena, line[gap + 1 ..], std.fmt.parseUnsigned(u64, line[0..gap], 10) catch continue);
    }
    return times;
}

/// Keeps the times of tests that a filter left out of this run.
fn writeTimes(io: Io, arena: std.mem.Allocator, known: Times, results: []const Result) !void {
    var times = known;
    for (builtin.test_functions, results) |t, r| try times.put(arena, t.name, r.ns / std.time.ns_per_ms);
    var text: std.Io.Writer.Allocating = .init(arena);
    for (times.keys(), times.values()) |name, ms| try text.writer.print("{d} {s}\n", .{ ms, name });
    try Io.Dir.cwd().createDirPath(io, std.fs.path.dirname(times_path).?);
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = times_path, .data = text.written() });
}
