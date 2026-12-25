//! Dispatch tests to parallel workers. Report in declaration order.
//! Replace crashed workers. Tests must be independent. Bound variable work with fuel.
//!
//! With `--filter=TEXT` only the named tests with a filter's text in their name run, also when the
//! program was compiled with all of them. Each filter must match one, so a misspelled one fails.
//!
//! Without a filter every test runs but those of `hardware`.
//! --shard=I/N runs one of N disjoint parts of that selection, numbered from 1.
//!
//! BLAZE_TEST_JOBS sets the number of workers (default: one per CPU, at most 12).
//! BLAZE_TEST_TIMES prints elapsed milliseconds for tests taking at least a second.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const testing = std.testing;
const debug = std.debug;
const fmt = std.fmt;
const mem = std.mem;
const process = std.process;

pub const std_options: std.Options = .{ .logFn = log };

/// The random program that a test is at, so that a crash names it.
pub var program: std.atomic.Value(u64) = .init(no_program);
pub const no_program = std.math.maxInt(u64);
pub const panic = debug.FullPanic(struct {
    fn panic(message: []const u8, address: ?usize) noreturn {
        const at = program.load(.monotonic);
        if (at != no_program) debug.print("random program {d}, alone with BLAZE_RANDOM_PROGRAM={d}\n", .{ at, at });
        debug.defaultPanic(message, address);
    }
}.panic);

/// They measure or need special instructions. `zig build test-bench` names them, a gate leaves them out.
const hardware = [_][]const u8{ "accel.", "codegen.sfi." };

const Verdict = enum(u8) { pass = 'p', skip = 's', fail = 'f', leak = 'l', logged = 'e' };

pub fn main(init: process.Init) !u8 {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    for (args[1..]) |arg| if (mem.eql(u8, arg, "--worker")) return work(init);
    // A test that needs another process of this program is one that asks for this.
    for (args[1..]) |arg| {
        if (mem.cutPrefix(u8, arg, "--one=")) |name| {
            for (builtin.test_functions, 0..) |t, i| {
                if (mem.endsWith(u8, t.name, name)) return @intFromBool(runOne(init, i) != .pass);
            }
            return 2;
        }
    }
    for (args[1..]) |arg| {
        if (mem.eql(u8, arg, "--filter") or mem.eql(u8, arg, "--one")) {
            debug.print(
                "write it in one word: --filter=PART runs the tests with PART in their name, --one=NAME runs one\n",
                .{},
            );
            return 2;
        }
    }
    var unmatched = false;
    var shard: ?Shard = null;
    var filters: std.ArrayList([]const u8) = .empty;
    for (args[1..]) |arg| {
        if (mem.cutPrefix(u8, arg, "--shard=")) |part| {
            if (shard != null) return error.DuplicateShard;
            shard = try Shard.parse(part);
            continue;
        }
        const filter = mem.cutPrefix(u8, arg, "--filter=") orelse continue;
        try filters.append(init.arena.allocator(), filter);
        for (builtin.test_functions) |t| {
            if (matches(t.name, filter)) break;
        } else {
            unmatched = true;
            debug.print(
                "no test has \"{s}\" in its name; a name is the file's path under src with dots, .test. and the title (src/all_tests.zig must import the file)\n",
                .{filter},
            );
        }
    }
    return if (unmatched) 1 else supervise(init, filters.items, shard);
}

const Shard = struct {
    number: u32,
    count: u32,

    fn parse(text: []const u8) error{InvalidShard}!Shard {
        const part, const total = mem.cut(u8, text, "/") orelse return error.InvalidShard;
        const number = fmt.parseUnsigned(u32, part, 10) catch return error.InvalidShard;
        const count = fmt.parseUnsigned(u32, total, 10) catch return error.InvalidShard;
        if (number == 0 or number > count) return error.InvalidShard;
        return .{ .number = number, .count = count };
    }

    // Of salts 0 through 64, this minimized the worst relative worker-time gap
    // on six main runs. Replay on the next run (51682448639) improved all three
    // Mac and Linux pairs. Only tests taking at least a second have TIME rows.
    // Keep it fixed across runners and independent of the random test seed.
    const partition_salt: u64 = 13;

    // Each runner compiles for its own CPU. Declaration order can differ between builds.
    fn owns(shard: Shard, name: []const u8) bool {
        debug.assert(shard.number != 0);
        debug.assert(shard.number <= shard.count);
        return std.hash.Wyhash.hash(partition_salt, name) % shard.count == shard.number - 1;
    }
};

test "shards partition the selected names regardless of discovery order" {
    for ([_][]const u8{ "", "1", "0/2", "1/0", "3/2", "1/2/3", "1/-1" }) |bad|
        try testing.expectError(error.InvalidShard, Shard.parse(bad));
    const parts = [_]Shard{ try .parse("3/3"), try .parse("1/3"), try .parse("2/3") };
    const first = try Shard.parse("1/2");
    const second = try Shard.parse("2/2");
    var sizes: [parts.len]u32 = @splat(0);
    for (0..100) |i| {
        var buf: [32]u8 = undefined;
        const name = try fmt.bufPrint(&buf, "module.test.case {d}", .{i});
        var owners: u32 = 0;
        for (parts, &sizes) |part, *size| {
            if (part.owns(name)) {
                owners += 1;
                size.* += 1;
            }
        }
        try testing.expectEqual(1, owners);
        try testing.expect(first.owns(name) != second.owns(name));
        try testing.expect((try Shard.parse("1/1")).owns(name));
    }
    for (sizes) |size| try testing.expect(size > 0);
}

fn matches(name: []const u8, filter: []const u8) bool {
    return mem.find(u8, name, ".test.") != null and mem.find(u8, name, filter) != null;
}

var errors_logged: usize = 0;
/// What a checker under test asks once the test is over. An error fails the test.
pub var after: std.atomic.Value(?*const fn () anyerror!void) = .init(null);

fn log(comptime level: std.log.Level, comptime scope: @EnumLiteral(), comptime format: []const u8, args: anytype) void {
    if (level == .err) errors_logged += 1;
    if (@backingInt(level) <= @backingInt(testing.log_level))
        debug.print("[" ++ @tagName(scope) ++ "] (" ++ @tagName(level) ++ "): " ++ format ++ "\n", args);
}

/// Child side: read a test index, run it, answer with one verdict byte.
fn work(init: process.Init) !u8 {
    const io = init.io;
    var in_buffer: [64]u8 = undefined;
    var in = Io.File.stdin().readerStreaming(io, &in_buffer);
    while (try in.interface.takeDelimiter('\n')) |line| {
        const index = try fmt.parseUnsigned(usize, line, 10);
        const verdict = runOne(init, index);
        try Io.File.stdout().writeStreamingAll(io, &.{@backingInt(verdict)});
    }
    return 0;
}

fn runOne(init: process.Init, index: usize) Verdict {
    var options: std.heap.SafeAllocator.Options = .{ .canary = 0xc3a701ba, .check_write_after_free = true };
    // Keep all checks. Capture the history of each allocation only on local runs.
    if (init.environ_map.get("GITHUB_ACTIONS") != null) options.stack_trace_frames = 0;
    testing.allocator_instance = .init(std.heap.page_allocator, options);
    testing.io_instance = .init(testing.allocator, .{
        .argv0 = .init(init.minimal.args),
        .environ = init.minimal.environ,
    });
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
            debug.print("{s}: {t}\n", .{ builtin.test_functions[index].name, err });
            if (@errorReturnTrace()) |trace| debug.dumpErrorReturnTrace(trace);
        },
    };
    testing.io_instance.deinit();
    const leaked = testing.allocator_instance.deinit() != 0;
    if (verdict == .fail) return verdict;
    if (leaked) return .leak;
    return if (errors_logged != 0) .logged else verdict;
}

const Outcome = union(enum) { not_run, verdict: Verdict, crashed: process.Child.Term };

const Run = struct {
    io: Io,
    exe: []const u8,
    environ: *const process.Environ.Map,
    order: []const u32,
    results: []Outcome,
    times: bool,
    next: std.atomic.Value(usize) = .init(0),

    /// One supervising thread per worker process.
    fn lane(run: *Run) void {
        var child: ?process.Child = null;
        while (true) {
            const at = run.next.fetchAdd(1, .monotonic);
            if (at >= run.order.len) break;
            const index = run.order[at];
            const start = if (run.times) Io.Clock.awake.now(run.io) else null;
            // Forked guests inherit the worker's resident pages. Earlier compiler tests
            // can put them over the memory limit before the action under test starts.
            if (builtin.os.tag == .linux and
                mem.find(u8, builtin.test_functions[index].name, ".linux_acts.test.") != null)
                run.retire(&child);
            run.results[index] = run.one(&child, index) catch |err|
                debug.panic("cannot run test workers: {t}", .{err});
            if (start) |then| {
                const ms = then.durationTo(Io.Clock.awake.now(run.io)).toMilliseconds();
                if (ms >= 1000) debug.print("TIME {d} ms {s}\n", .{ ms, builtin.test_functions[index].name });
            }
        }
        run.retire(&child);
    }

    fn retire(run: *Run, slot: *?process.Child) void {
        if (slot.*) |*c| {
            c.stdin.?.close(run.io);
            c.stdin = null;
            _ = c.wait(run.io) catch |err| debug.panic("test worker did not exit: {t}", .{err});
            slot.* = null;
        }
    }

    fn one(run: *Run, slot: *?process.Child, index: u32) !Outcome {
        if (slot.* == null) slot.* = try process.spawn(run.io, .{
            .argv = &.{ run.exe, "--worker" },
            .environ_map = run.environ,
            .stdin = .pipe,
            .stdout = .pipe,
        });
        const child = &slot.*.?;
        var line: [16]u8 = undefined;
        try child.stdin.?.writeStreamingAll(run.io, try fmt.bufPrint(&line, "{d}\n", .{index}));

        var answer: [1]u8 = undefined;
        const n = child.stdout.?.readStreaming(run.io, &.{&answer}) catch |err| switch (err) {
            error.EndOfStream => 0,
            else => |e| return e,
        };
        if (n == 1) return .{ .verdict = std.enums.fromInt(Verdict, answer[0]) orelse return error.TestWroteToStdout };
        const term = try child.wait(run.io);
        slot.* = null;
        return .{ .crashed = term };
    }
};

fn setting(init: process.Init, name: []const u8, default: u32) !u32 {
    const text = init.environ_map.get(name) orelse return default;
    const value = fmt.parseUnsigned(u32, text, 10) catch 0;
    if (value == 0) {
        debug.print("{s} must be a whole number above zero, not \"{s}\"\n", .{ name, text });
        return error.InvalidSetting;
    }
    return value;
}

fn supervise(init: process.Init, filters: []const []const u8, shard: ?Shard) !u8 {
    const io = init.io;
    const arena = init.arena.allocator();
    const tests = builtin.test_functions;
    const jobs = @min(
        tests.len,
        try setting(init, "BLAZE_TEST_JOBS", @intCast(@min(12, std.Thread.getCpuCount() catch 1))),
    );
    var chosen: std.ArrayList(u32) = try .initCapacity(arena, tests.len);
    var total: usize = 0;
    for (tests, 0..) |t, i| {
        const wanted = if (filters.len != 0) for (filters) |filter| {
            if (matches(t.name, filter)) break true;
        } else false else for (hardware) |prefix| {
            if (mem.startsWith(u8, t.name, prefix)) break false;
        } else true;
        if (!wanted) continue;
        total += 1;
        if (shard) |part| if (!part.owns(t.name)) continue;
        chosen.appendAssumeCapacity(@intCast(i));
    }
    if (shard) |part| {
        debug.print("shard {d}/{d}: {d} of {d} tests\n", .{ part.number, part.count, chosen.items.len, total });
        if (chosen.items.len == 0) return error.EmptyShard;
    }
    const order = chosen.items;
    const results = try arena.alloc(Outcome, tests.len);
    @memset(results, .not_run);
    var run: Run = .{
        .io = io,
        .exe = try process.executablePathAlloc(io, arena),
        .environ = init.environ_map,
        .order = order,
        .results = results,
        .times = init.environ_map.get("BLAZE_TEST_TIMES") != null,
    };
    const lanes = try arena.alloc(std.Thread, jobs);
    for (lanes) |*lane| lane.* = try std.Thread.spawn(.{}, Run.lane, .{&run});
    for (lanes) |lane| lane.join();
    return report(results, order);
}

fn report(results: []const Outcome, order: []const u32) u8 {
    const tests = builtin.test_functions;
    var passed: usize = 0;
    var skipped: usize = 0;
    var bad: usize = 0;
    for (order) |i| {
        const t, const r = .{ tests[i], results[i] };
        const why: []const u8 = switch (r) {
            .verdict => |v| switch (v) {
                .pass => {
                    passed += 1;
                    continue;
                },
                .skip => {
                    skipped += 1;
                    debug.print("SKIP {s}\n", .{t.name});
                    continue;
                },
                .fail => "failed",
                .leak => "leaked memory",
                .logged => "logged an error",
            },
            .not_run => "never ran",
            .crashed => "crashed",
        };
        bad += 1;
        debug.print("FAIL {s}: {s}", .{ t.name, why });
        switch (r) {
            .crashed => |term| debug.print(" ({f})", .{term}),
            .not_run, .verdict => {},
        }
        debug.print("\n", .{});
    }
    debug.print("{d} passed, {d} skipped, {d} failed of {d}\n", .{ passed, skipped, bad, order.len });
    return @intFromBool(bad != 0);
}

/// Match Zig's corpus replay. Coverage collection uses Zig's own runner.
pub fn fuzz(
    context: anytype,
    comptime one: fn (@TypeOf(context), *testing.Smith) anyerror!void,
    options: testing.FuzzInputOptions,
) !void {
    for (options.corpus) |input| {
        var smith: testing.Smith = .{ .in = input };
        try one(context, &smith);
    }
    var empty: testing.Smith = .{ .in = "" };
    try one(context, &empty);
}
