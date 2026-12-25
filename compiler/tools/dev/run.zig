//! The one place that starts a process, waits for it and reads how it ended, and that prints.
//! Every way to wait gives an error for an exit code other than 0, and Zig compiles neither `f();` nor `_ = f();` for
//! a function that can fail: a caller handles the failure or passes it on.
const std = @import("std");
const builtin = @import("builtin");
const S = []const u8;
const Io = std.Io;
const fs = std.fs;
const mem = std.mem;
const process = std.process;
const testing = std.testing;

/// How a command ended when it has said why itself. `fail`: the answer to what was asked is no. A step that broke is an
/// error; `error.Usage` prints the usage and `error.Refused` is for what has been said already, and both exit 2.
pub const Exit = enum(u8) { ok = 0, fail = 1, usage = 2, running = 3 };

pub const Step = struct {
    argv: []const S,
    /// Relative to the current directory.
    cwd: ?S = null,
    env: []const [2]S = &.{},
    /// Both streams in order, or just stderr when the answer goes elsewhere. Null inherits.
    log: ?S = null,
    /// Capture stdout verbatim in a separate file when it is the result of the step.
    answer: ?S = null,
    /// Of the log, printed when it fails.
    tail: usize = 0,
    /// Says nothing when it fails, for a caller that says it better.
    quiet: bool = false,
    /// Its input. False: nothing.
    input: bool = false,
    /// A file that is its input.
    reads: ?S = null,
};

comptime {
    // The rule above holds only as long as these are error unions.
    for (.{ Dev.run, Dev.runFor, Dev.text, Dev.finish }) |f| {
        const result = @typeInfo(@typeInfo(@TypeOf(f)).@"fn".return_type.?);
        if (result != .error_union) @compileError("a caller could ignore how a process ended");
    }
}

pub const Said = union(enum) {
    /// Its output.
    ok: S,
    /// What it said on the other one.
    refused: S,
};

pub const Running = struct {
    child: process.Child,
    step: Step,
};

pub const Dev = struct {
    a: mem.Allocator,
    io: Io,
    env: *process.Environ.Map,
    /// The checkout, absolute.
    root: S,
    /// Its compiler/.
    compiler: S,
    home: S,
    /// Started and not waited for.
    running: usize = 0,
    /// Of the last step that failed.
    code: u8 = 0,

    pub fn init(from: process.Init, given: ?S) !Dev {
        const a = from.arena.allocator();
        const cwd = Io.Dir.cwd();
        // It stands in ROOT/compiler/tools/bin.
        const root = try cwd.realPathFileAlloc(
            from.io,
            given orelse try fs.path.join(a, &.{ try process.executableDirPathAlloc(from.io, a), "..", "..", ".." }),
            a,
        );
        const home = from.environ_map.get("HOME") orelse from.environ_map.get("USERPROFILE") orelse return error.NoHome;
        const compiler = try fs.path.join(a, &.{ root, "compiler" });
        cwd.access(from.io, try fs.path.join(a, &.{ compiler, "build.zig" }), .{}) catch return error.NotInACheckout;
        const programs = try mem.join(
            a,
            &.{fs.path.delimiter},
            &.{
                try fs.path.join(a, &.{ compiler, "tools", "bin" }),
                try fs.path.join(a, &.{ home, ".local", "zig" }),
                from.environ_map.get("PATH") orelse "",
            },
        );
        try from.environ_map.put("PATH", programs);
        return .{ .a = a, .io = from.io, .env = from.environ_map, .root = root, .compiler = compiler, .home = home };
    }

    /// The exit code of `dev`, and for a failure that nobody has explained, its last line.
    pub fn end(d: *Dev, name: S, result: anyerror!Exit) !u8 {
        const code: u8 = if (result) |exit| @backingInt(exit) else |err| switch (err) {
            error.StepFailed => d.code,
            error.Usage, error.Refused => 2,
            else => code: {
                try d.note("dev {s}: {t}\n", .{ name, err });
                break :code 1;
            },
        };
        if (d.running != 0 and code == 0) {
            try d.note("dev {s}: FAIL: it left {d} processes without waiting for them\n", .{ name, d.running });
            return 1;
        }
        if (result) |_| {} else |err| if (err != error.Usage and !mem.eql(u8, name, "zig")) {
            try d.note("dev {s}: FAIL, exit {d}\n", .{ name, code });
        }
        return code;
    }

    /// The program itself, to run another command as a process.
    pub fn self(d: *Dev, args: []const S) ![]const S {
        const program = if (builtin.os.tag == .windows) "dev.exe" else "dev";
        return mem.concat(d.a, S, &.{ &.{try d.path(&.{ d.compiler, "tools", "bin", program })}, args });
    }

    pub fn start(d: *Dev, step: Step) !Running {
        var env = try d.env.clone(d.a);
        for (step.env) |pair| try env.put(pair[0], pair[1]);
        var file: ?Io.File = null;
        defer if (file) |f| f.close(d.io);
        if (step.log) |log| file = try Io.Dir.cwd().createFile(d.io, log, .{});
        const answer = if (step.answer) |name| try Io.Dir.cwd().createFile(d.io, name, .{}) else null;
        defer if (answer) |f| f.close(d.io);
        const in: ?Io.File = if (step.reads) |name| try Io.Dir.cwd().openFile(d.io, name, .{}) else null;
        defer if (in) |f| f.close(d.io);
        const out: process.SpawnOptions.StdIo = if (file) |f| .{ .file = f } else .inherit;
        const child = process.spawn(d.io, .{
            .argv = step.argv,
            .cwd = if (step.cwd) |c| .{ .path = c } else .inherit,
            .environ_map = &env,
            .stdin = if (in) |f| .{ .file = f } else if (step.input) .inherit else .ignore,
            .stdout = if (answer) |f| .{ .file = f } else out,
            .stderr = out,
        }) catch |err| {
            try d.note("dev: cannot start `{s}`: {t}\n", .{ step.argv[0], err });
            d.code = 127;
            return error.StepFailed;
        };
        d.running += 1;
        return .{ .child = child, .step = step };
    }

    pub fn finish(d: *Dev, running: *Running) !void {
        const code = try d.waited(running);
        if (code != 0) return d.failed(running.step, code);
    }

    pub fn run(d: *Dev, step: Step) !void {
        var running = try d.start(step);
        try d.finish(&running);
    }

    /// Runs them all at once. Which of them passed; each other has said so.
    pub fn each(d: *Dev, steps: []const Step) ![]const bool {
        const running = try d.a.alloc(?Running, steps.len);
        const passed = try d.a.alloc(bool, steps.len);
        for (running, steps) |*one, step| {
            one.* = d.start(step) catch |err| if (err == error.StepFailed) null else return err;
        }
        for (running, passed) |*one, *ok| {
            ok.* = one.* != null;
            if (one.*) |*started| d.finish(started) catch |err| if (err == error.StepFailed) {
                ok.* = false;
            } else return err;
        }
        return passed;
    }

    /// For a program whose exit code is an answer: one of `codes`. Any other is a failure.
    pub fn runFor(d: *Dev, step: Step, comptime codes: []const u8) !u8 {
        var running = try d.start(step);
        const code = try d.waited(&running);
        if (mem.findScalar(u8, codes, code) == null) return d.failed(step, code);
        return code;
    }

    /// What it prints on its output, without the last line end.
    pub fn text(d: *Dev, step: Step) !S {
        return (try d.textFor(step, &.{0}))[1];
    }

    /// Its exit code, one of `codes`, and what it prints on its output, without the last line end.
    pub fn textFor(d: *Dev, step: Step, comptime codes: []const u8) !struct { u8, S } {
        var env = try d.env.clone(d.a);
        for (step.env) |pair| try env.put(pair[0], pair[1]);
        const got = process.run(d.a, d.io, .{
            .argv = step.argv,
            .cwd = if (step.cwd) |c| .{ .path = c } else .inherit,
            .environ_map = &env,
        }) catch |err| {
            try d.note("dev: cannot run `{s}`: {t}\n", .{ step.argv[0], err });
            d.code = 127;
            return error.StepFailed;
        };
        const code = exitCode(got.term);
        if (mem.findScalar(u8, codes, code) == null) {
            try d.note("{s}", .{got.stderr});
            return d.failed(step, code);
        }
        return .{ code, mem.trimEnd(u8, got.stdout, "\r\n") };
    }

    /// For a program whose refusal is an answer: whoever asks gets that or the output, never one for the other.
    /// Threads may call it.
    pub fn ask(d: *Dev, step: Step) !Said {
        const got = try process.run(d.a, d.io, .{
            .argv = step.argv,
            .cwd = if (step.cwd) |c| .{ .path = c } else .inherit,
            .environ_map = d.env,
        });
        return switch (got.term) {
            .exited => |code| if (code == 0) .{ .ok = got.stdout } else .{ .refused = got.stderr },
            .signal, .stopped, .unknown => error.ProgramCrashed,
        };
    }

    /// Ends `dev` with the exit code of this program, which takes its place where the system can do that.
    pub fn become(d: *Dev, argv: []const S) !Exit {
        if (process.can_replace) return process.replace(d.io, .{ .argv = argv, .environ_map = d.env });
        return d.passOn(.{ .argv = argv, .input = true });
    }

    /// Runs it and ends `dev` with its exit code. No message: the program has printed its own.
    pub fn passOn(d: *Dev, step: Step) !Exit {
        var running = try d.start(step);
        process.exit(try d.waited(&running));
    }

    fn waited(d: *Dev, running: *Running) !u8 {
        const term = try running.child.wait(d.io);
        d.running -= 1;
        return exitCode(term);
    }

    fn failed(d: *Dev, step: Step, code: u8) error{ StepFailed, OutOfMemory, WriteFailed } {
        d.code = if (code == 0) 1 else code;
        if (step.quiet) return error.StepFailed;
        if (step.log) |log| {
            if (step.tail > 0) {
                const printed = d.read(log) catch "";
                d.note("{s}\n", .{tail(printed, step.tail)}) catch |err| return err;
            }
        }
        const command = try mem.join(d.a, " ", step.argv[0..@min(step.argv.len, 6)]);
        d.note("dev: exit {d}: {s}{s}{s}\n", .{
            code,                                    command,
            if (step.log == null) "" else "; log: ", step.log orelse "",
        }) catch |err| return err;
        return error.StepFailed;
    }

    pub fn say(d: *Dev, comptime format: S, args: anytype) error{WriteFailed}!void {
        return d.print(.stdout(), format, args);
    }

    pub fn note(d: *Dev, comptime format: S, args: anytype) error{WriteFailed}!void {
        return d.print(.stderr(), format, args);
    }

    fn print(d: *Dev, to: Io.File, comptime format: S, args: anytype) error{WriteFailed}!void {
        var buffer: [4096]u8 = undefined;
        var w = to.writerStreaming(d.io, &buffer);
        try w.interface.print(format, args);
        try w.interface.flush();
    }

    pub fn fmt(d: *Dev, comptime format: S, args: anytype) !S {
        return std.fmt.allocPrint(d.a, format, args);
    }

    pub fn path(d: *Dev, parts: []const S) !S {
        return fs.path.join(d.a, parts);
    }

    /// The digest that names the patched Rust library which this compiler builds.
    pub fn libraryDigest(d: *Dev) !S {
        const pins = try d.path(&.{ d.compiler, "src", "store", "pins.zig" });
        return between(try d.read(pins), "library_digest = \"", "\"") orelse {
            try d.note("{s} names no library\n", .{pins});
            return error.Refused;
        };
    }

    pub fn read(d: *Dev, name: S) !S {
        return Io.Dir.cwd().readFileAlloc(d.io, name, d.a, .unlimited);
    }

    pub fn write(d: *Dev, name: S, data: S) !void {
        return Io.Dir.cwd().writeFile(d.io, .{ .sub_path = name, .data = data });
    }

    pub fn exists(d: *Dev, name: S) !bool {
        Io.Dir.cwd().access(d.io, name, .{}) catch |err| switch (err) {
            error.FileNotFound => return false,
            else => return err,
        };
        return true;
    }

    /// Absolute, of something that exists.
    pub fn real(d: *Dev, name: S) !S {
        return Io.Dir.cwd().realPathFileAlloc(d.io, name, d.a);
    }

    /// Makes the directory and its parents. Absolute.
    pub fn makeDir(d: *Dev, name: S) !S {
        try Io.Dir.cwd().createDirPath(d.io, name);
        return d.real(name);
    }

    /// Deletes it with all that it holds, if it is there.
    pub fn remove(d: *Dev, name: S) !void {
        return Io.Dir.cwd().deleteTree(d.io, name);
    }

    /// With its permissions.
    pub fn copy(d: *Dev, from: S, to: S) !void {
        const cwd = Io.Dir.cwd();
        return cwd.copyFile(from, cwd, to, d.io, .{});
    }

    /// For `defer`: a leftover costs disk and no answer.
    pub fn discard(d: *Dev, name: S) void {
        d.remove(name) catch |err| std.log.warn("{s} stays: {t}", .{ name, err });
    }

    /// A new empty directory, for the caller to delete. Absolute, without links.
    pub fn scratch(d: *Dev) !S {
        var random: [8]u8 = undefined;
        d.io.random(&random);
        const base = d.env.get("TMPDIR") orelse d.env.get("TEMP") orelse "/tmp";
        return d.makeDir(try d.path(&.{ base, try d.fmt("blaze-dev-{x}", .{&random}) }));
    }

    pub fn number(d: *Dev, name: S) !?usize {
        const value = d.env.get(name) orelse return null;
        if (value.len == 0) return null;
        return std.fmt.parseInt(usize, value, 10) catch {
            try d.note("dev: {s} is not a number: {s}\n", .{ name, value });
            return error.Refused;
        };
    }

    pub fn isSet(d: *Dev, name: S) bool {
        const value = d.env.get(name) orelse return false;
        return value.len > 0;
    }

    pub fn now(d: *Dev) Io.Timestamp {
        return .now(d.io, .real);
    }

    pub fn sleep(d: *Dev, seconds: i64) !void {
        return Io.sleep(d.io, .fromSeconds(seconds), .awake);
    }
};

/// As a shell gives it: a signal is 128 and its number.
fn exitCode(term: process.Child.Term) u8 {
    return switch (term) {
        .exited => |code| code,
        .signal, .stopped => |signal| if (@typeInfo(@TypeOf(signal)) == .@"enum")
            @truncate(128 +% @as(u32, @intCast(@backingInt(signal))))
        else
            255,
        .unknown => 255,
    };
}

pub fn tail(text: S, count: usize) S {
    const end = mem.trimEnd(u8, text, "\r\n");
    var from = end.len;
    for (0..count) |_| from = mem.findScalarLast(u8, end[0..from], '\n') orelse return end;
    return end[from + 1 ..];
}

pub fn lines(text: S) mem.SplitIterator(u8, .scalar) {
    return mem.splitScalar(u8, mem.trimEnd(u8, text, "\r\n"), '\n');
}

/// What stands between the first `before` and the next `after`.
pub fn between(text: S, before: S, after: S) ?S {
    const from = (mem.find(u8, text, before) orelse return null) + before.len;
    const to = mem.findPos(u8, text, from, after) orelse return null;
    return text[from..to];
}

pub fn eql(a: S, b: S) bool {
    return mem.eql(u8, a, b);
}

pub fn starts(text: S, prefix: S) bool {
    return mem.startsWith(u8, text, prefix);
}

pub fn has(text: S, part: S) bool {
    return mem.find(u8, text, part) != null;
}

/// Those of `all` that are not in `known`.
pub fn without(a: mem.Allocator, all: []const S, known: []const S) ![]S {
    var left: std.ArrayList(S) = .empty;
    for (all) |item| {
        for (known) |same| {
            if (eql(item, same)) break;
        } else try left.append(a, item);
    }
    return left.items;
}

/// Sorted, each once.
pub fn sorted(items: []S) []S {
    mem.sort(S, items, {}, struct {
        fn less(_: void, x: S, y: S) bool {
            return mem.lessThan(u8, x, y);
        }
    }.less);
    var n: usize = 0;
    for (items) |item| {
        if (n == 0 or !eql(items[n - 1], item)) {
            items[n] = item;
            n += 1;
        }
    }
    return items[0..n];
}

test "the last lines of a text" {
    try testing.expectEqualStrings("b\nc", tail("a\nb\nc\n", 2));
    try testing.expectEqualStrings("a\nb", tail("a\nb\n", 9));
    try testing.expectEqualStrings("a", tail("a", 1));
    try testing.expectEqualStrings("", tail("", 3));
}

pub fn testSummary(log: S) !S {
    var it = lines(log);
    while (it.next()) |line| if (has(line, " passed, ")) return line;
    return error.NoTestsRan;
}

test "test reports require a completed test run" {
    try testing.expectEqualStrings("8 passed, 0 failed", try testSummary("noise\n8 passed, 0 failed\n"));
    try testing.expectError(error.NoTestsRan, testSummary("compiling"));
}

test "a separate answer keeps all bytes, diagnostics and exit status" {
    if (builtin.os.tag != .macos and builtin.os.tag != .linux) return error.SkipZigTest;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env: process.Environ.Map = .init(a);
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var d: Dev = .{ .a = a, .io = io, .env = &env, .root = root, .compiler = "", .home = "" };
    const answer = try d.path(&.{ root, "answer" });
    const log = try d.path(&.{ root, "log" });
    const input = try d.path(&.{ root, "in" });
    const bytes = "x\x00y\n\n";
    try d.write(input, bytes);
    var step: Step = .{
        .cwd = root,
        .argv = &.{ "/bin/cat", "in", "missing" },
        .answer = answer,
        .log = log,
        .quiet = true,
    };
    try testing.expectEqual(1, try d.runFor(step, &.{ 0, 1 }));
    try testing.expectEqualStrings(bytes, try d.read(answer));
    try testing.expect(has(try d.read(log), "missing"));
    try d.write(input, "z");
    try testing.expectError(error.StepFailed, d.run(step));
    try testing.expectEqual(1, d.code);
    try testing.expectEqualStrings("z", try d.read(answer));
    step.answer = null;
    try testing.expectEqual(1, try d.runFor(step, &.{ 0, 1 }));
    const merged = try d.read(log);
    try testing.expect(starts(merged, "z") and has(merged, "missing"));
}
