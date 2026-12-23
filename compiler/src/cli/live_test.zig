//! Child commands for test-live-host. Every cell runs under the real sandbox.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const S = []const u8;
const expect = std.testing.expect;
const equal = std.testing.expectEqualStrings;

pub fn exercise(init: std.process.Init, blaze: S) !void {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return;
    const a = init.arena.allocator();
    const io = init.io;
    var env = try init.environ_map.clone(a);
    const home = try @import("../project/confined.zig").scratch(a, io, &env);
    defer Io.Dir.cwd().deleteTree(io, home) catch |err| std.debug.print("could not remove {s} ({t})\n", .{ home, err });
    const dir = try Io.Dir.openDirAbsolute(io, home, .{});
    defer dir.close(io);
    try dir.createDirPath(io, ".blaze");
    try dir.symLink(io, try std.fs.path.join(a, &.{ env.get("HOME") orelse return error.MissingHome, ".blaze/library" }), ".blaze/library", .{ .is_directory = true });
    try env.put("HOME", home);
    try dir.createDirPath(io, "work");
    const work = try dir.realPathFileAlloc(io, "work", a);
    const test_case: Case = .{ .a = a, .io = io, .env = &env, .blaze = blaze, .work = work };
    try test_case.repl();
    try test_case.named(dir);
}

const Case = struct {
    a: std.mem.Allocator,
    io: Io,
    env: *const std.process.Environ.Map,
    blaze: S,
    work: S,

    fn repl(c: Case) !void {
        var child = try std.process.spawn(c.io, .{
            .argv = &.{ c.blaze, "repl", "--json", "--limit", "1" },
            .environ_map = c.env,
            .cwd = .{ .path = c.work },
            .stdin = .pipe,
            .stdout = .pipe,
        });
        defer child.kill(c.io);
        var buffer: [64 << 10]u8 = undefined;
        var reader = child.stdout.?.readerStreaming(c.io, &buffer);
        const Step = struct { text: S, output: ?S = null, failure: ?S = null };
        const steps = [_]Step{
            .{ .text = "let mut v = vec![10]" },
            .{ .text = "v.push(20); v.len()", .output = "2\n" },
            .{ .text = "v[0] = 99; panic!(\"abort\");", .failure = "panic" },
            .{ .text = "v[0] + r2 as i32", .output = "12\n" },
            .{ .text = "v[0] = 50; v[0]", .output = "50\n" },
            .{ .text = "undo()" },
            .{ .text = "v[0]", .output = "10\n" },
            .{ .text = "v[0] = 30; while std::hint::black_box(true) {}", .failure = "limit" },
            .{ .text = "v[0]", .output = "10\n" },
            .{ .text = "fn f() -> i32 { 1 }" },
            .{ .text = "f()", .output = "1\n" },
            .{ .text = "fn f() -> i32 { 2 }" },
            .{ .text = "f()", .output = "2\n" },
        };
        for (steps) |step| {
            try child.stdin.?.writeStreamingAll(c.io, try std.mem.concat(c.a, u8, &.{ step.text, "\n" }));
            const line = try reader.interface.takeDelimiter('\n') orelse return error.MissingCellReply;
            errdefer std.debug.print("{s}\n{s}\n", .{ step.text, line });
            const answer = try std.json.parseFromSliceLeaky(struct { status: u8, output: S, diagnostics: S }, c.a, line, .{ .ignore_unknown_fields = true });
            if (step.failure) |why| {
                try expect(answer.status != 0);
                try expect(std.mem.find(u8, answer.diagnostics, why) != null);
            } else {
                try expect(answer.status == 0);
                if (step.output) |output| try equal(output, answer.output);
            }
        }
        child.stdin.?.close(c.io);
        child.stdin = null;
        try expect((try child.wait(c.io)).success());
    }

    fn eval(c: Case, name: S, text: S, expected: S) !void {
        const result = try std.process.run(c.a, c.io, .{
            .argv = &.{ c.blaze, "eval", "--session", name, "--grant", "fs=ro:input", text },
            .environ_map = c.env,
            .cwd = .{ .path = c.work },
            .stdout_limit = .limited(64 << 10),
            .stderr_limit = .limited(64 << 10),
        });
        errdefer std.debug.print("{s}: {s}\n{s}{s}\n", .{ name, text, result.stdout, result.stderr });
        try expect(result.term.success());
        try equal(expected, result.stdout);
    }

    fn stop(c: Case, home: Io.Dir, name: S) !void {
        const dir = try home.openDir(c.io, try std.fmt.allocPrint(c.a, ".blaze/repl/{x}", .{name}), .{});
        defer dir.close(c.io);
        try @import("live_server.zig").stop(c.a, c.io, dir);
    }

    fn named(c: Case, home: Io.Dir) !void {
        // Replaying the first binding would read the second file contents.
        const bind = "let saved = std::fs::read_to_string(\"input\").unwrap()";
        try home.writeFile(c.io, .{ .sub_path = "work/input", .data = "abc" });
        errdefer c.stop(home, "one") catch |err| std.debug.print("stop one ({t})\n", .{err});
        try c.eval("one", bind, "");
        try home.writeFile(c.io, .{ .sub_path = "work/input", .data = "abcde" });
        {
            errdefer c.stop(home, "two") catch |err| std.debug.print("stop two ({t})\n", .{err});
            try c.eval("two", bind, "");
            try c.eval("one", "saved.len()", "3\n");
            try c.eval("two", "saved.len()", "5\n");
        }
        try c.stop(home, "two");
        try c.stop(home, "one");
    }
};
