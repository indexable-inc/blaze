//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const repl = @import("repl_cmd.zig");
const engine = @import("cell.zig");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");

const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const usage = "blaze eval [--skip N] " ++ repl.flag_usage ++ " EXPR  (- reads stdin)";
const Options = struct { flags: repl.Flags, expr: S = "", options: commands.RunOptions, skip: u64 = 0 };

fn parse(a: A, args: []const S) !?Options {
    if (args.len == 0) return null;
    const expr = args[args.len - 1];
    if (std.mem.startsWith(u8, expr, "--")) return null;
    const paging = common.eq(args[0], "--skip");
    if (paging and args.len < 3) return null;
    const start: usize = if (paging) 2 else 0;
    var cell = try parseFlags(a, args[start .. args.len - 1]) orelse return null;
    if (paging) {
        if (cell.flags.session != null) return null;
        cell.skip = std.fmt.parseInt(u64, args[1], 10) catch return null;
    }
    if (cell.flags.session == null and cell.flags.seconds != null) return null;
    cell.expr = expr;
    return cell;
}

pub fn parseFlags(a: A, args: []const S) !?Options {
    const flags = try repl.Flags.parse(a, args) orelse return null;
    var options = try commands.RunOptions.parse(a, flags.grants) orelse return null;
    options.restricted = true;
    return .{ .flags = flags, .options = options };
}

pub fn run(a: A, io: Io, args: []const S, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const cell = try parse(a, args) orelse return common.diagnose("usage: " ++ usage, .{});
    var buffer: [4096]u8 = undefined;
    var stdin = Io.File.stdin().readerStreaming(io, &buffer);
    const expr = if (common.eq(cell.expr, "-"))
        try stdin.interface.allocRemaining(a, .limited(engine.limit))
    else
        cell.expr;
    const flags = cell.flags;
    var session = try repl.Session.open(a, io, flags.session);
    defer session.close();
    const line = std.mem.trim(u8, expr, " \t\r\n");
    if (flags.session != null and line.len != 0 and line[0] == ':') {
        return repl.directive(a, io, &session, line, flags.json, stdout, stderr);
    }
    const stream = flags.session == null and !flags.json;
    const request: engine.Cell = .{
        .runtime = if (flags.session == null and @import("live_runtime.zig").supported) &session.runtime else null,
        .text = expr,
        .options = cell.options,
        .stream_stdout = stream,
        .stream_writer = if (stream) stdout else null,
        .seconds = flags.seconds orelse 60,
        .behaviors = flags.behaviors,
        .eval_flags = args[0 .. args.len - 1],
        .json = flags.json,
    };
    session.runtime.skip = cell.skip;
    var result = (if (flags.session != null)
        session.evaluate(a, io, request)
    else
        engine.evaluate(a, io, request)) catch |failure| {
        if (flags.session != null) try session.forget(a);
        var message = Io.Writer.Allocating.init(a);
        try engine.refuse(&message.writer, failure);
        return repl.emit(.{ .status = 2, .diagnostics_text = message.written() }, flags.json, stdout, stderr);
    };
    try session.accept(result);
    if (flags.session == null) result.eval_skip = cell.skip;
    return repl.emit(result, flags.json, stdout, stderr);
}

const t = std.testing;

test "eval accepts grants and session flags followed by one expression" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqual(@as(u64, 10), (try parse(a, &.{ "--skip", "10", "numbers()" })).?.skip);
    const named = (try parse(a, &.{ "--grant", "net", "--session", "agent", "let a = 1" })).?;
    try t.expectEqualStrings("agent", named.flags.session.?);
    try t.expect(named.options.net);
    try t.expect(try parse(a, &.{ "--session", "a", "--session", "b", "1" }) == null);
    try t.expect(try parse(a, &.{ "--limit", "1", "1" }) == null);
    try t.expect(try parse(a, &.{ "--session", "a", "--limit", "0", "1" }) == null);
    try t.expectEqual(@as(u32, 2), (try parse(a, &.{ "--session", "a", "--limit", "2", "1" })).?.flags.seconds.?);
    const plain = (try parse(a, &.{"-1"})).?;
    try t.expectEqualStrings("-1", plain.expr);
    try t.expect(plain.options.restricted and !plain.options.net and plain.options.write.len == 0);
    const cell = (try parse(a, &.{ "--grant", "fs=ro:x", "--grant", "net", "--grant", "fs=rw:y", "-" })).?;
    try t.expectEqualStrings("-", cell.expr);
    try t.expect(cell.options.net and cell.options.restricted);
    try t.expectEqualStrings("HOME", (try parse(a, &.{ "--grant", "env=HOME", "1" })).?.options.env[0]);
    try t.expectEqualStrings("x", cell.options.read[0]);
    try t.expectEqualStrings("y", cell.options.write[0]);
    const asked = (try parse(
        a,
        &.{ "--behavior", "question=ask", "--json", "--grant", "net", "--behavior", "clone=off", "x" },
    )).?;
    try t.expect(asked.flags.json and asked.options.net);
    try t.expectEqual(2, asked.flags.behaviors.len);
    try t.expectEqualStrings("question=ask", asked.flags.behaviors[0]);
    try t.expectEqualStrings("clone=off", asked.flags.behaviors[1]);
    for ([_][]const S{
        &.{},           &.{"--grant"},           &.{ "--grant", "net" },
        &.{ "1", "2" }, &.{ "--bin", "x", "1" }, &.{ "--grant", "all", "1" },
    }) |args|
        try t.expect(try parse(a, args) == null);
}
