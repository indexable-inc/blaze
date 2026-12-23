//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const repl = @import("repl_cmd.zig");
const engine = @import("cell.zig");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");

const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const usage = "blaze eval [--session NAME] [--grant net | fs=ro:PATH | fs=rw:PATH | env=NAME] EXPR  (- reads stdin)";
const Options = struct { session: ?S = null, expr: S, options: commands.RunOptions };

fn parse(a: A, args: []const S) !?Options {
    if (args.len % 2 == 0) return null;
    const expr = args[args.len - 1];
    if (std.mem.startsWith(u8, expr, "--")) return null;
    const given = try parseFlags(a, args[0 .. args.len - 1]) orelse return null;
    return .{ .session = given.session, .expr = expr, .options = given.options };
}

/// `grants` are the words of `options`: a flag and its value in turn.
pub const Flags = struct { session: ?S, grants: []const S, options: commands.RunOptions };

/// What each command that runs cells takes.
pub fn parseFlags(a: A, flags: []const S) !?Flags {
    if (flags.len % 2 != 0) return null;
    var session: ?S = null;
    var grants: std.ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < flags.len) : (i += 2) {
        if (common.eq(flags[i], "--session") and session == null) {
            session = flags[i + 1];
        } else if (common.eq(flags[i], "--grant")) {
            try grants.appendSlice(a, flags[i..][0..2]);
        } else return null;
    }
    var options = try commands.RunOptions.parse(a, grants.items) orelse return null;
    options.restricted = true;
    return .{ .session = session, .grants = grants.items, .options = options };
}

pub fn run(a: A, io: Io, args: []const S, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    const cell = try parse(a, args) orelse return common.diagnose("usage: " ++ usage, .{});
    var buffer: [4096]u8 = undefined;
    var stdin = Io.File.stdin().readerStreaming(io, &buffer);
    const expr = if (common.eq(cell.expr, "-")) try stdin.interface.allocRemaining(a, .limited(engine.limit)) else cell.expr;
    var session = try repl.Session.open(a, io, cell.session);
    defer session.close();
    const line = std.mem.trim(u8, expr, " \t\r\n");
    if (cell.session != null and line.len != 0 and line[0] == ':') {
        if (common.eq(line, ":quit")) return 0;
        return repl.command(a, io, line, stdout, stderr);
    }
    const result = engine.evaluate(a, io, .{ .text = expr, .options = cell.options, .stream_stdout = cell.session == null, .snapshot = if (cell.session != null) session.snapshot else null }) catch |err| {
        try engine.refuse(stderr, err);
        return 1;
    };
    try session.accept(result);
    try stdout.writeAll(result.output);
    try stderr.writeAll(result.diagnostics_text);
    return result.status;
}

const t = std.testing;

test "eval accepts only grants followed by one expression" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const named = (try parse(a, &.{ "--grant", "net", "--session", "agent", "let a = 1" })).?;
    try t.expectEqualStrings("agent", named.session.?);
    try t.expect(named.options.net);
    try t.expect(try parse(a, &.{ "--session", "a", "--session", "b", "1" }) == null);
    const plain = (try parse(a, &.{"-1"})).?;
    try t.expectEqualStrings("-1", plain.expr);
    try t.expect(plain.options.restricted and !plain.options.net and plain.options.write.len == 0);
    const cell = (try parse(a, &.{ "--grant", "fs=ro:x", "--grant", "net", "--grant", "fs=rw:y", "-" })).?;
    try t.expectEqualStrings("-", cell.expr);
    try t.expect(cell.options.net and cell.options.restricted);
    try t.expectEqualStrings("HOME", (try parse(a, &.{ "--grant", "env=HOME", "1" })).?.options.env[0]);
    try t.expectEqualStrings("x", cell.options.read[0]);
    try t.expectEqualStrings("y", cell.options.write[0]);
    for ([_][]const S{ &.{}, &.{"--grant"}, &.{ "--grant", "net" }, &.{ "1", "2" }, &.{ "--bin", "x", "1" }, &.{ "--grant", "all", "1" } }) |args|
        try t.expect(try parse(a, args) == null);
}
