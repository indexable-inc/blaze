//! One ordinary package per cell. Grants affect execution only.
const std = @import("std");
const engine = @import("cell.zig");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");

const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const usage = "blaze eval [--grant net | fs=ro:PATH | fs=rw:PATH] EXPR  (- reads stdin)";
const Options = struct { expr: S, options: commands.RunOptions };

fn parse(a: A, args: []const S) !?Options {
    if (args.len % 2 == 0) return null;
    const expr = args[args.len - 1];
    if (std.mem.startsWith(u8, expr, "--")) return null;
    const flags = args[0 .. args.len - 1];
    var i: usize = 0;
    while (i < flags.len) : (i += 2) {
        if (!common.eq(flags[i], "--grant")) return null;
    }
    var options = try commands.RunOptions.parse(a, flags) orelse return null;
    options.restricted = true;
    return .{ .expr = expr, .options = options };
}

pub fn run(a: A, io: Io, args: []const S, stderr: *Io.Writer) !u8 {
    const cell = try parse(a, args) orelse return common.diagnose("usage: " ++ usage, .{});
    var buffer: [4096]u8 = undefined;
    var stdin = Io.File.stdin().readerStreaming(io, &buffer);
    const expr = if (common.eq(cell.expr, "-")) try stdin.interface.allocRemaining(a, .limited(engine.limit)) else cell.expr;
    const result = try engine.evaluate(a, io, expr, cell.options);
    try stderr.writeAll(result.diagnostics_text);
    return result.status;
}

const t = std.testing;

test "eval accepts only grants followed by one expression" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const plain = (try parse(a, &.{"-1"})).?;
    try t.expectEqualStrings("-1", plain.expr);
    try t.expect(plain.options.restricted and !plain.options.net and plain.options.write.len == 0);
    const cell = (try parse(a, &.{ "--grant", "fs=ro:x", "--grant", "net", "--grant", "fs=rw:y", "-" })).?;
    try t.expectEqualStrings("-", cell.expr);
    try t.expect(cell.options.net and cell.options.restricted);
    try t.expectEqualStrings("x", cell.options.read[0]);
    try t.expectEqualStrings("y", cell.options.write[0]);
    for ([_][]const S{ &.{}, &.{"--grant"}, &.{ "--grant", "net" }, &.{ "1", "2" }, &.{ "--bin", "x", "1" }, &.{ "--grant", "all", "1" } }) |args|
        try t.expect(try parse(a, args) == null);
}
