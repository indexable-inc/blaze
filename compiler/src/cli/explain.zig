const std = @import("std");
const report = @import("../project/report.zig");
const diagnose = @import("../fast/command.zig").diagnose;
const S = []const u8;

fn number(word: S) ?u16 {
    const digits = if (word.len != 0 and word[0] == 'E') word[1..] else word;
    if (digits.len == 0 or digits.len > 4) return null;
    var value: u16 = 0;
    for (digits) |d| {
        if (d < '0' or d > '9') return null;
        value = value * 10 + (d - '0');
    }
    return value;
}

pub fn run(args: []const S, stdout: *std.Io.Writer) !u8 {
    if (args.len != 1) return diagnose("usage: blaze explain CODE", .{});
    if (number(args[0])) |code| {
        if (try report.explain(stdout, code)) return 0;
    }
    return diagnose("unknown diagnostic code '{s}'. Try 'blaze explain E0308'.", .{args[0]});
}

test "explain accepts a printed code or number and refuses unknown codes without output" {
    const t = std.testing;
    var buf: [512]u8 = undefined;
    for ([_]S{ "E0308", "308" }) |arg| {
        var w: std.Io.Writer = .fixed(&buf);
        try t.expect(try run(&.{arg}, &w) == 0);
        try t.expectEqualStrings(
            "E0308: this does not have the type that is expected here\nExample: let x: u8 = true;\n",
            w.buffered(),
        );
    }
    var w: std.Io.Writer = .fixed(&buf);
    try t.expect(!try report.explain(&w, 9999));
    try t.expect(w.buffered().len == 0);
    for ([_]S{ "", "E", "3_08", "E00000", "-1" }) |arg| try t.expect(number(arg) == null);
}
