const std = @import("std");
const common = @import("../fast/command.zig");
const S = common.Bytes;

const removed = [_]struct { S, S }{
    .{ "ci", " Run blaze check and blaze test." },
    .{ "inspect", " Use blaze sig PATH for a declaration." },
    .{ "why", " Use blaze test --why for test reruns." },
    .{ "query", " Query diagnostics with blaze eval 'project.check()'." },
    .{ "man", " Use blaze --help." },
    .{ "completions", " See blaze --help for commands." },
    .{ "__complete", " See blaze --help for commands." },
    .{ "prof", "" },
    .{ "codemod", "" },
    .{ "rpc", "" },
    .{ "peer", "" },
};

pub fn report(cmd: S, err: *std.Io.Writer) !bool {
    for (removed) |row| {
        if (!common.eq(cmd, row[0])) continue;
        try err.print("blaze {s} is gone.{s}\n", .{ cmd, row[1] });
        return true;
    }
    return false;
}

test "removed commands give one line even when called by an old shell hook" {
    var buf: [256]u8 = undefined;
    for (removed) |row| {
        var w: std.Io.Writer = .fixed(&buf);
        try std.testing.expect(try report(row[0], &w));
        try std.testing.expectEqual(1, std.mem.countScalar(u8, w.buffered(), '\n'));
    }
    var w: std.Io.Writer = .fixed(&buf);
    try std.testing.expect(!try report("check", &w));
}
