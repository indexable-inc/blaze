//! The programs of the base set. The shell runs them in itself, and a script finds them by these names.
const tool = @import("tool.zig");
const text = @import("text.zig");
const files = @import("files.zig");

pub const Program = struct { name: tool.S, run: *const fn (*tool.Tool) tool.Error!u8 };

pub const all = [_]Program{
    .{ .name = "[", .run = text.condition },
    .{ .name = "awk", .run = @import("awk.zig").run },
    .{ .name = "basename", .run = text.basename },
    .{ .name = "cat", .run = text.cat },
    .{ .name = "chmod", .run = files.chmod },
    .{ .name = "cmp", .run = text.cmp },
    .{ .name = "cp", .run = files.cp },
    .{ .name = "cut", .run = text.cut },
    .{ .name = "date", .run = text.date },
    .{ .name = "diff", .run = text.diff },
    .{ .name = "dirname", .run = text.dirname },
    .{ .name = "echo", .run = text.echo },
    .{ .name = "egrep", .run = text.grep },
    .{ .name = "expr", .run = text.expr },
    .{ .name = "false", .run = text.no },
    .{ .name = "fgrep", .run = text.grep },
    .{ .name = "find", .run = files.find },
    .{ .name = "grep", .run = text.grep },
    .{ .name = "head", .run = text.head },
    .{ .name = "hostname", .run = text.hostname },
    .{ .name = "install", .run = files.install },
    .{ .name = "ld", .run = @import("nm.zig").linker },
    .{ .name = "ln", .run = files.ln },
    .{ .name = "ls", .run = files.ls },
    .{ .name = "m4", .run = @import("m4.zig").run },
    .{ .name = "make", .run = @import("make.zig").run },
    .{ .name = "mkdir", .run = files.mkdir },
    .{ .name = "mktemp", .run = files.mktemp },
    .{ .name = "mv", .run = files.mv },
    .{ .name = "nm", .run = @import("nm.zig").run },
    .{ .name = "patch", .run = @import("patch.zig").run },
    .{ .name = "printf", .run = text.printf },
    .{ .name = "pwd", .run = text.pwd },
    .{ .name = "readlink", .run = files.readlink },
    .{ .name = "rm", .run = files.rm },
    .{ .name = "rmdir", .run = files.rmdir },
    .{ .name = "sed", .run = @import("sed.zig").run },
    .{ .name = "seq", .run = text.seq },
    .{ .name = "sleep", .run = text.sleep },
    .{ .name = "sort", .run = text.sort },
    .{ .name = "tail", .run = text.tail },
    .{ .name = "tee", .run = text.tee },
    .{ .name = "test", .run = text.condition },
    .{ .name = "touch", .run = files.touch },
    .{ .name = "tr", .run = text.tr },
    .{ .name = "true", .run = text.yes },
    .{ .name = "uname", .run = text.uname },
    .{ .name = "uniq", .run = text.uniq },
    .{ .name = "wc", .run = text.wc },
    .{ .name = "xargs", .run = files.xargs },
};

/// The shell, by its two names, is what is not in its own table.
pub fn find(name: tool.S) ?enum { shell, program } {
    if (tool.eql(name, "sh") or tool.eql(name, "bash")) return .shell;
    for (all) |p| if (tool.eql(p.name, name)) return .program;
    return null;
}

test "base.programs every name has its program" {
    const std = @import("std");
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const names = @import("names.zig").all;
    for (names) |name| try std.testing.expect(find(name) != null);
    try std.testing.expectEqual(names.len, all.len + 2);
}
