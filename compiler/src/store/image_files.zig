//! A program image has no dependents. Its readers and both collectors lock the image itself.
const std = @import("std");
const Io = std.Io;
const mem = std.mem;
const S = []const u8;

pub const directory = "images-1";
pub const program = ".program";
pub const marks = [_]S{ "", ".used", ".seal" };

pub const Part = struct { name: S, index: usize };

pub fn identify(file: S) ?Part {
    if (@import("builtin").os.tag == .windows) return null;
    for (marks, 0..) |mark, index| {
        if (!mem.endsWith(u8, file, mark)) continue;
        const name = file[0 .. file.len - mark.len];
        if (!mem.endsWith(u8, name, program)) continue;
        const stem = name[0 .. name.len - program.len];
        if (stem.len != 64) return null;
        for (stem) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return null;
        return .{ .name = name, .index = index };
    }
    return null;
}

/// An open image holds a shared lock until the last reader unmaps it.
pub fn exclusive(io: Io, dir: Io.Dir, name: S) !Io.File {
    return dir.openFile(io, name, .{
        .lock = .exclusive,
        .lock_nonblocking = true,
        .follow_symlinks = false,
    });
}
