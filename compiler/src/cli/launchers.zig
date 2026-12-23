//! Foreign shells execute these files directly. Neither command resolution nor
//! argument forwarding depends on the calling shell's syntax or search path.
const std = @import("std");
const Member = @import("../rust/package/discover.zig").Member;
const publication = @import("../store/publication.zig");
const A = std.mem.Allocator;
const S = []const u8;

fn script(a: A, exe: S, dir: S) !S {
    if (!std.fs.path.isAbsolute(exe) or !std.fs.path.isAbsolute(dir)) return error.ExpectedAbsolutePath;
    return std.fmt.allocPrint(a, "#!/bin/sh\nexec '{s}' run '{s}' -- \"$@\"\n", .{
        try std.mem.replaceOwned(u8, a, exe, "'", "'\\''"),
        try std.mem.replaceOwned(u8, a, dir, "'", "'\\''"),
    });
}

/// The caller supplies an existing destination. Never replace an existing
/// command. A conflict leaves earlier, complete launchers in the directory.
pub fn write(a: A, io: std.Io, members: []const Member, folder: S) !usize {
    if (@import("builtin").os.tag == .windows) return error.UnsupportedPlatform;
    const dir = try std.Io.Dir.cwd().openDir(io, folder, .{ .follow_symlinks = false });
    defer dir.close(io);
    const exe = try std.process.executablePathAlloc(io, a);
    var count: usize = 0;
    for (members) |member| {
        if (member.main == null) continue;
        const name = member.short;
        if (name.len == 0 or name[0] == '.') return error.InvalidPackageName;
        for (name) |c| if (c == '/' or c == 0) return error.InvalidPackageName;
        const body = try script(a, exe, member.dir);
        try publication.write(io, dir, name, &.{body}, .{ .mode = .immutable, .kind = .executable });
        count += 1;
    }
    return count;
}

test "launchers quote both absolute paths and keep program arguments after the separator" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    if (@import("builtin").os.tag == .windows) return;
    const body = try script(arena.allocator(), "/bin/a'b", "/tools/a b/$x");
    try std.testing.expectEqualStrings("#!/bin/sh\nexec '/bin/a'\\''b' run '/tools/a b/$x' -- \"$@\"\n", body);
}
