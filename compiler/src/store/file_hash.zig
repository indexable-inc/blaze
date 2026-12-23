const std = @import("std");
const S = []const u8;
const Hash = std.crypto.hash.Blake3;
const Digest = [32]u8;
const Dir = std.Io.Dir;

pub fn add(h: *Hash, bytes: S) void {
    var n: [8]u8 = undefined;
    std.mem.writeInt(u64, &n, bytes.len, .little);
    h.update(&n);
    h.update(bytes);
}
pub fn finish(h: *Hash) Digest {
    var digest: Digest = undefined;
    h.final(&digest);
    return digest;
}
pub fn fileHash(io: std.Io, dir: Dir, path: S) !Digest {
    const file = try dir.openFile(io, path, .{ .follow_symlinks = false });
    defer file.close(io);
    var h = Hash.init(.{});
    var buf: [32768]u8 = undefined;
    var offset: u64 = 0;
    while (true) {
        const n = try file.readPositional(io, &.{&buf}, offset);
        if (n == 0) break;
        h.update(buf[0..n]);
        offset = try std.math.add(u64, offset, n);
    }
    return finish(&h);
}

/// A file cannot change and keep its `ctime`.
pub const Identity = extern struct {
    size: u64,
    inode: u64,
    mtime: [2]u64,
    ctime: [2]u64,

    pub fn of(stat: std.Io.File.Stat) Identity {
        return .{ .size = stat.size, .inode = @intCast(stat.inode), .mtime = @bitCast(@as(i128, stat.mtime.nanoseconds)), .ctime = @bitCast(@as(i128, stat.ctime.nanoseconds)) };
    }
};
