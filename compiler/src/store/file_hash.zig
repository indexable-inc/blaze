//! Digests of values and of a file's bytes, read in parts.
const std = @import("std");
const Io = std.Io;
pub const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;

pub fn add(h: *Hash, bytes: []const u8) void {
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

pub fn of(io: Io, dir: Io.Dir, path: []const u8) !Digest {
    const file = try dir.openFile(io, path, .{ .follow_symlinks = false });
    defer file.close(io);
    return ofOpen(io, file);
}

pub fn ofOpen(io: Io, file: Io.File) !Digest {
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
