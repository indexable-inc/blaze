//! Digests of values and of a file's bytes, read in parts.
const std = @import("std");
pub const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;

/// A slice with its length, so that it ends where the next one starts. `h` is a hasher with `update`.
pub fn add(h: anytype, items: anytype) void {
    comptime std.debug.assert(std.meta.hasUniqueRepresentation(std.meta.Elem(@TypeOf(items))));
    var n: [8]u8 = undefined;
    std.mem.writeInt(u64, &n, items.len, .little);
    h.update(&n);
    h.update(std.mem.sliceAsBytes(items));
}

pub fn finish(h: *Hash) Digest {
    var digest: Digest = undefined;
    h.final(&digest);
    return digest;
}

pub fn of(io: std.Io, dir: std.Io.Dir, path: []const u8) !Digest {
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
