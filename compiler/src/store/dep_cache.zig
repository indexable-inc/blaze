//! Immutable parsed/lowered dependency bundles. Each committed tuple names
//! one content digest. Compression and physical placement never enter the key.
const std = @import("std");
const bzex = @import("bzex01.zig");
const blpd = @import("blpd.zig");
const ValId = @import("item_store.zig").Hash;

pub const Key = struct {
    crate_name: []const u8,
    ver: []const u8,
    content_blake3: ValId,
    features_hash: ValId,

    pub fn valId(self: Key) ValId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.dep-shard.v1");
        for ([_][]const u8{ self.crate_name, self.ver }) |field| {
            var len: [8]u8 = undefined;
            std.mem.writeInt(u64, &len, field.len, .little);
            h.update(&len);
            h.update(field);
        }
        h.update(&self.content_blake3);
        h.update(&self.features_hash);
        var result: ValId = undefined;
        h.final(&result);
        return result;
    }
};

pub const Hit = struct {
    extent: bzex.Extent,
    /// Borrowed until deinit. Raw shards point directly into the mapping.
    bytes: []const u8,

    pub fn deinit(self: *Hit) void {
        self.extent.deinit();
        self.* = undefined;
    }
};

/// Borrow the directory so callers can share a store across sessions.
pub const DepCache = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,

    /// Pass the user's home directory. Caller closes the returned handle.
    pub fn openDir(io: std.Io, home: std.Io.Dir) !std.Io.Dir {
        return home.createDirPathOpen(io, ".blaze/store/bzex", .{});
    }

    fn read(self: DepCache, id: ValId) !Hit {
        const path = std.fmt.bytesToHex(id, .lower);
        var extent = try bzex.open(self.a, self.io, self.dir, &path);
        errdefer extent.deinit();
        const bytes = extent.lookup(id) orelse return error.WrongShard;
        return .{ .extent = extent, .bytes = bytes };
    }

    /// Only an absent manifest entry is a miss. A broken published
    /// reference must surface even if the underlying error is FileNotFound.
    pub fn get(self: DepCache, key: Key) !?Hit {
        const id = try blpd.lookup(self.a, self.io, self.dir, key.valId()) orelse return null;
        return try self.read(id);
    }

    /// A crash before manifest publication can leave an unreferenced
    /// extent. Verify and reuse it (also deduplicates across crate keys).
    pub fn put(self: DepCache, key: Key, bytes: []const u8, compress: bool) !void {
        const id = bzex.hash(bytes);
        if (self.read(id)) |existing| {
            var hit = existing;
            hit.deinit();
        } else |err| switch (err) {
            error.FileNotFound => {
                const path = std.fmt.bytesToHex(id, .lower);
                try bzex.write(self.a, self.io, self.dir, &path, &.{.{ .bytes = bytes, .compress = compress }});
            },
            else => return err,
        }
        try blpd.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = id });
    }
};
