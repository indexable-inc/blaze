const os_fast = @import("../fast/os_fast.zig");
// Compression and physical placement never enter the key.
const std = @import("std");
const extents = @import("extents.zig");
const journal = @import("journal.zig");
const ValId = @import("../cas.zig").ContentId;
const macho = std.macho;

pub const Key = struct {
    crate_name: Bytes,
    ver: Bytes,
    content_blake3: ValId,
    features_hash: ValId,

    pub fn valId(self: Key) ValId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.dep-shard.v1");
        for ([_]Bytes{ self.crate_name, self.ver }) |field| {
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
    extent: extents.Extent,
    /// Borrowed until deinit. Raw shards point directly into the mapping.
    bytes: Bytes,

    pub fn deinit(self: *Hit) void {
        self.extent.deinit();
        self.* = undefined;
    }
};

/// Borrow the directory so callers can share a store across sessions.
pub const ArtifactCache = struct {
    a: std.mem.Allocator,
    io: Io,
    dir: Io.Dir,

    /// Pass the user's home directory. Caller closes the returned handle.
    pub fn openDir(io: Io, home: Io.Dir) !Io.Dir {
        return home.createDirPathOpen(io, ".blaze/store/extents", .{});
    }

    fn read(self: ArtifactCache, id: ValId) !Hit {
        const path = std.fmt.bytesToHex(id, .lower);
        var extent = try extents.open(self.a, self.io, self.dir, &path);
        errdefer extent.deinit();
        const bytes = extent.lookup(id) orelse return error.WrongShard;
        return .{ .extent = extent, .bytes = bytes };
    }

    fn reusable(self: ArtifactCache, id: ValId) !?Hit {
        return self.read(id) catch |err| switch (err) {
            error.Corrupt, error.WrongShard, error.FileNotFound => null,
            else => return err,
        };
    }

    /// Only an absent manifest entry is a miss. A broken published
    /// reference must surface even if the underlying error is FileNotFound.
    pub fn get(self: ArtifactCache, key: Key) !?Hit {
        const id = try journal.lookup(self.a, self.io, self.dir, key.valId()) orelse return null;
        return try self.read(id);
    }

    /// A crash before manifest publication can leave an unreferenced
    /// extent. Verify and reuse it (also deduplicates across crate keys).
    pub fn put(self: ArtifactCache, key: Key, bytes: Bytes, compress: bool) !void {
        try journal.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = try self.stage(bytes, compress) });
    }

    fn stage(self: ArtifactCache, bytes: Bytes, compress: bool) !ValId {
        const shard = (extents.Entry{ .bytes = bytes, .compress = compress }).identify();
        if (try self.reusable(shard.id)) |existing| {
            var hit = existing;
            hit.deinit();
        } else {
            try shard.publish(self.a, self.io, self.dir);
        }
        return shard.id;
    }
};

const Io = std.Io;
const Bytes = []const u8;
const builtin = @import("builtin");

/// Of the running program, which cannot change: its file is read and hashed once.
pub fn compilerId(io: Io) !ValId {
    const Known = struct {
        const State = enum(u8) { none, writing, written };
        var state: std.atomic.Value(State) = .init(.none);
        var id: ValId = undefined;
    };
    if (Known.state.load(.acquire) == .written) return Known.id;
    const id = try readCompilerId(io);
    // Threads that come at the same time read the same file, and one of them keeps the answer.
    if (Known.state.cmpxchgStrong(.none, .writing, .acquire, .monotonic) == null) {
        Known.id = id;
        Known.state.store(.written, .release);
    }
    return id;
}

// Bind to the loaded image even if a concurrent installation replaced its path.
fn readCompilerId(io: Io) !ValId {
    if (builtin.os.tag == .macos) {
        const base = std.c._dyld_get_image_header_containing_address(@ptrCast(&readCompilerId)) orelse
            return error.MissingCompilerImage;
        const header: *const macho.mach_header_64 = @ptrCast(@alignCast(base));
        const commands: [*]const u8 = @as([*]const u8, @ptrCast(header)) + @sizeOf(macho.mach_header_64);
        var it = try macho.LoadCommandIterator.init(header, commands[0..header.sizeofcmds]);
        while (try it.next()) |lc| {
            if (lc.hdr.cmd == .UUID) {
                return extents.hash(&(lc.cast(macho.uuid_command) orelse return error.InvalidMachO).uuid);
            }
        }
        return error.MissingCompilerId;
    }
    const file = try std.process.openExecutable(io, .{});
    defer file.close(io);
    const mapping = try os_fast.mapReadOnly(file, io, try file.length(io));
    defer os_fast.releaseMapping(mapping);
    return extents.hash(mapping);
}

pub const cloneOrCopyFile = os_fast.cloneOrCopyFile;

test "store allocation failures leave a missing or complete artifact" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, putAndRead, .{});
}

fn putAndRead(a: std.mem.Allocator) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const cache: ArtifactCache = .{ .a = a, .io = t.io, .dir = tmp.dir };
    const reader: ArtifactCache = .{ .a = t.allocator, .io = t.io, .dir = tmp.dir };
    const key: Key = .{ .crate_name = "a", .ver = "1", .content_blake3 = @splat(1), .features_hash = @splat(2) };
    const bytes: Bytes = &@as([384]u8, @splat(42));
    cache.put(key, bytes, true) catch |err| {
        if (try reader.get(key)) |result| {
            var hit = result;
            defer hit.deinit();
            return error.PublishedFailedArtifact;
        }
        // A complete but unreferenced extent must be safe to reuse.
        try reader.put(key, bytes, true);
        try expectArtifact(reader, key, bytes);
        return err;
    };
    expectArtifact(cache, key, bytes) catch |err| {
        try expectArtifact(reader, key, bytes);
        return err;
    };
}

fn expectArtifact(cache: ArtifactCache, key: Key, bytes: Bytes) !void {
    var hit = try cache.get(key) orelse return error.MissingArtifact;
    defer hit.deinit();
    try std.testing.expectEqualStrings(bytes, hit.bytes);
}
