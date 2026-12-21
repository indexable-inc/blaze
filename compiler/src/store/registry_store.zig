// The same immutable journal and BZEX01 extents as ArtifactCache, with
// a separate directory lifetime from workspace compaction and collection.
const std = @import("std");
const cache = @import("artifact_cache.zig");
const Id = @import("item_store.zig").Hash;

pub const Key = struct {
    crate_name: []const u8,
    version: []const u8,
    source_blake3: Id,
    features_hash: Id,
    target_triple: []const u8,

    // Fold the fixed-width feature digest and final target field into
    // ArtifactCache's configuration digest. Its ValId frames name/version.
    fn artifact(self: Key) cache.Key {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.crates.io.dep-pack.v1");
        h.update(&self.features_hash);
        h.update(self.target_triple);
        var cfg: Id = undefined;
        h.final(&cfg);
        return .{ .crate_name = self.crate_name, .ver = self.version, .content_blake3 = self.source_blake3, .features_hash = cfg };
    }

    pub fn valId(self: Key) Id {
        return self.artifact().valId();
    }
};

pub const Registry = struct {
    storage: cache.ArtifactCache,
    global_registry_hits: usize = 0,

    pub fn open(a: std.mem.Allocator, io: std.Io, home: std.Io.Dir) !Registry {
        return .{ .storage = .{ .a = a, .io = io, .dir = try home.createDirPathOpen(io, ".blaze/store/registry", .{}) } };
    }

    pub fn close(self: *Registry) void {
        self.storage.dir.close(self.storage.io);
        self.* = undefined;
    }

    pub fn get(self: *Registry, key: Key) !?cache.Hit {
        const hit = try self.storage.get(key.artifact()) orelse return null;
        self.global_registry_hits += 1;
        return hit;
    }

    pub fn publish(self: *const Registry, key: Key, pack: *const @import("item_store.zig").MappedZbp) !void {
        const inputs = pack.lookup("@blaze.inputs") orelse return error.InvalidDepPack;
        if (!std.mem.eql(u8, &inputs.sig_hash, &key.valId())) return error.DepPackChanged;
        try self.storage.put(key.artifact(), pack.mapping, false);
    }
};
