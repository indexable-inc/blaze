const store = @import("item_store.zig");
const registry = @import("registry_store.zig");
const Hit = @import("artifact_cache.zig").Hit;

/// Both arms own the mapping backing the serialized ZBP.
pub const Pack = union(enum) {
    global: Hit,
    local: store.MappedZbp,

    pub fn bytes(self: *const Pack) []const u8 {
        return switch (self.*) {
            .global => |hit| hit.bytes,
            .local => |pack| pack.mapping,
        };
    }

    pub fn deinit(self: *Pack) void {
        switch (self.*) {
            inline else => |*mapping| mapping.deinit(),
        }
    }
};

/// Only pass a crates.io key whose source and configuration were verified
/// by the caller. Local paths must be specific to that same key.
pub fn lookup(scope: *registry.Registry, key: registry.Key, local_path: []const u8) !?Pack {
    if (try scope.get(key)) |hit| return .{ .global = hit };
    var pack = store.openZbpMmapVerified(local_path) catch |err| switch (err) {
        error.NotFound => return null,
        else => return err,
    };
    errdefer pack.deinit();
    try scope.publish(key, &pack);
    return .{ .local = pack };
}
