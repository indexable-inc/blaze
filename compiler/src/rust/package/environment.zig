//! What a build script's environment holds before anything runs. `host/environment.zig` adds tools, paths and results.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const S = m.S;
const A = std.mem.Allocator;
const mem = std.mem;
const Env = std.ArrayList(m.Env);

pub const Source = struct { links: S, script: usize };

pub fn variable(a: A, comptime prefix: S, name: S) !S {
    const key = try std.fmt.allocPrint(a, prefix ++ "{s}", .{name});
    for (key[prefix.len..]) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
    return key;
}

pub fn planned(a: A, n: m.Node, opts: m.Options) ![]const m.Env {
    const target = if (n.host) opts.host else opts.target;
    var out: Env = .empty;
    try out.appendSlice(a, n.pkg.env);
    try out.append(a, .{ .name = "HOST", .value = opts.host });
    try out.append(a, .{ .name = "TARGET", .value = target });
    if (n.pkg.links) |links| try out.append(a, .{ .name = "CARGO_MANIFEST_LINKS", .value = links });
    for (n.features) |feature| try out.append(a, .{ .name = try variable(a, "CARGO_FEATURE_", feature), .value = "1" });
    if (n.features.len != 0) {
        try out.append(a, .{ .name = "CARGO_CFG_FEATURE", .value = try mem.join(a, ",", n.features) });
    }
    var values: std.StringArrayHashMapUnmanaged(std.ArrayList(u8)) = .empty;
    for (try cfg.flags(target, if (n.host) .host else .target)) |flag| {
        const end = mem.findScalar(u8, flag, '=') orelse flag.len;
        const key = flag[0..end];
        if (mem.eql(u8, key, "debug_assertions") or mem.eql(u8, key, "test")) continue;
        const slot = try values.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        if (end < flag.len) {
            if (slot.value_ptr.items.len > 0) try slot.value_ptr.append(a, ',');
            try slot.value_ptr.appendSlice(a, mem.trim(u8, flag[end + 1 ..], "\""));
        }
    }
    for (values.keys(), values.values()) |key, value| {
        try out.append(a, .{ .name = try variable(a, "CARGO_CFG_", key), .value = value.items });
    }
    return out.items;
}
