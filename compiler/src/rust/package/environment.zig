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

fn collectFlags(a: A, flags: []const S, include_debug_assertions: bool) ![]const m.Env {
    var values: std.StringArrayHashMapUnmanaged(std.ArrayList(u8)) = .empty;
    for (flags) |flag| {
        const end = mem.findScalar(u8, flag, '=') orelse flag.len;
        const key = flag[0..end];
        if (mem.eql(u8, key, "test") or mem.eql(u8, key, "feature") or mem.eql(u8, key, "proc_macro")) continue;
        if (!include_debug_assertions and mem.eql(u8, key, "debug_assertions")) continue;
        const slot = try values.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        if (end < flag.len) {
            if (slot.value_ptr.items.len > 0) try slot.value_ptr.append(a, ',');
            try slot.value_ptr.appendSlice(a, mem.trim(u8, flag[end + 1 ..], "\""));
        }
    }
    const out = try a.alloc(m.Env, values.count());
    for (out, values.keys(), values.values()) |*entry, key, value| {
        entry.* = .{ .name = key, .value = value.items };
    }
    return out;
}

/// Effective `CARGO_CFG_*` entries (without the prefix) derived from a consumer unit's effective `cfgs`.
pub fn effectiveCfgFromFlags(a: A, flags: []const S) ![]const m.Env {
    return collectFlags(a, flags, true);
}

/// Effective `CARGO_CFG_*` entries (without the prefix) for a non-default build script runtime.
pub fn effectiveCfg(a: A, target: S, side: cfg.Side, profile: cfg.Profile) ![]const m.Env {
    var filtered: std.ArrayList(S) = .empty;
    for (try cfg.flags(target, side)) |flag| if (profile.has(flag)) try filtered.append(a, flag);
    return collectFlags(a, filtered.items, true);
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
    for (try collectFlags(a, try cfg.flags(target, if (n.host) .host else .target), false)) |entry| {
        try out.append(a, .{ .name = try variable(a, "CARGO_CFG_", entry.name), .value = entry.value });
    }
    return out.items;
}

test "rust.package effectiveCfg matches target profile checks and consumer overrides" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const has = struct {
        fn find(entries: []const m.Env, name: S) ?S {
            for (entries) |e| if (mem.eql(u8, e.name, name)) return e.value;
            return null;
        }
    }.find;
    for ([_]struct { profile: cfg.Profile, debug: bool, ub: bool, overflow: bool }{
        .{ .profile = .dev, .debug = true, .ub = true, .overflow = true },
        .{ .profile = .optimized, .debug = false, .ub = false, .overflow = true },
        .{ .profile = .release, .debug = false, .ub = false, .overflow = false },
    }) |case| {
        const entries = try effectiveCfg(a, "x86_64-unknown-linux-gnu", .target, case.profile);
        try t.expectEqual(case.debug, has(entries, "debug_assertions") != null);
        try t.expectEqual(case.ub, has(entries, "ub_checks") != null);
        try t.expectEqual(case.overflow, has(entries, "overflow_checks") != null);
        try t.expectEqualStrings("x86_64", has(entries, "target_arch").?);
        try t.expectEqualStrings("unwind", has(entries, "panic").?);
        try t.expect(has(entries, "test") == null);
    }
    const from_unit = try effectiveCfgFromFlags(a, &.{
        "target_arch=\"x86_64\"",
        "feature=\"f\"",
        "test",
        "proc_macro",
        "target_feature=\"sse\"",
        "target_feature=\"sse2\"",
    });
    try t.expectEqualStrings("x86_64", has(from_unit, "target_arch").?);
    try t.expectEqualStrings("sse,sse2", has(from_unit, "target_feature").?);
    try t.expect(has(from_unit, "feature") == null);
    try t.expect(has(from_unit, "test") == null);
    try t.expect(has(from_unit, "proc_macro") == null);
    try t.expect(has(from_unit, "overflow_checks") == null);
}
