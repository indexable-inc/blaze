//! What decides the bytes of values that one program writes and another reads: names, sizes, places and variants,
//! through everything that a type reaches. Never the name of a type: Zig numbers those without one, differently in each
//! program.
const std = @import("std");
const mem = std.mem;
const testing = std.testing;

/// Of `T` alone. What its fields hold is told by their size and kind.
pub fn one(comptime T: type) u64 {
    return comptime blk: {
        @setEvalBranchQuota(1_000_000);
        const info = @typeInfo(T);
        var h = std.hash.Wyhash.init(@sizeOf(T));
        h.update(@tagName(info));
        switch (info) {
            .@"struct", .@"union" => for (std.meta.fieldNames(T)) |name| {
                const F = @FieldType(T, name);
                h.update(name);
                h.update(@tagName(@typeInfo(F)));
                const place = if (info == .@"struct" and info.@"struct".layout != .@"packed" and !isComptime(T, name))
                    @offsetOf(T, name)
                else
                    0;
                h.update(mem.asBytes(&[2]u64{ if (isComptime(T, name)) 0 else @sizeOf(F), place }));
            },
            .@"enum" => |e| for (e.field_names) |name| h.update(name),
            else => {},
        }
        break :blk h.final();
    };
}

fn isComptime(comptime T: type, comptime name: []const u8) bool {
    const info = @typeInfo(T);
    return info == .@"struct" and info.@"struct".field_attrs[std.meta.fieldIndex(T, name).?].@"comptime";
}

/// Of all that `roots` reach. Name what they reach only through `*anyopaque` or bytes too.
pub fn all(comptime roots: []const type) u64 {
    return comptime blk: {
        @setEvalBranchQuota(100_000_000);
        var seen: []const type = roots;
        var h = std.hash.Wyhash.init(0);
        var i: usize = 0;
        while (i < seen.len) : (i += 1) {
            const T = seen[i];
            h.update(mem.asBytes(&one(T)));
            for (below(T)) |C| {
                const at = for (seen, 0..) |x, k| {
                    if (x == C) break k;
                } else add: {
                    seen = seen ++ &[1]type{C};
                    break :add seen.len - 1;
                };
                h.update(mem.asBytes(&@as(u64, at)));
            }
        }
        break :blk h.final();
    };
}

fn below(comptime T: type) []const type {
    return comptime blk: {
        var out: []const type = &.{};
        switch (@typeInfo(T)) {
            .pointer => |p| if (@typeInfo(p.child) != .@"fn" and @typeInfo(p.child) != .@"opaque") {
                out = &.{p.child};
            },
            .optional => |x| out = &.{x.child},
            .array => |x| out = &.{x.child},
            .@"struct", .@"union" => for (std.meta.fieldNames(T)) |name| {
                if (!isComptime(T, name)) out = out ++ &[1]type{@FieldType(T, name)};
            },
            else => {},
        }
        break :blk out;
    };
}

test "fast.shape is the same in every program and changes with what a type reaches" {
    // Two of one shape stand for one type in two programs: they differ only in what Zig calls them.
    const x = struct { path: []const union(enum) { deref, field: u32 } };
    const y = struct { path: []const union(enum) { deref, field: u32 } };
    try testing.expect(!mem.eql(u8, @typeName(@FieldType(x, "path")), @typeName(@FieldType(y, "path"))));
    try testing.expectEqual(all(&.{x}), all(&.{y}));
    try testing.expectEqual(one(x), one(struct { path: []const u8 }));
    for ([_]u64{
        all(&.{struct { path: []const u8 }}),
        all(&.{struct { path: []const union(enum) { deref, field: u64 } }}),
        all(&.{struct { path: []const union(enum) { deref, other: u32 } }}),
        all(&.{struct { path: []const union(enum) { field: u32, deref } }}),
        all(&.{ x, u8 }),
    }) |other| try testing.expect(all(&.{x}) != other);
    const Ring = struct { next: ?*const @This(), n: u32 };
    try testing.expect(all(&.{Ring}) != 0);
}
