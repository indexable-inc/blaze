//! Bootstrap writer for packages/store's encode_tree. The two columns
//! follow packages/columns/src/enc/{front,ids}.bl, including the choice
//! between equal-size encodings. Identical bytes give identical names.
const std = @import("std");
const Allocator = std.mem.Allocator;
const mem = std.mem;
const Bytes = std.ArrayList(u8);
const assert = std.debug.assert;

pub const Entry = struct { name: []const u8, child: [32]u8 };
const bucket = 16;
const block = 1024;

/// Sorted, unique ASCII leaves. The caller owns the returned store record.
pub fn encode(a: Allocator, entries: []const Entry) ![]const u8 {
    // With 255-byte leaves, even uncompressed offsets and sizes fit u32.
    if (entries.len > 1 << 20) return error.TreeTooLarge;
    var out: Bytes = .empty;
    errdefer out.deinit(a);
    @memset(try out.addManyAsSlice(a, 60), 0);
    try names(a, entries, &out);
    put(out.items[56..], out.items.len - 60);
    try ids(a, entries, &out);

    @memcpy(out.items[0..8], "BLZTREE1");
    put(out.items[8..], 1);
    mem.writeInt(u64, out.items[16..24], out.items.len, .little);
    var schema = std.crypto.hash.Blake3.initKdf("blaze v2 schema 1", .{});
    schema.update("store.tree(front,ids32)");
    schema.final(out.items[24..56]);
    return try out.toOwnedSlice(a);
}

fn put(slot: []u8, value: usize) void {
    mem.writeInt(u32, slot[0..4], @intCast(value), .little);
}

fn length(a: Allocator, out: *Bytes, n: usize) !void {
    assert(n <= 255);
    if (n < 128) return out.append(a, @intCast(n));
    try out.appendSlice(a, &.{ @intCast(n | 128), 1 });
}

fn names(a: Allocator, entries: []const Entry, out: *Bytes) !void {
    const start = out.items.len;
    const header = try out.addManyAsSlice(a, 13 + 4 * ((entries.len + bucket - 1) / bucket));
    header[0] = 3;
    put(header[1..], entries.len);
    const data = out.items.len;
    var prev: []const u8 = "";
    var longest: usize = 0;
    for (entries, 0..) |entry, i| {
        const name = entry.name;
        if (name.len == 0 or name.len > 255) return error.InvalidTreeName;
        for (name) |c| {
            if (c < 32 or c > 126 or c == '/' or c == '\\') return error.InvalidTreeName;
        }
        if (name[0] == '.' and (name.len == 1 or (name.len == 2 and name[1] == '.'))) return error.InvalidTreeName;
        if (mem.order(u8, prev, name) != .lt) return error.TreeOrder;
        longest = @max(longest, name.len);
        var shared: usize = 0;
        if (i % bucket == 0) {
            put(out.items[start + 13 + 4 * (i / bucket) ..], out.items.len - data);
        } else {
            while (shared < prev.len and shared < name.len and prev[shared] == name[shared]) shared += 1;
            try length(a, out, shared);
        }
        try length(a, out, name.len - shared);
        try out.appendSlice(a, name[shared..]);
        prev = name;
    }
    put(out.items[start + 5 ..], longest);
    put(out.items[start + 9 ..], out.items.len - data);
}

fn ids(a: Allocator, entries: []const Entry, out: *Bytes) !void {
    var dict: std.AutoHashMapUnmanaged([32]u8, u32) = .empty;
    defer dict.deinit(a);
    const codes = try a.alloc(u32, entries.len);
    defer a.free(codes);
    try out.appendSlice(a, &.{ 3, 32 });
    const count = out.items.len;
    _ = try out.addManyAsSlice(a, 4);
    var distinct: u32 = 0;
    for (entries, codes) |entry, *code| {
        const slot = try dict.getOrPut(a, entry.child);
        if (!slot.found_existing) {
            slot.value_ptr.* = distinct;
            distinct += 1;
            try out.appendSlice(a, &entry.child);
        }
        code.* = slot.value_ptr.*;
    }
    put(out.items[count..], distinct);
    try out.append(a, 0);
    put(try out.addManyAsSlice(a, 4), codes.len);
    const directory = out.items.len;
    const blocks = (codes.len + block - 1) / block;
    @memset(try out.addManyAsSlice(a, 24 * blocks), 0);
    const bodies = out.items.len;
    for (0..blocks) |i| {
        const chunk = codes[i * block .. @min((i + 1) * block, codes.len)];
        const plan = choose(chunk);
        const slot = out.items[directory + i * 24 ..][0..24];
        mem.writeInt(i64, slot[0..8], plan.base, .little);
        mem.writeInt(i64, slot[8..16], plan.slope, .little);
        put(slot[16..], out.items.len - bodies);
        slot[20] = plan.width;
        slot[21] = if (plan.slope == 0) 1 else 2;
        plan.pack(chunk, try out.addManyAsSlice(a, plan.size(chunk.len)));
    }
    @memset(try out.addManyAsSlice(a, 8), 0);
}

const Plan = struct {
    base: i64,
    slope: i64,
    width: u8,

    fn size(p: Plan, n: usize) usize {
        return (n * p.width + 7) / 8;
    }

    fn pack(p: Plan, codes: []const u32, body: []u8) void {
        assert(body.len == p.size(codes.len));
        @memset(body, 0);
        if (p.width == 0) return;
        for (codes, 0..) |code, i| {
            const value: u64 = @intCast(@as(i64, code) - p.slope * @as(i64, @intCast(i)) - p.base);
            const bit = i * p.width;
            var bits = value << @intCast(bit % 8);
            for (body[bit / 8 .. (bit + p.width + 7) / 8]) |*byte| {
                byte.* |= @truncate(bits);
                bits >>= 8;
            }
            assert(bits == 0);
        }
    }
};

fn frame(codes: []const u32, slope: i64) Plan {
    var low: i64 = codes[0];
    var high = low;
    for (codes, 0..) |code, i| {
        const residual = @as(i64, code) - slope * @as(i64, @intCast(i));
        low = @min(low, residual);
        high = @max(high, residual);
    }
    const spread: u64 = @intCast(high - low);
    return .{ .base = low, .slope = slope, .width = 64 - @clz(spread) };
}

fn choose(codes: []const u32) Plan {
    assert(codes.len > 0 and codes.len <= block);
    const plain = frame(codes, 0);
    const last = codes.len - 1;
    if (last == 0) return plain;
    const rise = @as(i64, codes[last]) - @as(i64, codes[0]);
    const line = frame(codes, @divTrunc(rise, @as(i64, @intCast(last))));
    return if (line.size(codes.len) < plain.size(codes.len)) line else plain;
}

test "tree names share prefixes and repeated children share dictionary codes" {
    const a = std.testing.allocator;
    const bytes = try encode(a, &.{
        .{ .name = "aa", .child = @splat(1) },
        .{ .name = "ab", .child = @splat(2) },
        .{ .name = "ac", .child = @splat(1) },
    });
    defer a.free(bytes);
    try std.testing.expectEqualSlices(u8, "\x02aa\x01\x01b\x01\x01c\x03\x20\x02\x00\x00\x00", bytes[77..92]);
    try std.testing.expectEqualSlices(u8, "\x01\x01\x00\x00\x02", bytes[181..186]);
}
