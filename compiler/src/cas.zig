//! Content identity: one BLAKE3 digest type and its hex form.

const std = @import("std");
const builtin = @import("builtin");
const Blake3 = std.crypto.hash.Blake3;

/// Ephemeral table hashing and simulation only, outside ContentId.
pub const m5_alien = @import("accel/m5_alien.zig");
pub const pacgaHash64 = m5_alien.pacgaHash64;
pub const aeseMix128 = m5_alien.aeseMix128;

pub const ContentId = [32]u8;

/// Raw BLAKE3-256 digest (matches official BLAKE3 test vectors).
pub fn hashRaw(data: []const u8) ContentId {
    var out: ContentId = undefined;
    Blake3.hash(data, &out, .{});
    return out;
}

pub fn idEql(a: ContentId, b: ContentId) bool {
    return std.mem.eql(u8, &a, &b);
}

pub fn formatHex(id: ContentId) [64]u8 {
    return std.fmt.bytesToHex(id, .lower);
}

/// Order-independent multiset accumulator. Callers track membership and
/// remove only present items. Multiplicities wrap modulo 2^16.
pub const LtHash = struct {
    const Block = @Vector(8, u16);
    blocks: [8]Block align(16) = @splat(@splat(0)),

    comptime {
        std.debug.assert(@sizeOf(LtHash) == 128 and @alignOf(LtHash) == 16);
    }

    // Both the XOF stream and the committed state use little-endian lanes.
    fn swapIfBig(self: *LtHash) void {
        if (builtin.cpu.arch.endian() == .big) {
            for (&self.blocks) |*block| block.* = @byteSwap(block.*);
        }
    }

    pub fn fromItem(item_bytes: []const u8) LtHash {
        var item: LtHash = undefined;
        Blake3.hash(item_bytes, std.mem.asBytes(&item.blocks), .{});
        item.swapIfBig();
        return item;
    }

    pub inline fn add(self: *LtHash, other: LtHash) void {
        inline for (&self.blocks, other.blocks) |*dst, src| dst.* +%= src;
    }

    pub inline fn remove(self: *LtHash, other: LtHash) void {
        inline for (&self.blocks, other.blocks) |*dst, src| dst.* -%= src;
    }

    pub fn update(self: *LtHash, old_item: []const u8, new_item: []const u8) void {
        self.remove(fromItem(old_item));
        self.add(fromItem(new_item));
    }

    pub fn finalize(self: LtHash) ContentId {
        var encoded = self;
        encoded.swapIfBig();
        return hashRaw(std.mem.asBytes(&encoded.blocks));
    }
};

test "LtHash permutation, association and replacement" {
    const a = LtHash.fromItem("a");
    const b = LtHash.fromItem("b");
    const c = LtHash.fromItem("c");
    var abc = a;
    abc.add(b);
    abc.add(c);
    var cab = c;
    cab.add(a);
    cab.add(b);
    try std.testing.expectEqualDeep(abc, cab);
    var bc = b;
    bc.add(c);
    var grouped = a;
    grouped.add(bc);
    try std.testing.expectEqualDeep(abc, grouped);
    abc.update("a", "d");
    bc.add(LtHash.fromItem("d"));
    try std.testing.expectEqual(bc.finalize(), abc.finalize());
    var stream: [128]u8 = undefined;
    Blake3.hash("a", &stream, .{});
    try std.testing.expectEqual(hashRaw(&stream), a.finalize());
}

test "LtHash exact inverse over 1000 items" {
    var sum: LtHash = .{};
    for (0..1000) |i| {
        const item = LtHash.fromItem(std.mem.asBytes(&i));
        const previous = sum;
        sum.add(item);
        var restored = sum;
        restored.remove(item);
        try std.testing.expectEqualDeep(previous, restored);
    }
}

test "LtHash benchmark single replacement in 1000 32-byte items" {
    if (builtin.mode != .fast) return;
    const Timestamp = std.Io.Clock.Timestamp;
    var items: [1000]ContentId = undefined;
    var replacements: [1000]ContentId = undefined;
    var digest: LtHash = .{};
    for (&items, &replacements, 0..) |*item, *replacement, i| {
        item.* = hashRaw(std.mem.asBytes(&i));
        replacement.* = hashRaw(item);
        digest.add(LtHash.fromItem(item));
    }
    const start = Timestamp.now(std.testing.io, .awake);
    for (&items, &replacements) |*item, *replacement| {
        digest.update(item, replacement);
        std.mem.doNotOptimizeAway(digest.finalize());
    }
    const mid = Timestamp.now(std.testing.io, .awake);
    for (&items, replacements) |*item, replacement| {
        item.* = replacement;
        std.mem.doNotOptimizeAway(hashRaw(std.mem.asBytes(&items)));
    }
    const end = Timestamp.now(std.testing.io, .awake);
    std.debug.print("LtHash update + finalize {d} ns/op, BLAKE3 1000 x 32 B {d} ns/op\n", .{
        @divTrunc(start.durationTo(mid).raw.nanoseconds, items.len),
        @divTrunc(mid.durationTo(end).raw.nanoseconds, items.len),
    });
}
