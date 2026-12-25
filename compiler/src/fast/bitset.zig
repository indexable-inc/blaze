//! A set of small numbers as one bit each. The size is fixed when it is made.
const std = @import("std");
const Allocator = std.mem.Allocator;

pub const Bitset = struct {
    words: []u64,
    bit_len: usize,

    pub fn init(allocator: Allocator, bit_len: usize) !Bitset {
        const bits: Bitset = .{
            .words = try allocator.alloc(u64, bit_len / 64 + @as(usize, @intFromBool(bit_len % 64 != 0))),
            .bit_len = bit_len,
        };
        bits.clearAll();
        return bits;
    }

    pub inline fn deinit(self: *Bitset, allocator: Allocator) void {
        allocator.free(self.words);
    }

    inline fn mask(self: Bitset, idx: usize) u64 {
        std.debug.assert(idx < self.bit_len);
        return @as(u64, 1) << @truncate(idx);
    }

    pub inline fn get(self: Bitset, idx: usize) bool {
        return self.words[idx / 64] & self.mask(idx) != 0;
    }

    pub inline fn set(self: Bitset, idx: usize) void {
        self.words[idx / 64] |= self.mask(idx);
    }

    pub inline fn clear(self: Bitset, idx: usize) void {
        self.words[idx / 64] &= ~self.mask(idx);
    }

    pub inline fn testAndSet(self: Bitset, idx: usize) bool {
        const old = self.get(idx);
        self.set(idx);
        return old;
    }

    pub inline fn clearAll(self: Bitset) void {
        @memset(self.words, 0);
    }

    pub inline fn popCount(self: Bitset) usize {
        var n: usize = 0;
        for (self.words) |word| n += @popCount(word);
        return n;
    }

    pub inline fn copyFrom(self: Bitset, src: Bitset) void {
        std.debug.assert(self.bit_len == src.bit_len);
        @memcpy(self.words, src.words);
    }
};

test "a bitset over many words" {
    const testing = std.testing;
    const a = testing.allocator;
    var bits = try Bitset.init(a, 4096);
    defer bits.deinit(a);
    var copy = try Bitset.init(a, 4096);
    defer copy.deinit(a);
    for (0..4096) |i| {
        try testing.expect(!bits.testAndSet(i));
        try testing.expect(bits.testAndSet(i));
    }
    copy.copyFrom(bits);
    bits.clearAll();
    copy.clear(63);
    try testing.expect(!copy.get(63) and copy.get(64));
    try testing.expectEqual(4095, copy.popCount());
    try testing.expectEqual(0, bits.popCount());
}
