//! Per-lane allocator. Metadata is never guest writable. Reclaim the top
//! immediately and the remaining high-water prefix at the test boundary.
const std = @import("std");
pub const offset = 0x100000;
pub const capacity = 4 * 1024 * 1024;
pub const Call = enum(u16) { allocate = 1, free, reallocate };
pub const Heap = struct {
    bytes: []u8,
    end: usize = 0,
    blocks: [4096]Block = undefined,
    count: usize = 0,
    const Block = struct { start: usize, len: usize };
    pub fn reset(h: *Heap) void {
        @memset(h.bytes[0..h.end], 0);
        h.end = 0;
        h.count = 0;
    }
    fn allocate(h: *Heap, size: usize) ?usize {
        if (h.count >= h.blocks.len or size > h.bytes.len - h.end) return null;
        const next = std.mem.alignForward(usize, h.end + @max(1, size), 16);
        if (next > h.bytes.len) return null;
        const start = h.end;
        h.blocks[h.count] = .{ .start = start, .len = size };
        h.count += 1;
        h.end = next;
        @memset(h.bytes[start..next], 0);
        return @intFromPtr(h.bytes.ptr) + start;
    }
    pub fn invoke(h: *Heap, id: u64, arg: usize, len: usize) ?usize {
        if (id == @backingInt(Call.allocate)) return h.allocate(arg);
        if (id != @backingInt(Call.free) and id != @backingInt(Call.reallocate)) return null;
        if (arg == 0 and id == @backingInt(Call.free)) return 0;
        const start = arg -% @intFromPtr(h.bytes.ptr);
        if (start >= h.end) return null;
        var i = h.count;
        while (i != 0) {
            i -= 1;
            const block = h.blocks[i];
            if (block.start != start) continue;
            var result: usize = 0;
            if (id == @backingInt(Call.reallocate)) {
                result = h.allocate(len) orelse return null;
                const bytes = @min(len, block.len);
                @memcpy(h.bytes[result - @intFromPtr(h.bytes.ptr) ..][0..bytes], h.bytes[start..][0..bytes]);
            }
            h.blocks[i].start = std.math.maxInt(usize);
            if (i + 1 == h.count) {
                @memset(h.bytes[start..h.end], 0);
                h.end = start;
                h.count -= 1;
            }
            return result;
        }
        return null;
    }
};
test "e2e_tests. Guest heap rejects wrapped ranges, interior pointers and stale frees" {
    var buf: [64]u8 = undefined;
    var h = Heap{ .bytes = &buf };
    const t = std.testing;
    try t.expect(h.invoke(1, std.math.maxInt(usize), 0) == null);
    const p = h.invoke(1, 16, 0).?;
    buf[0] = 42;
    try t.expect(h.invoke(2, p + 1, 0) == null);
    const q = h.invoke(3, p, 24).?;
    try t.expectEqual(42, buf[q - p]);
    try t.expect(h.invoke(2, p, 0) == null);
    h.reset();
    try t.expectEqual(0, buf[q - p]);
    try t.expect(h.invoke(2, q, 0) == null);
}
