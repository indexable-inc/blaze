//! An allocator with a limit that many threads share. The backing allocator must itself support concurrent calls. The
//! requested bytes, including outstanding reservations, are charged before it is asked.
const std = @import("std");

pub const Budget = struct {
    const Atomic = std.atomic.Value;
    const Allocator = std.mem.Allocator;
    const Alignment = std.mem.Alignment;

    backing: Allocator,
    limit: usize,
    live: Atomic(usize) = .init(0),
    high: Atomic(usize) = .init(0),
    denied: Atomic(bool) = .init(false),
    /// What the memory is for now, and what gets no more of it. Another thread can so end work that asks for memory,
    /// and not the work that comes after it. 0: nothing.
    turn: Atomic(u32) = .init(0),
    stopped: Atomic(u32) = .init(0),

    pub fn init(backing: Allocator, limit: usize) Budget {
        return .{ .backing = backing, .limit = limit };
    }

    pub fn allocator(self: *Budget) Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    pub fn used(self: *const Budget) usize {
        return self.live.load(.monotonic);
    }

    pub fn peak(self: *const Budget) usize {
        return self.high.load(.monotonic);
    }

    pub fn exceeded(self: *const Budget) bool {
        return self.denied.load(.monotonic);
    }

    /// Begins the work `turn`. What was refused before it is forgotten.
    pub fn begin(self: *Budget, turn: u32) void {
        self.high.store(self.used(), .monotonic);
        self.denied.store(false, .monotonic);
        self.turn.store(turn, .monotonic);
    }

    pub fn stop(self: *Budget, turn: u32) void {
        self.stopped.store(turn, .monotonic);
    }

    fn reserve(self: *Budget, bytes: usize) bool {
        if (bytes == 0) return true;
        const stopped = self.stopped.load(.monotonic);
        var old = self.used();
        while ((stopped == 0 or stopped != self.turn.load(.monotonic)) and bytes <= self.limit - old) {
            const next = old + bytes;
            old = self.live.cmpxchgWeak(old, next, .monotonic, .monotonic) orelse {
                if (next > self.peak()) _ = self.high.fetchMax(next, .monotonic);
                return true;
            };
        }
        self.denied.store(true, .monotonic);
        return false;
    }

    fn release(self: *Budget, bytes: usize) void {
        if (bytes != 0) _ = self.live.fetchSub(bytes, .monotonic);
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len)) return null;
        return self.backing.rawAlloc(len, alignment, ra) orelse {
            self.release(len);
            return null;
        };
    }

    fn resize(ctx: *anyopaque, buf: []u8, alignment: Alignment, len: usize, ra: usize) bool {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len -| buf.len)) return false;
        const ok = self.backing.rawResize(buf, alignment, len, ra);
        self.release(if (ok) buf.len -| len else len -| buf.len);
        return ok;
    }

    fn remap(ctx: *anyopaque, buf: []u8, alignment: Alignment, len: usize, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len -| buf.len)) return null;
        const ptr = self.backing.rawRemap(buf, alignment, len, ra);
        self.release(if (ptr != null) buf.len -| len else len -| buf.len);
        return ptr;
    }

    fn free(ctx: *anyopaque, buf: []u8, alignment: Alignment, ra: usize) void {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        self.backing.rawFree(buf, alignment, ra);
        self.release(buf.len);
    }
};

test "rust.session shared allocation budget charges only growth and restores failed reservations" {
    const t = std.testing;
    var storage: [16]u8 = undefined;
    var fixed = std.heap.FixedBufferAllocator.init(&storage);
    var budget = Budget.init(fixed.allocator(), 16);
    const first = budget.allocator();
    const second = budget.allocator();
    var left = try first.alloc(u8, 4);
    const right = try second.alloc(u8, 4);
    try t.expect(!first.resize(left, 8));
    try t.expect(first.remap(left, 8) == null);
    try t.expectEqual(8, budget.used());
    try t.expect(!budget.exceeded());
    second.free(right);
    try t.expect(first.resize(left, 16));
    left = left.ptr[0..16];
    try t.expectError(error.OutOfMemory, second.alloc(u8, 1));
    try t.expect(!first.resize(left, 17));
    try t.expect(first.remap(left, 17) == null);
    try t.expect(budget.exceeded());
    try t.expectEqual(16, budget.used());
    left = first.remap(left, 8).?;
    try t.expectEqual(8, budget.used());
    left = first.remap(left, 12).?;
    try t.expectEqual(12, budget.used());
    try t.expect(first.resize(left, 2));
    first.free(left[0..2]);
    try t.expectEqual(0, budget.used());
    try t.expectEqual(16, budget.peak());
    budget.begin(1);
    budget.stop(1);
    try t.expectError(error.OutOfMemory, second.alloc(u8, 1));
    try t.expect(budget.exceeded());
    budget.begin(2);
    try t.expect(!budget.exceeded());
    second.free(try second.alloc(u8, 1));

    var roomy = Budget.init(fixed.allocator(), std.math.maxInt(usize));
    const a = roomy.allocator();
    try t.expectError(error.OutOfMemory, a.alloc(u8, 17));
    try t.expectEqual(0, roomy.used());
    try t.expect(!roomy.exceeded());
    const byte = try a.alloc(u8, 1);
    try t.expect(a.rawAlloc(std.math.maxInt(usize), .@"1", 0) == null);
    try t.expect(roomy.exceeded());
    try t.expectEqual(1, roomy.used());
    a.free(byte);
}
