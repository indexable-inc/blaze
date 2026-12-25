//! Little-endian, 64-bit constant-evaluation memory. A pointer's bytes encode
//! only its offset. Its allocation identity must never become an integer.
const std = @import("std");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const math = std.math;

pub const Error = A.Error || error{
    AllocationTooLarge,
    ConstantCycle,
    ForeignStaticInConstant,
    MutableStaticInConstant,
    TooManyAllocations,
    InvalidAlignment,
    InvalidScalarWidth,
    UnknownAllocation,
    DanglingPointer,
    NotAllocationBase,
    OutOfBounds,
    Misaligned,
    Uninitialized,
    PointerAsInteger,
    PartialPointer,
    OverlappingCopy,
    ReadOnly,
    WriteThroughShared,
    InvalidHeapLayout,
    NotOnTheHeap,
    NotMadeGlobal,
};

pub const Pointer = struct {
    /// Zero denotes an integer address without provenance, including null.
    id: u32 = 0,
    offset: u64 = 0,
    /// It comes from a shared reference to a value without interior mutability, so nothing may write through it.
    shared: bool = false,

    /// Any address: only an access asks whether it is inside the allocation.
    pub fn wrapping(p: Pointer, delta: i64) Pointer {
        return .{ .id = p.id, .offset = p.offset +% @as(u64, @bitCast(delta)), .shared = p.shared };
    }
};

const Allocation = struct {
    start: usize,
    size: usize,
    alignment: u32,
    /// The top before this one.
    below: u32,
    state: enum { live, resting, dead } = .live,
    frozen: bool = false,
    /// The program asked for it, and it outlives the evaluation only when the program makes it global.
    heap: enum { no, own, global } = .no,
    /// Why it has an address and no value: a static still being evaluated, or one that another image holds.
    closed: ?Error = null,
};

// Tag each byte so that copying a packed pointer in pieces preserves it.
// Reading a pointer assembled from permuted bytes must still fail.
const plain: u32 = 0;
const uninitialized = math.maxInt(u32);
const max_id = (uninitialized >> 4) - 1;

fn pointerTag(p: Pointer, index: usize) u32 {
    return if (p.id == 0) plain else (p.id << 4) | (@as(u32, @intFromBool(p.shared)) << 3) | @as(u32, @intCast(index));
}

fn checkAlignment(alignment: u32) Error!void {
    if (alignment == 0 or alignment & (alignment - 1) != 0) return error.InvalidAlignment;
}

pub const Memory = struct {
    allocations: ArrayList(Allocation) = .empty,
    bytes: ArrayList(u8) = .empty,
    tags: ArrayList(u32) = .empty,
    /// The last allocation whose bytes are kept, or zero.
    top: u32 = 0,
    /// Places that only the running statement needs.
    temporaries: ArrayList(Pointer) = .empty,
    /// Where a number is built whose own local has no place.
    desk: Pointer = .{},
    /// Bytes of a pointer on the machine that the program is for.
    word: u8 = 8,

    pub fn deinit(self: *Memory, a: A) void {
        self.allocations.deinit(a);
        self.bytes.deinit(a);
        self.tags.deinit(a);
        self.temporaries.deinit(a);
        self.* = undefined;
    }

    pub fn alloc(self: *Memory, a: A, size: u64, alignment: u32) Error!Pointer {
        try checkAlignment(alignment);
        if (self.allocations.items.len >= max_id) return error.TooManyAllocations;
        const bound = math.maxInt(usize) / @sizeOf(u32);
        if (size > bound - self.bytes.items.len) return error.AllocationTooLarge;
        const len: usize = @intCast(size);
        try self.allocations.ensureUnusedCapacity(a, 1);
        try self.bytes.ensureUnusedCapacity(a, len);
        try self.tags.ensureUnusedCapacity(a, len);
        self.allocations.appendAssumeCapacity(.{
            .start = self.bytes.items.len,
            .size = len,
            .alignment = alignment,
            .below = self.top,
        });
        self.top = @intCast(self.allocations.items.len);
        _ = self.bytes.addManyAsSliceAssumeCapacity(len);
        @memset(self.tags.addManyAsSliceAssumeCapacity(len), uninitialized);
        return .{ .id = self.top };
    }

    fn allocation(self: *const Memory, p: Pointer) Error!Allocation {
        if (p.id == 0 or p.id > self.allocations.items.len) return error.UnknownAllocation;
        const info = self.allocations.items[p.id - 1];
        if (info.state != .live) return error.DanglingPointer;
        return info;
    }

    pub fn temporary(self: *Memory, a: A, size: u64, alignment: u32) Error!Pointer {
        try self.temporaries.ensureUnusedCapacity(a, 1);
        const p = try self.alloc(a, size, alignment);
        self.temporaries.appendAssumeCapacity(p);
        return p;
    }

    /// The statement is over.
    pub fn sweep(self: *Memory) Error!void {
        while (self.temporaries.pop()) |p| try self.free(p);
    }

    /// Room for any number, without a value. The next call takes it away. One at the bottom, made by the first
    /// call, keeps nothing above it from going.
    pub fn number(self: *Memory, a: A) Error!Pointer {
        if (self.desk.id == 0) {
            self.desk = try self.alloc(a, 16, 16);
        } else {
            @memset(self.tags.items[self.allocations.items[self.desk.id - 1].start..][0..16], uninitialized);
        }
        return self.desk;
    }

    pub fn free(self: *Memory, p: Pointer) Error!void {
        try self.rest(p);
        self.release(p);
    }

    /// Ends the lifetime and keeps the place for `wake`. Only for one that no pointer was taken to:
    /// a saved pointer would come alive again.
    pub fn rest(self: *Memory, p: Pointer) Error!void {
        const info = try self.allocation(p);
        if (p.offset != 0) return error.NotAllocationBase;
        if (info.frozen) return error.ReadOnly;
        self.allocations.items[p.id - 1].state = .resting;
    }

    /// Begins another lifetime, without a value.
    pub fn wake(self: *Memory, p: Pointer) void {
        const info = &self.allocations.items[p.id - 1];
        std.debug.assert(info.state == .resting);
        info.state = .live;
        @memset(self.tags.items[info.start..][0..info.size], uninitialized);
    }

    /// Reuse stack storage, never identities. A saved pointer must stay dead.
    pub fn release(self: *Memory, p: Pointer) void {
        self.allocations.items[p.id - 1].state = .dead;
        while (self.top != 0) {
            const last = self.allocations.items[self.top - 1];
            if (last.state != .dead) return;
            self.bytes.items.len = last.start;
            self.tags.items.len = last.start;
            self.top = last.below;
        }
    }

    pub fn heap(self: *Memory, a: A, size: u64, alignment: u32) Error!Pointer {
        const p = try self.alloc(a, size, alignment);
        self.allocations.items[p.id - 1].heap = .own;
        return p;
    }

    pub fn origin(self: *const Memory, id: u32) Error!@FieldType(Allocation, "heap") {
        return (try self.allocation(.{ .id = id })).heap;
    }

    pub fn unheap(self: *Memory, p: Pointer, size: u64, alignment: u32) Error!void {
        const info = try self.allocation(p);
        if (p.offset != 0 or info.heap != .own) return error.NotOnTheHeap;
        if (info.size != size or info.alignment != alignment) return error.InvalidHeapLayout;
        try self.free(p);
    }

    /// Nothing writes to it from here on, and the constant may keep it.
    pub fn publish(self: *Memory, p: Pointer) Error!void {
        const info = try self.allocation(p);
        if (p.offset != 0 or info.heap != .own) return error.NotOnTheHeap;
        self.allocations.items[p.id - 1].heap = .global;
        self.allocations.items[p.id - 1].frozen = true;
    }

    pub fn freeze(self: *Memory, p: Pointer) Error!void {
        _ = try self.allocation(p);
        if (p.offset != 0) return error.NotAllocationBase;
        self.allocations.items[p.id - 1].frozen = true;
    }

    /// Whether some pointer may still write there.
    pub fn writable(self: *const Memory, p: Pointer) bool {
        return !p.shared and
            p.id != 0 and
            p.id <= self.allocations.items.len and
            !self.allocations.items[p.id - 1].frozen;
    }

    /// Both ends of an in-bounds offset may point one byte past the allocation.
    pub fn offset(self: *const Memory, p: Pointer, delta: i64) Error!Pointer {
        const info = try self.allocation(p);
        const end = @as(i128, p.offset) + delta;
        if (p.offset > info.size or end < 0 or end > info.size) return error.OutOfBounds;
        return .{ .id = p.id, .offset = @intCast(end), .shared = p.shared };
    }

    /// Whether two addresses are the same in every program that could hold them, or null when only the program can say.
    pub fn same(self: *const Memory, p: Pointer, q: Pointer) ?bool {
        if (p.id == 0 and q.id == 0) return p.offset == q.offset;
        if (p.id != 0 and q.id != 0) {
            const x = self.allocations.items[p.id - 1];
            // A function and a vtable have no bytes here, and a program may hold each twice, at any distance.
            if (p.id == q.id) return if (x.size == 0) null else p.offset == q.offset;
            const both: u64 = @min(x.alignment, self.allocations.items[q.id - 1].alignment);
            return if (p.offset % both != q.offset % both) false else null;
        }
        // An address is `n` exactly when what lies `n` before it is null. No allocation has null in it or at its end.
        const to = if (p.id != 0) p else q;
        const at = to.offset -% (if (p.id != 0) q else p).offset;
        const info = self.allocations.items[to.id - 1];
        // Another image may leave out what it is asked for.
        if (info.closed) |why| if (why == error.ForeignStaticInConstant) return null;
        return if (at <= info.size or at % info.alignment != 0) false else null;
    }

    fn access(self: *const Memory, p: Pointer, size: u64, alignment: u32, writing: bool) Error!usize {
        try checkAlignment(alignment);
        const info = try self.allocation(p);
        if (p.offset > info.size or size > info.size - p.offset) return error.OutOfBounds;
        if (info.alignment < alignment or p.offset % alignment != 0) return error.Misaligned;
        if (writing and size != 0) {
            if (info.frozen) return error.ReadOnly;
            if (p.shared) return error.WriteThroughShared;
        }
        if (size != 0) if (info.closed) |why| return why;
        return info.start + @as(usize, @intCast(p.offset));
    }

    pub fn uninit(self: *Memory, p: Pointer, size: u64) Error!void {
        const pos = try self.access(p, size, 1, true);
        @memset(self.tags.items[pos..][0..@intCast(size)], uninitialized);
    }

    pub fn immutable(self: *Memory, a: A, bytes: []const u8, alignment: u32) Error!Pointer {
        const base = try self.initialized(a, bytes, alignment);
        try self.freeze(base);
        return base;
    }

    /// A place to point at, with nothing to read or write.
    pub fn closed(self: *Memory, a: A, size: u64, alignment: u32, why: Error) Error!Pointer {
        const base = try self.alloc(a, size, alignment);
        self.allocations.items[base.id - 1].closed = why;
        return base;
    }

    pub fn initialized(self: *Memory, a: A, bytes: []const u8, alignment: u32) Error!Pointer {
        const base = try self.alloc(a, bytes.len, alignment);
        const pos = try self.access(base, bytes.len, alignment, true);
        @memcpy(self.bytes.items[pos..][0..bytes.len], bytes);
        @memset(self.tags.items[pos..][0..bytes.len], plain);
        return base;
    }

    pub fn write(self: *Memory, p: Pointer, size: u8, alignment: u32, bits: u128) Error!void {
        if (size > 16) return error.InvalidScalarWidth;
        const pos = try self.access(p, size, alignment, true);
        var encoded: [16]u8 = undefined;
        std.mem.writeInt(u128, &encoded, bits, .little);
        @memcpy(self.bytes.items[pos..][0..size], encoded[0..size]);
        @memset(self.tags.items[pos..][0..size], plain);
    }

    pub fn read(self: *const Memory, p: Pointer, size: u8, alignment: u32) Error!u128 {
        if (size > 16) return error.InvalidScalarWidth;
        const pos = try self.access(p, size, alignment, false);
        for (self.tags.items[pos..][0..size]) |tag| {
            if (tag == uninitialized) return error.Uninitialized;
            if (tag != plain) return error.PointerAsInteger;
        }
        var encoded: [16]u8 = @splat(0);
        @memcpy(encoded[0..size], self.bytes.items[pos..][0..size]);
        return std.mem.readInt(u128, &encoded, .little);
    }

    /// A number is read whole: a pointer in it, or a byte without a value, is a fault even if nobody uses the result.
    pub fn numeric(self: *const Memory, p: Pointer, size: u64, alignment: u32) Error!void {
        _ = try self.plainBytes(p, size, alignment);
    }

    /// Borrowed until the next write or allocation.
    pub fn plainBytes(self: *const Memory, p: Pointer, size: u64, alignment: u32) Error![]const u8 {
        const pos = try self.access(p, size, alignment, false);
        for (self.tags.items[pos..][0..@intCast(size)]) |tag| {
            if (tag != plain) return if (tag == uninitialized) error.Uninitialized else error.PointerAsInteger;
        }
        return self.bytes.items[pos..][0..@intCast(size)];
    }

    /// `distance`: it counts from an allocation, and may be before it.
    pub fn readWord(bytes: []const u8, distance: bool) u64 {
        if (bytes.len == 8) return std.mem.readInt(u64, bytes[0..8], .little);
        const n = std.mem.readInt(u32, bytes[0..4], .little);
        return if (distance) @bitCast(@as(i64, @as(i32, @bitCast(n)))) else n;
    }

    pub fn writePointer(self: *Memory, p: Pointer, alignment: u32, value: Pointer) Error!void {
        const pos = try self.access(p, self.word, alignment, true);
        // A raw pointer can be dangling. Only dereferencing checks liveness.
        if (value.id > self.allocations.items.len) return error.UnknownAllocation;
        var encoded: [8]u8 = undefined;
        std.mem.writeInt(u64, &encoded, value.offset, .little);
        @memcpy(self.bytes.items[pos..][0..self.word], encoded[0..self.word]);
        for (self.tags.items[pos..][0..self.word], 0..) |*tag, i| tag.* = pointerTag(value, i);
    }

    pub fn readPointer(self: *const Memory, p: Pointer, alignment: u32) Error!Pointer {
        const pos = try self.access(p, self.word, alignment, false);
        const first = self.tags.items[pos];
        const made: Pointer = .{ .id = first >> 4, .shared = first & 8 != 0 };
        for (self.tags.items[pos..][0..self.word], 0..) |tag, i| {
            if (tag == uninitialized) return error.Uninitialized;
            if (tag != pointerTag(made, i)) return error.PartialPointer;
        }
        return .{
            .id = made.id,
            .shared = made.shared,
            .offset = readWord(self.bytes.items[pos..][0..self.word], made.id != 0),
        };
    }

    /// An allocation's contents: its bytes, the ranges without a value, and its whole pointers.
    pub const Contents = struct {
        bytes: []const u8,
        alignment: u32,
        undef: []const Span,
        pointers: []const Link,

        pub const Span = struct { start: u32, len: u32 };
        pub const Link = struct { offset: u32, target: u32 };
    };

    /// The bytes are borrowed until the next allocation. The two lists belong to the caller. Bytes without a value
    /// become zero: a program holds them, and what this process had there would change with each run.
    pub fn contents(self: *Memory, a: A, id: u32) Error!Contents {
        const info = try self.allocation(.{ .id = id });
        if (info.size > math.maxInt(u32)) return error.AllocationTooLarge;
        var undef: ArrayList(Contents.Span) = .empty;
        errdefer undef.deinit(a);
        var pointers: ArrayList(Contents.Link) = .empty;
        errdefer pointers.deinit(a);
        const tags = self.tags.items[info.start..][0..info.size];
        var i: usize = 0;
        while (i < tags.len) {
            if (tags[i] == plain) {
                i += 1;
                continue;
            }
            const start = i;
            if (tags[i] == uninitialized) {
                while (i < tags.len and tags[i] == uninitialized) i += 1;
                @memset(self.bytes.items[info.start..][start..i], 0);
                try undef.append(a, .{ .start = @intCast(start), .len = @intCast(i - start) });
                continue;
            }
            if (tags.len - i < self.word) return error.PartialPointer;
            const p = try self.readPointer(.{ .id = id, .offset = i }, 1);
            try pointers.append(a, .{ .offset = @intCast(i), .target = p.id });
            i += self.word;
        }
        const spans = try undef.toOwnedSlice(a);
        errdefer a.free(spans);
        return .{
            .bytes = self.bytes.items[info.start..][0..info.size],
            .alignment = info.alignment,
            .undef = spans,
            .pointers = try pointers.toOwnedSlice(a),
        };
    }

    pub fn fill(self: *Memory, dest: Pointer, size: u64, alignment: u32, byte: u8) Error!void {
        const at = try self.access(dest, size, alignment, true);
        @memset(self.bytes.items[at..][0..@intCast(size)], byte);
        @memset(self.tags.items[at..][0..@intCast(size)], plain);
    }

    /// Untyped copies include padding, uninitialized bytes and relocations.
    pub fn copy(
        self: *Memory,
        dest: Pointer,
        src: Pointer,
        size: u64,
        alignment: u32,
        nonoverlapping: bool,
    ) Error!void {
        const from = try self.access(src, size, alignment, false);
        const to = try self.access(dest, size, alignment, true);
        const len: usize = @intCast(size);
        if (nonoverlapping and from < to + len and to < from + len) return error.OverlappingCopy;
        @memmove(self.bytes.items[to..][0..len], self.bytes.items[from..][0..len]);
        @memmove(self.tags.items[to..][0..len], self.tags.items[from..][0..len]);
    }
};

test "rust.code memory integer widths, bounds, lifetime and immutable data" {
    const t = std.testing;
    var mem: Memory = .{};
    defer mem.deinit(t.allocator);
    try t.expectError(error.InvalidAlignment, mem.alloc(t.allocator, 8, 0));
    try t.expectError(error.InvalidAlignment, mem.alloc(t.allocator, 8, 3));
    try t.expectError(error.AllocationTooLarge, mem.alloc(t.allocator, math.maxInt(u64), 1));
    const base = try mem.alloc(t.allocator, 16, 16);
    const end = try mem.offset(base, 16);
    try t.expectEqual(base, try mem.offset(end, -16));
    try t.expectError(error.OutOfBounds, mem.offset(end, 1));
    try t.expectError(error.OutOfBounds, mem.offset(base, math.minInt(i64)));
    try t.expectError(error.OutOfBounds, mem.uninit(end, math.maxInt(u64)));
    try t.expectError(error.OutOfBounds, mem.read(end, 1, 1));
    try t.expectError(error.InvalidScalarWidth, mem.read(base, 17, 1));
    try t.expectError(error.InvalidScalarWidth, mem.write(base, 17, 1, 0));
    try t.expectError(error.Misaligned, mem.write(try mem.offset(base, 1), 2, 2, 0));
    try t.expectError(error.Misaligned, mem.read(base, 8, 32));
    try t.expectError(error.NotAllocationBase, mem.free(end));
    const bits: u128 = 0xfedcba98765432100123456789abcdef;
    inline for (.{ 1, 2, 4, 8, 16 }) |size| {
        try mem.uninit(base, 16);
        try t.expectError(error.Uninitialized, mem.read(base, size, size));
        try mem.write(base, size, size, bits);
        try t.expectEqual(bits & math.maxInt(@Int(.unsigned, size * 8)), try mem.read(base, size, size));
        try t.expectEqual(0xef, try mem.read(base, 1, 1));
        try t.expectEqual(bits >> (8 * (size - 1)) & 255, try mem.read(try mem.offset(base, size - 1), 1, 1));
    }
    try mem.free(base);
    const replacement = try mem.alloc(t.allocator, 16, 16);
    try t.expectError(error.DanglingPointer, mem.free(base));
    try t.expectError(error.DanglingPointer, mem.read(base, 1, 1));
    try t.expectError(error.Uninitialized, mem.read(replacement, 1, 1));
    try mem.write(replacement, 8, 8, 42);
    try mem.freeze(replacement);
    try t.expectEqual(42, try mem.read(replacement, 8, 8));
    try t.expectError(error.ReadOnly, mem.free(replacement));
    try t.expectError(error.ReadOnly, mem.uninit(replacement, 1));
    try t.expectError(error.ReadOnly, mem.write(replacement, 1, 1, 0));
}

test "rust.code memory packed relocations, split copies and overlapping moves" {
    const t = std.testing;
    var mem: Memory = .{};
    defer mem.deinit(t.allocator);
    const base = try mem.alloc(t.allocator, 32, 8);
    const packed_ptr = try mem.offset(base, 1);
    const target = try mem.alloc(t.allocator, 8, 4);
    const interior = try mem.offset(target, 4);
    try mem.write(interior, 4, 4, 123);
    try mem.writePointer(packed_ptr, 1, interior);
    try t.expectError(error.PointerAsInteger, mem.read(packed_ptr, 1, 1));
    const dest = try mem.offset(base, 16);
    try mem.write(dest, 8, 8, 0);
    try t.expectEqual(Pointer{}, try mem.readPointer(dest, 8));
    try t.expectError(error.UnknownAllocation, mem.read(try mem.readPointer(dest, 8), 1, 1));
    try mem.copy(dest, packed_ptr, 4, 1, true);
    try t.expectError(error.PartialPointer, mem.readPointer(dest, 8));
    try mem.copy(try mem.offset(dest, 4), packed_ptr, 4, 1, true);
    try t.expectError(error.PartialPointer, mem.readPointer(dest, 8));
    try mem.copy(try mem.offset(dest, 4), try mem.offset(packed_ptr, 4), 4, 1, true);
    try t.expectEqual(interior, try mem.readPointer(dest, 8));
    try t.expectEqual(123, try mem.read(try mem.readPointer(dest, 8), 4, 4));
    try t.expectError(error.OverlappingCopy, mem.copy(base, packed_ptr, 8, 1, true));
    try mem.copy(base, packed_ptr, 9, 1, false);
    try t.expectEqual(interior, try mem.readPointer(base, 8));
    try t.expectError(error.Uninitialized, mem.read(try mem.offset(base, 8), 1, 1));
    try mem.copy(packed_ptr, base, 8, 1, false);
    try t.expectEqual(interior, try mem.readPointer(packed_ptr, 1));
    try mem.write(try mem.offset(packed_ptr, 3), 1, 1, 0);
    try t.expectError(error.PartialPointer, mem.readPointer(packed_ptr, 1));
    try mem.free(target);
    try t.expectEqual(interior, try mem.readPointer(dest, 8));
    try t.expectError(error.DanglingPointer, mem.read(try mem.readPointer(dest, 8), 4, 4));
}

test "rust.code memory a resting place wakes empty and stack storage returns in any order" {
    const t = std.testing;
    var mem: Memory = .{};
    defer mem.deinit(t.allocator);
    const local = try mem.alloc(t.allocator, 8, 8);
    try mem.write(local, 8, 8, 7);
    try mem.rest(local);
    try t.expectError(error.DanglingPointer, mem.read(local, 8, 8));
    const above = try mem.alloc(t.allocator, 4, 4);
    try mem.free(above);
    try t.expectEqual(8, mem.bytes.items.len);
    mem.wake(local);
    try t.expectError(error.Uninitialized, mem.read(local, 8, 8));
    const kept = try mem.alloc(t.allocator, 16, 8);
    try mem.free(local);
    try t.expectEqual(24, mem.bytes.items.len);
    try mem.free(kept);
    try t.expectEqual(0, mem.bytes.items.len);
}

test "rust.code memory contents hold nothing of this process where there is no value" {
    const t = std.testing;
    var mem: Memory = .{};
    defer mem.deinit(t.allocator);
    const p = try mem.alloc(t.allocator, 8, 1);
    try mem.fill(p, 8, 1, 0xaa);
    try mem.uninit(try mem.offset(p, 2), 3);
    const found = try mem.contents(t.allocator, p.id);
    defer t.allocator.free(found.undef);
    defer t.allocator.free(found.pointers);
    try t.expectEqualSlices(u8, &.{ 0xaa, 0xaa, 0, 0, 0, 0xaa, 0xaa, 0xaa }, found.bytes);
    try t.expectEqualSlices(Memory.Contents.Span, &.{.{ .start = 2, .len = 3 }}, found.undef);
}

test "rust.code memory failed reservations never publish an allocation" {
    const t = std.testing;
    for (0..3) |fail| {
        var failing = t.FailingAllocator.init(t.allocator, .{ .fail_index = fail });
        const a = failing.allocator();
        var mem: Memory = .{};
        defer mem.deinit(a);
        try t.expectError(error.OutOfMemory, mem.alloc(a, 64, 8));
        try t.expectEqual(0, mem.allocations.items.len);
        try t.expectEqual(0, mem.bytes.items.len);
        try t.expectEqual(0, mem.tags.items.len);
        failing.fail_index = math.maxInt(usize);
        const p = try mem.alloc(a, 64, 8);
        try t.expectEqual(1, p.id);
        try t.expectError(error.Uninitialized, mem.read(p, 8, 8));
        try mem.writePointer(p, 8, p);
        try t.expectEqual(p, try mem.readPointer(p, 8));
    }
}

test "rust.code memory says whether two addresses are the same only where every program agrees" {
    const t = std.testing;
    var memory: Memory = .{};
    defer memory.deinit(t.allocator);
    const x = try memory.alloc(t.allocator, 8, 4);
    const y = try memory.alloc(t.allocator, 8, 8);
    const empty = try memory.alloc(t.allocator, 0, 1);
    const foreign = try memory.closed(t.allocator, 8, 8, error.ForeignStaticInConstant);
    const nil: Pointer = .{};
    for ([_]struct { Pointer, Pointer, ?bool }{
        .{ nil, nil, true },
        .{ nil, .{ .offset = 8 }, false },
        .{ x, nil, false },
        .{ x.wrapping(8), nil, false },
        .{ x.wrapping(9), nil, false },
        .{ x.wrapping(12), nil, null },
        .{ x.wrapping(-4), nil, null },
        .{ x, .{ .offset = 1 }, false },
        .{ x, .{ .offset = 64 }, null },
        .{ empty, nil, false },
        .{ foreign, nil, null },
        .{ x, x, true },
        .{ x, x.wrapping(4), false },
        .{ empty, empty, null },
        .{ empty, empty.wrapping(4), null },
        .{ x, y, null },
        .{ x.wrapping(1), y, false },
        .{ x.wrapping(4), y, null },
    }) |case| {
        try t.expectEqual(case[2], memory.same(case[0], case[1]));
        try t.expectEqual(case[2], memory.same(case[1], case[0]));
    }
}

test "rust.code memory zero-sized allocations retain alignment and distinct lifetimes" {
    const t = std.testing;
    var mem: Memory = .{};
    defer mem.deinit(t.allocator);
    const empty = try mem.alloc(t.allocator, 0, 8);
    const another = try mem.alloc(t.allocator, 0, 1);
    try t.expect(empty.id != another.id);
    try mem.copy(empty, empty, 0, 8, true);
    try t.expectError(error.Misaligned, mem.copy(another, empty, 0, 8, true));
    try t.expectError(error.OutOfBounds, mem.offset(empty, 1));
    try t.expectError(error.OutOfBounds, mem.write(empty, 1, 1, 0));
    const slot = try mem.alloc(t.allocator, 8, 8);
    try mem.writePointer(slot, 8, empty);
    try mem.free(empty);
    try t.expectEqual(empty, try mem.readPointer(slot, 8));
    try t.expectError(error.DanglingPointer, mem.offset(empty, 0));
    try t.expectEqual(another, try mem.offset(another, 0));
    try mem.writePointer(slot, 8, .{ .offset = 0xfee });
    try t.expectEqual(0xfee, try mem.read(slot, 8, 8));
    try t.expectError(error.UnknownAllocation, mem.read(try mem.readPointer(slot, 8), 1, 1));
    try mem.writePointer(slot, 8, another);
    try t.expectError(error.OutOfBounds, mem.read(try mem.readPointer(slot, 8), 1, 1));
}
