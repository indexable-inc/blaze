//! Memory one thread reuses. Results leave it as copies of their exact size.
const std = @import("std");
const Alignment = std.mem.Alignment;
const A = std.mem.Allocator;
const MultiArrayList = std.MultiArrayList;

/// A copy with room for `spare` more rows.
pub fn exact(comptime T: type, keep: A, list: MultiArrayList(T), spare: usize) A.Error!MultiArrayList(T) {
    var out: MultiArrayList(T) = .empty;
    try out.setCapacity(keep, list.len + spare);
    out.len = list.len;
    const from = list.slice();
    const to = out.slice();
    inline for (comptime std.enums.values(MultiArrayList(T).Field)) |f| @memcpy(to.items(f), from.items(f));
    return out;
}

/// What a crate needs only while it is built.
pub const Lane = struct {
    scratch: Scratch,
    /// Tables that grow until the crate is finished. Reset between crates.
    work: @import("../fast/arena.zig"),

    pub fn init(child: A) Lane {
        return .{ .scratch = .init(child), .work = .init(child) };
    }

    /// Gives the memory back. The lane can be used again.
    pub fn release(l: *Lane) void {
        const child = l.scratch.child;
        l.deinit();
        l.* = .init(child);
    }

    pub fn deinit(l: *Lane) void {
        l.scratch.deinit();
        l.work.deinit();
    }
};

/// A stack. Take a mark, allocate, rewind: everything after the mark goes at once and its pages serve
/// the next user.
pub const Scratch = struct {
    child: A,
    chunks: std.ArrayList([]u8) = .empty,
    /// The current chunk and its used bytes. Later chunks are empty.
    top: Mark = .{},

    pub const Mark = struct { chunk: usize = 0, used: usize = 0 };
    const first_chunk = 1 << 18;

    pub fn init(child: A) Scratch {
        return .{ .child = child };
    }

    pub fn deinit(s: *Scratch) void {
        for (s.chunks.items) |c| s.child.free(c);
        s.chunks.deinit(s.child);
        s.* = undefined;
    }

    pub fn mark(s: *const Scratch) Mark {
        return s.top;
    }

    pub fn rewind(s: *Scratch, m: Mark) void {
        s.top = m;
    }

    pub fn allocator(s: *Scratch) A {
        return .{ .ptr = s, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, _: usize) ?[*]u8 {
        const s: *Scratch = @ptrCast(@alignCast(ctx));
        // A failed allocation leaves the mark where it was: the caller frees what it has.
        const before = s.top;
        while (s.top.chunk < s.chunks.items.len) : (s.top = .{ .chunk = s.top.chunk + 1 }) {
            if (s.take(len, alignment)) |p| return p;
        }
        const next = s.top;
        s.top = before;
        const n = s.chunks.items.len;
        const need = std.math.add(usize, len, alignment.toByteUnits()) catch return null;
        const size = @max(first_chunk, need, if (n == 0) 0 else 2 * s.chunks.items[n - 1].len);
        s.chunks.ensureUnusedCapacity(s.child, 1) catch return null;
        s.chunks.appendAssumeCapacity(s.child.alloc(u8, size) catch return null);
        s.top = next;
        return s.take(len, alignment).?;
    }

    fn take(s: *Scratch, len: usize, alignment: Alignment) ?[*]u8 {
        const chunk = s.chunks.items[s.top.chunk];
        const base = @intFromPtr(chunk.ptr);
        const start = alignment.forward(base + s.top.used) - base;
        if (start > chunk.len or len > chunk.len - start) return null;
        s.top.used = start + len;
        return chunk.ptr + start;
    }

    /// Only the newest allocation can change its length in place.
    fn resize(ctx: *anyopaque, memory: []u8, _: Alignment, len: usize, _: usize) bool {
        const s: *Scratch = @ptrCast(@alignCast(ctx));
        const chunk = s.chunks.items[s.top.chunk];
        // The chunk before can end where this one starts, so its last allocation ends there too while this one is
        // empty.
        if (memory.len > s.top.used or memory.ptr + memory.len != chunk.ptr + s.top.used) return len <= memory.len;
        const start = s.top.used - memory.len;
        if (len > chunk.len - start) return false;
        s.top.used = start + len;
        return true;
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, len: usize, ra: usize) ?[*]u8 {
        return if (resize(ctx, memory, alignment, len, ra)) memory.ptr else null;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        _ = resize(ctx, memory, alignment, 0, ra);
    }
};

test "rust.names scratch nests marks, grows in place and reuses its chunks" {
    const t = std.testing;
    var s: Scratch = .init(t.allocator);
    defer s.deinit();
    const a = s.allocator();
    const outer = try a.dupe(u8, "kept");
    for (0..3) |_| {
        const m = s.mark();
        defer s.rewind(m);
        var list: std.ArrayList(u64) = .empty;
        for (0..100_000) |i| try list.append(a, i);
        const inner = s.mark();
        _ = try a.alloc(u8, 3 << 20);
        s.rewind(inner);
        for (list.items, 0..) |x, i| try t.expectEqual(i, x);
    }
    try t.expectEqualStrings("kept", outer);
    try t.expect(s.chunks.items.len <= 4);
    try t.expectEqual(outer.len, s.top.used);
}

test "rust.names scratch can be used after memory ran out" {
    const t = std.testing;
    var failing: std.testing.FailingAllocator = .init(t.allocator, .{ .fail_index = 2 });
    var s: Scratch = .init(failing.allocator());
    defer s.deinit();
    const a = s.allocator();
    const kept = try a.dupe(u8, "kept");
    try t.expectError(error.OutOfMemory, a.alloc(u8, 1 << 20));
    a.free(kept);
    try t.expectEqual(0, s.top.used);
}

test "rust.names scratch frees what ends where the next chunk starts" {
    const t = std.testing;
    const room = try t.allocator.alloc(u8, 1 << 21);
    defer t.allocator.free(room);
    var fixed: std.heap.FixedBufferAllocator = .init(room);
    var s: Scratch = .init(fixed.allocator());
    defer s.deinit();
    const a = s.allocator();
    _ = try a.alloc(u8, Scratch.first_chunk - 1);
    const last = try a.alloc(u8, 1);
    a.free(try a.alloc(u8, 8));
    try t.expectEqual(s.chunks.items[1].ptr, last.ptr + last.len);
    a.free(last);
    try t.expectEqual(Scratch.Mark{ .chunk = 1 }, s.top);
}
