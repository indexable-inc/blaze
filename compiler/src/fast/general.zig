//! The process's allocator, which can show what reads memory that nobody wrote: `rest` puts a byte of the caller's
//! choice into all that it gives out. Two processes with other bytes then differ wherever such a read reaches the
//! output, and not only when the system happened to give them other pages.
const std = @import("std");
const A = std.mem.Allocator;
const smp = std.heap.smp_allocator;

/// Set before the first thread starts, or never.
pub var rest: ?u8 = null;

pub const general: A = .{ .ptr = undefined, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };

fn alloc(_: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
    const p = smp.vtable.alloc(smp.ptr, len, alignment, ra) orelse return null;
    if (rest) |byte| @memset(p[0..len], byte);
    return p;
}

fn resize(_: *anyopaque, old: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) bool {
    if (!smp.vtable.resize(smp.ptr, old, alignment, len, ra)) return false;
    if (rest) |byte| if (len > old.len) @memset(old.ptr[old.len..len], byte);
    return true;
}

fn remap(_: *anyopaque, old: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) ?[*]u8 {
    const p = smp.vtable.remap(smp.ptr, old, alignment, len, ra) orelse return null;
    if (rest) |byte| if (len > old.len) @memset(p[old.len..len], byte);
    return p;
}

fn free(_: *anyopaque, old: []u8, alignment: std.mem.Alignment, ra: usize) void {
    smp.vtable.free(smp.ptr, old, alignment, ra);
}

test "fast general fills all that it gives out" {
    const t = std.testing;
    rest = 0x5a;
    defer rest = null;
    for ([_]usize{ 3, 5000, 1 << 20 }) |n| {
        var list = try general.alloc(u8, n);
        defer general.free(list);
        try t.expect(std.mem.allEqual(u8, list, 0x5a));
        @memset(list, 1);
        if (general.remap(list, 2 * n)) |more| {
            list = more;
            try t.expect(std.mem.allEqual(u8, list[0..n], 1) and std.mem.allEqual(u8, list[n..], 0x5a));
        }
    }
}
