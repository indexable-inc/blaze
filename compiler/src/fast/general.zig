//! The process's allocator, which can show what reads memory that nobody wrote: `rest` puts a byte of the caller's
//! choice into all that it gives out. Two processes with other bytes then differ wherever such a read reaches the
//! output, and not only when the system happened to give them other pages. For optimised builds: in a debug build
//! `Allocator` itself fills memory with 0xaa.
const std = @import("std");
const A = std.mem.Allocator;
const smp = std.heap.smp_allocator;
const mem = std.mem;

/// Set before the first thread starts, or never.
pub var rest: ?u8 = null;

pub const general: A = .{
    .ptr = undefined,
    .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free },
};

fn alloc(_: *anyopaque, len: usize, alignment: mem.Alignment, ra: usize) ?[*]u8 {
    const p = smp.vtable.alloc(smp.ptr, len, alignment, ra) orelse return null;
    if (rest) |byte| @memset(p[0..len], byte);
    return p;
}

fn resize(_: *anyopaque, old: []u8, alignment: mem.Alignment, len: usize, ra: usize) bool {
    if (!smp.vtable.resize(smp.ptr, old, alignment, len, ra)) return false;
    if (rest) |byte| if (len > old.len) @memset(old.ptr[old.len..len], byte);
    return true;
}

fn remap(_: *anyopaque, old: []u8, alignment: mem.Alignment, len: usize, ra: usize) ?[*]u8 {
    const p = smp.vtable.remap(smp.ptr, old, alignment, len, ra) orelse return null;
    if (rest) |byte| if (len > old.len) @memset(p[old.len..len], byte);
    return p;
}

fn free(_: *anyopaque, old: []u8, alignment: mem.Alignment, ra: usize) void {
    smp.vtable.free(smp.ptr, old, alignment, ra);
}

test "fast general fills all that it gives out" {
    const t = std.testing;
    rest = 0x5a;
    defer rest = null;
    // The raw calls: a debug build writes 0xaa over what `Allocator.alloc` got.
    for ([_]usize{ 3, 5000, 1 << 20 }) |n| {
        var memory = general.rawAlloc(n, .@"8", 0).?[0..n];
        try t.expect(mem.allEqual(u8, memory, 0x5a));
        @memset(memory, 1);
        if (general.rawRemap(memory, .@"8", 2 * n, 0)) |more| {
            memory = more[0 .. 2 * n];
            try t.expect(mem.allEqual(u8, memory[0..n], 1) and mem.allEqual(u8, memory[n..], 0x5a));
        }
        general.rawFree(memory, .@"8", 0);
    }
}
