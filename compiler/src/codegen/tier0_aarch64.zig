const std = @import("std");

const executable = @import("executable_memory.zig");

/// The caller owns the whole page-rounded mapping and releases it with os_fast.unmapPages.
pub fn mapJitSlab(size: usize) ![]align(std.heap.page_size_min) u8 {
    if (!executable.live) return error.UnsupportedPlatform;
    if (size == 0) return error.EmptyImage;
    const page = std.heap.pageSize();
    if (size > std.math.maxInt(usize) - (page - 1)) return error.Overflow;
    const padded = size + (page - 1);
    return executable.map(padded & ~(page - 1), .slots);
}

/// Caller owns dst and enters with JIT writes disabled. Publish the
/// copied range before making its entry pointer visible.
pub fn publishJitBytes(dst: []u8, bytes: []const u8) void {
    executable.publish(dst[0..bytes.len], bytes);
}

/// Return the populated range. munmap rounds up to the whole mapping.
pub fn loadJitBytes(bytes: []const u8) ![]align(std.heap.page_size_min) u8 {
    const mem = try mapJitSlab(bytes.len);
    publishJitBytes(mem, bytes);
    return mem[0..bytes.len];
}

/// Executes trusted code in-process. The entry must follow the C ABI, including
/// returning via LR. This does not install an SFI return gate or a slot table.
pub fn runJitRaw(code: []const u32, arg0: u64, arg1: u64, arg2: u64) !u64 {
    if (!executable.live) return error.UnsupportedPlatform;
    const bytes = std.mem.sliceAsBytes(code);
    const mem = try loadJitBytes(bytes);
    defer @import("../fast/os_fast.zig").unmapPages(mem);
    const entry: *const fn (u64, u64, u64) callconv(.c) u64 = @ptrCast(mem.ptr);
    return entry(arg0, arg1, arg2);
}
