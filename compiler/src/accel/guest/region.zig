//! Relative offsets mirror native text and rodata so vtable deltas remain
//! valid. Text has no data mapping. Writable stack has guards on both ends.
const std = @import("std");
const os = @import("../../store/os_fast.zig");
const Module = @import("../../codegen/aarch64.zig").CompiledModule;
pub const stack = 65536;
pub const globals = 0x40000;
pub const image = 0x10000000;

pub fn bind(base: [*]u8, m: *const Module) !void {
    const data = std.mem.sliceAsBytes(m.words.items[m.code_words..]);
    if (data.len != 0) {
        const page = std.heap.pageSize();
        const offset = image + @as(usize, m.code_words) * 4;
        if (offset > 0xffffffff or data.len > 0xffffffff - offset) return error.ImageTooLarge;
        const start = std.mem.alignBackward(usize, offset, page);
        const len = std.mem.alignForward(usize, offset + data.len, page) - start;
        const ptr: [*]align(std.heap.page_size_min) u8 = @alignCast(base + start);
        if (os.mprotect(ptr, len, .{ .READ = true, .WRITE = true }) != 0) return error.DataCommitFailed;
        @memcpy(base[offset..][0..data.len], data);
        if (os.mprotect(ptr, len, .{ .READ = true }) != 0) return error.DataProtectionFailed;
    }
    if (os.mprotect(@ptrCast(@alignCast(base + globals)), stack, .{ .READ = true, .WRITE = true }) != 0) return error.GlobalCommitFailed;
}
