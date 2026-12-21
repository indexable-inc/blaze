//! Single-owner streaming storage. Both virtual halves address the same
//! physical pages. Only lend windows of at most cap bytes: longer slices
//! alias themselves, violating ordinary copy and mutable-borrow contracts.
const std = @import("std");
const os_fast = @import("os_fast.zig");
const os = @import("builtin").os.tag;

/// The caller owns the read/write cursors. A window beginning in the first
/// half at any offset may extend through the second without splitting.
pub const VirtualRing = struct {
    bytes: []u8,
    aliased: bool,
    allocator: std.mem.Allocator,

    pub fn init(allocator: std.mem.Allocator, cap: usize) !VirtualRing {
        if (cap == 0 or cap > std.math.maxInt(usize) / 2) return error.InvalidCapacity;
        if (cap % std.heap.pageSize() != 0) return error.InvalidCapacity;

        const mapped = switch (os) {
            .macos => try Mach.map(cap),
            .linux => try Linux.map(cap),
            .windows => Windows.map(cap) orelse return linear(allocator, cap),
            else => return linear(allocator, cap),
        };
        return .{ .bytes = mapped, .aliased = true, .allocator = allocator };
    }

    fn linear(allocator: std.mem.Allocator, cap: usize) !VirtualRing {
        return .{ .bytes = try allocator.alloc(u8, cap), .aliased = false, .allocator = allocator };
    }

    pub fn deinit(self: *VirtualRing) void {
        if (self.aliased) {
            switch (os) {
                .macos => Mach.unmap(self.bytes),
                .linux => os_fast.munmap(@alignCast(self.bytes)),
                .windows => Windows.unmap(self.bytes),
                else => unreachable,
            }
        } else self.allocator.free(self.bytes);
        self.* = undefined;
    }
};

const Mach = struct {
    const anywhere = 1;
    const fixed_overwrite = 0x4000;
    const inherit_none = 2;

    fn map(cap: usize) ![]u8 {
        const task = os_fast.Mach.taskSelf();
        var base: u64 = 0;
        if (os_fast.Mach.mach_vm_allocate(task, &base, 2 * cap, anywhere) != 0)
            return error.MachAllocateFailed;
        const bytes = @as([*]u8, @ptrFromInt(base))[0 .. 2 * cap];
        errdefer unmap(bytes);

        // Never release the destination between reserve and remap. copy=0
        // shares the source object even after either side is written.
        var second = base + cap;
        var current: c_int = 0;
        var maximum: c_int = 0;
        if (os_fast.Mach.mach_vm_remap(task, &second, cap, 0, fixed_overwrite, task, base, 0, &current, &maximum, inherit_none) != 0)
            return error.MachRemapFailed;
        return bytes;
    }

    fn unmap(bytes: []u8) void {
        const result = os_fast.Mach.mach_vm_deallocate(os_fast.Mach.taskSelf(), @intFromPtr(bytes.ptr), bytes.len);
        std.debug.assert(result == 0);
    }
};

const Linux = struct {
    const linux = std.os.linux;

    fn map(cap: usize) ![]u8 {
        const raw = linux.memfd_create("blaze-vring", linux.MFD.CLOEXEC);
        if (linux.errno(raw) != .SUCCESS) return error.MemfdCreateFailed;
        const fd: linux.fd_t = @intCast(raw);
        defer _ = linux.close(fd);
        if (linux.ftruncate(fd, @intCast(cap)) != 0) return error.MemfdResizeFailed;

        // The reservation owns every address MAP_FIXED can displace.
        // One munmap also unwinds any partially installed views.
        const bytes = try os_fast.mmap(null, 2 * cap, .{}, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0);
        errdefer os_fast.munmap(bytes);
        for (0..2) |i| {
            _ = try os_fast.mmap(
                @alignCast(bytes.ptr + i * cap),
                cap,
                .{ .READ = true, .WRITE = true },
                .{ .TYPE = .SHARED, .FIXED = true },
                fd,
                0,
            );
        }
        return bytes;
    }
};

const Windows = struct {
    const Handle = *anyopaque;
    const Alloc = *const fn (?Handle, ?[*]u8, usize, u32, u32, ?*anyopaque, u32) callconv(.winapi) ?[*]u8;
    const View = *const fn (Handle, Handle, [*]u8, u64, usize, u32, u32, ?*anyopaque, u32) callconv(.winapi) ?[*]u8;

    const reserve_placeholder = 0x2000 | 0x40000;
    const preserve_placeholder = 2;
    const replace_placeholder = 0x4000;
    const release = 0x8000;
    const no_access = 1;
    const read_write = 4;

    fn map(cap: usize) ?[]u8 {
        if (cap % (64 * 1024) != 0) return null;
        // Resolve the placeholder APIs at runtime so older hosts can load
        // the executable and use a single linear allocation.
        const module = os_fast.Win.GetModuleHandleW(std.unicode.utf8ToUtf16LeStringLiteral("kernelbase.dll")) orelse return null;
        const alloc: Alloc = @ptrCast(os_fast.Win.GetProcAddress(module, "VirtualAlloc2") orelse return null);
        const view: View = @ptrCast(os_fast.Win.GetProcAddress(module, "MapViewOfFile3") orelse return null);
        const invalid: Handle = @ptrFromInt(std.math.maxInt(usize));
        const size: u64 = cap;
        const section = os_fast.Win.CreateFileMappingW(invalid, null, read_write, @truncate(size >> 32), @truncate(size), null) orelse return null;
        defer _ = os_fast.Win.CloseHandle(section);

        const base = alloc(null, null, 2 * cap, reserve_placeholder, no_access, null, 0) orelse return null;
        if (os_fast.Win.VirtualFree(base, cap, release | preserve_placeholder) == 0) {
            _ = os_fast.Win.VirtualFree(base, 0, release);
            return null;
        }
        const second = base + cap;
        _ = view(section, std.os.windows.current_process, base, 0, cap, replace_placeholder, read_write, null, 0) orelse {
            _ = os_fast.Win.VirtualFree(base, 0, release);
            _ = os_fast.Win.VirtualFree(second, 0, release);
            return null;
        };
        _ = view(section, std.os.windows.current_process, second, 0, cap, replace_placeholder, read_write, null, 0) orelse {
            _ = os_fast.Win.UnmapViewOfFile(base);
            _ = os_fast.Win.VirtualFree(second, 0, release);
            return null;
        };
        return base[0 .. 2 * cap];
    }

    fn unmap(bytes: []u8) void {
        _ = os_fast.Win.UnmapViewOfFile(bytes.ptr + bytes.len / 2);
        _ = os_fast.Win.UnmapViewOfFile(bytes.ptr);
    }
};

test "store.daemon.VirtualRing contiguous write across wrap aliases the first page" {
    const cap = 64 * 1024;
    var ring = try VirtualRing.init(std.testing.allocator, cap);
    defer ring.deinit();
    if (os == .macos or os == .linux) try std.testing.expect(ring.aliased);
    if (!ring.aliased) {
        try std.testing.expectEqual(cap, ring.bytes.len);
        return;
    }
    try std.testing.expectEqual(2 * cap, ring.bytes.len);
    try std.testing.expectEqual(0, @intFromPtr(ring.bytes.ptr) % std.heap.pageSize());
    const window = ring.bytes[cap - 8 .. cap + 8];
    const pattern = "0123456789abcdef";
    @memcpy(window, pattern);
    try std.testing.expectEqualSlices(u8, pattern, window);
    try std.testing.expectEqualSlices(u8, pattern[8..], ring.bytes[0..8]);
    try std.testing.expectEqualSlices(u8, ring.bytes[0..8], ring.bytes[cap .. cap + 8]);
    ring.bytes[0] = 'X';
    try std.testing.expectEqual(@as(u8, 'X'), window[8]);
}

test "store.daemon.VirtualRing rejects invalid reservations" {
    for ([_]usize{ 0, std.heap.pageSize() - 1, std.math.maxInt(usize) }) |cap|
        try std.testing.expectError(error.InvalidCapacity, VirtualRing.init(std.testing.allocator, cap));
}
