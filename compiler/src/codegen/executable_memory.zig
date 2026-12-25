//! Only Apple Silicon allows live mutation here. Other hosts seal
//! images once and keep slot slabs for inspection only.
const std = @import("std");
const builtin = @import("builtin");
const os_fast = @import("../fast/os_fast.zig");
const c = std.c;
const heap = std.heap;
const darwin = builtin.os.tag.isDarwin();
pub const live = darwin and builtin.cpu.arch == .aarch64;
pub const Pages = []align(heap.page_size_min) u8;

pub fn map(size: usize, comptime use: enum { image, slots }) !Pages {
    const page = heap.pageSize();
    if (size > std.math.maxInt(usize) - (page - 1)) return error.OutOfMemory;
    const len = if (use == .image) std.mem.alignForward(usize, size, page) else size;
    if (live or (darwin and use == .slots))
        return os_fast.mmap(
            null,
            len,
            .{ .READ = true, .WRITE = true, .EXEC = true },
            .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true },
            -1,
            0,
        );
    if (use == .slots and builtin.os.tag != .windows)
        return os_fast.mmap(
            null,
            len,
            .{ .READ = true, .WRITE = true },
            .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
            -1,
            0,
        );
    const ptr = heap.PageAllocator.map(len, .fromByteUnits(page)) orelse return error.OutOfMemory;
    return @alignCast(ptr[0..len]);
}

pub fn seal(image: Pages, populated: usize) !void {
    if (live) return;
    try std.process.protectMemory(image, .{ .read = true, .execute = true });
    if (builtin.cpu.arch == .aarch64) flush(image[0..populated]);
}

const pthread_jit_write_protect_np = os_fast.pthread_jit_write_protect_np;
const sys_icache_invalidate = os_fast.sys_icache_invalidate;

/// The only fork whose child may run generated code. The permission to run
/// JIT pages belongs to a thread, and on Apple Silicon a forked child now and
/// then starts without it: its first call then dies of SIGBUS.
pub fn fork() callconv(.c) c.pid_t {
    const pid = c.fork();
    if (pid == 0 and live) pthread_jit_write_protect_np(1);
    return pid;
}

test "codegen generated code runs in every forked child" {
    if (!live) return error.SkipZigTest;
    // The failure needs a new mapping, and is most frequent with many written pages.
    for (0..400) |_| {
        const image = try map(64 * heap.pageSize(), .image);
        defer heap.PageAllocator.unmap(image);
        beginWrite();
        @memset(std.mem.bytesAsSlice(u32, image), 0xd65f03c0); // ret
        @as(*u32, @ptrCast(image)).* = 0x52800540; // mov w0, 42
        endWrite(image);
        const answer: *const fn () callconv(.c) c_int = @ptrCast(image.ptr);
        const pid = fork();
        if (pid < 0) return error.ForkFailed;
        if (pid == 0) c._exit(answer());
        var status: c_int = 0;
        while (c.waitpid(pid, &status, 0) < 0) if (c.errno(-1) != .INTR) return error.WaitFailed;
        try std.testing.expectEqual(42 << 8, status);
    }
}

/// Finish on the same thread before publishing an entry point.
pub fn beginWrite() void {
    if (live) pthread_jit_write_protect_np(0);
}

pub fn endWrite(bytes: []u8) void {
    if (live) pthread_jit_write_protect_np(1);
    if (darwin) sys_icache_invalidate(bytes.ptr, bytes.len);
}

pub fn publish(dest: []u8, bytes: []const u8) void {
    beginWrite();
    @memcpy(dest, bytes);
    endWrite(dest);
}

pub fn patch(ptr: *u32, word: u32) void {
    beginWrite();
    @atomicStore(u32, ptr, word, .release);
    endWrite(std.mem.asBytes(ptr));
}

fn flush(mem: []u8) void {
    // Architectural AArch64 data/instruction cache synchronization using exact
    // CTR_EL0 minimum line sizes (handles 32B, 64B, and 128B cores safely).
    const ctr_el0 = asm ("mrs %[ret], ctr_el0"
        : [ret] "=r" (-> u64),
    );
    const dline_bytes: usize = @as(usize, 4) << @as(u6, @truncate((ctr_el0 >> 16) & 0xF));
    const iline_bytes: usize = @as(usize, 4) << @as(u6, @truncate(ctr_el0 & 0xF));

    const start_addr: usize = @intFromPtr(mem.ptr);
    const end_addr: usize = start_addr + mem.len;
    var addr: usize = start_addr & ~(dline_bytes - 1);
    while (addr < end_addr) : (addr += dline_bytes) {
        asm volatile ("dc cvau, %[p]"
            :
            : [p] "r" (addr),
            : .{ .memory = true });
    }
    asm volatile ("dsb ish" ::: .{ .memory = true });
    addr = start_addr & ~(iline_bytes - 1);
    while (addr < end_addr) : (addr += iline_bytes) {
        asm volatile ("ic ivau, %[p]"
            :
            : [p] "r" (addr),
            : .{ .memory = true });
    }
    asm volatile ("dsb ish\nisb" ::: .{ .memory = true });
}
