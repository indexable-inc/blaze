//! Serialize publication and slotBytes lookups externally. Calls may race
//! publication. Stop all users before deinit, which retires every version.
//! Generated code must preserve x28 and only call populated slots.
const std = @import("std");
const builtin = @import("builtin");
const darwin = builtin.os.tag.isDarwin();
const apple_silicon = darwin and builtin.cpu.arch == .aarch64;

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn blaze_slot_call3(entry: usize, slot_table: usize, a0: u64, a1: u64, a2: u64) u64;

comptime {
    if (builtin.cpu.arch == .aarch64) {
        const symbol = if (darwin) "_blaze_slot_call3" else "blaze_slot_call3";
        asm (".text\n" ++
                ".p2align 2\n" ++
                ".globl " ++ symbol ++ "\n" ++
                symbol ++ ":\n" ++
                \\  stp x28, x29, [sp, #-32]!
                \\  str x30, [sp, #16]
                \\  mov x9, x0
                \\  mov x28, x1
                \\  mov x0, x2
                \\  mov x1, x3
                \\  mov x2, x4
                \\  blr x9
                \\  ldr x30, [sp, #16]
                \\  ldp x28, x29, [sp], #32
                \\  ret
                \\
        );
    }
}

pub const SlotId = u32;

pub const SlotSpan = struct {
    byte_offset: usize,
    byte_len: usize,
    version: u32,
};

pub const HotSwapResult = struct {
    slot: SlotId,
    old_addr: usize,
    new_addr: usize,
    old_len: usize,
    new_len: usize,
    invalidated_bytes: usize,
    version: u32,
};

pub const SlotTableJit = struct {
    slab: []align(std.heap.page_size_min) u8,
    cursor: usize,
    slots: []align(8) usize,
    spans: []SlotSpan,
    allocator: std.mem.Allocator,

    pub fn init(allocator: std.mem.Allocator, max_slots: usize, slab_bytes: usize) !SlotTableJit {
        if (@sizeOf(usize) != 8) return error.UnsupportedPlatform;
        if (max_slots > 4096) return error.TooManySlots;
        if (slab_bytes < @sizeOf(u32)) return error.SlabTooSmall;

        const slots = try allocator.alloc(usize, max_slots);
        errdefer allocator.free(slots);
        const spans = try allocator.alloc(SlotSpan, max_slots);
        errdefer allocator.free(spans);
        @memset(slots, 0);
        @memset(spans, .{ .byte_offset = 0, .byte_len = 0, .version = 0 });

        const slab = if (builtin.os.tag == .windows) try std.heap.page_allocator.alignedAlloc(u8, .fromByteUnits(std.heap.page_size_min), slab_bytes) else try std.posix.mmap(
            null,
            slab_bytes,
            if (darwin)
                .{ .READ = true, .WRITE = true, .EXEC = true }
            else
                .{ .READ = true, .WRITE = true },
            if (darwin)
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }
            else
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
            -1,
            0,
        );
        return .{
            .slab = slab,
            .cursor = 0,
            .slots = slots,
            .spans = spans,
            .allocator = allocator,
        };
    }

    pub fn deinit(self: *SlotTableJit) void {
        if (builtin.os.tag == .windows) std.heap.page_allocator.free(self.slab) else std.posix.munmap(self.slab);
        self.allocator.free(self.spans);
        self.allocator.free(self.slots);
        self.* = undefined;
    }

    /// Enter with JIT write protection enabled. Padding is never flushed.
    pub fn publishSlot(self: *SlotTableJit, slot: SlotId, code_words: []const u32) !HotSwapResult {
        if (slot >= self.slots.len) return error.InvalidSlot;
        if (code_words.len == 0) return error.EmptyCode;
        // The final aligned cursor may exceed a non-aligned slab length.
        const off = self.cursor;
        if (off > self.slab.len or code_words.len > (self.slab.len - off) / @sizeOf(u32))
            return error.SlabFull;

        const old = self.spans[slot];
        if (old.version == std.math.maxInt(u32)) return error.VersionOverflow;
        const version = old.version + 1;
        const old_addr = @atomicLoad(usize, &self.slots[slot], .acquire);
        const bytes = std.mem.sliceAsBytes(code_words);
        const end = off + bytes.len;
        const dest = self.slab[off..end];
        const new_addr = @intFromPtr(dest.ptr);

        if (apple_silicon) pthread_jit_write_protect_np(0);
        @memcpy(dest, bytes);
        if (apple_silicon) pthread_jit_write_protect_np(1);
        if (darwin) sys_icache_invalidate(dest.ptr, bytes.len);

        @atomicStore(usize, &self.slots[slot], new_addr, .release);
        self.spans[slot] = .{ .byte_offset = off, .byte_len = bytes.len, .version = version };
        self.cursor = std.mem.alignForward(usize, end, 16);
        return .{
            .slot = slot,
            .old_addr = old_addr,
            .new_addr = new_addr,
            .old_len = old.byte_len,
            .new_len = bytes.len,
            .invalidated_bytes = bytes.len,
            .version = version,
        };
    }

    pub fn call0(self: *const SlotTableJit, slot: SlotId) !u64 {
        return self.call3(slot, 0, 0, 0);
    }

    pub fn call1(self: *const SlotTableJit, slot: SlotId, a0: u64) !u64 {
        return self.call3(slot, a0, 0, 0);
    }

    pub fn call2(self: *const SlotTableJit, slot: SlotId, a0: u64, a1: u64) !u64 {
        return self.call3(slot, a0, a1, 0);
    }

    pub fn call3(self: *const SlotTableJit, slot: SlotId, a0: u64, a1: u64, a2: u64) !u64 {
        if (slot >= self.slots.len) return error.InvalidSlot;
        const entry = @atomicLoad(usize, &self.slots[slot], .acquire);
        if (entry == 0) return error.EmptySlot;
        // The portable RW mapping supports inspection only.
        if (!apple_silicon) return error.UnsupportedPlatform;
        return blaze_slot_call3(entry, @intFromPtr(self.slots.ptr), a0, a1, a2);
    }

    /// Snapshots remain valid across replacements until deinit.
    pub fn slotBytes(self: *const SlotTableJit, slot: SlotId) ![]const u8 {
        if (slot >= self.spans.len) return error.InvalidSlot;
        const span = self.spans[slot];
        if (span.version == 0) return error.EmptySlot;
        return self.slab[span.byte_offset..][0..span.byte_len];
    }

    /// LDR scales imm12 by eight. BLR overwrites x30, so callers must save LR.
    pub fn emitSlotCall(slot: SlotId) [2]u32 {
        std.debug.assert(slot < 4096);
        return .{ 0xF940_0000 | (slot << 10) | (28 << 5) | 16, 0xD63F_0200 };
    }
};

pub const emitSlotCall = SlotTableJit.emitSlotCall;
