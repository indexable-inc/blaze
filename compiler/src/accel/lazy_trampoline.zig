//! Single-threaded lazy JIT for Apple Silicon. Chains must terminate.
const std = @import("std");
const builtin = @import("builtin");
const supported = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;
const page = std.heap.page_size_min;
const max_words = 12; // Seven chain instructions plus four wide moves and an add.

pub const FnSpec = struct { add_const: u64 = 0, next_slot: ?u32 = null };

// Native slices have no extern ABI. Store their pointer and length explicitly.
const Arena = extern struct { ptr: [*]align(page) u8, len: usize };
pub const LazyRuntimeCtx = extern struct {
    resolve_thunk: usize,
    compile_cb: *const fn (*LazyRuntimeCtx, u32) callconv(.c) usize,
    slot_table_ptr: [*]usize,
    slot_count: u32,
    compiled_count: u32,
    code_arena: Arena,
    code_cursor: usize,
    trampoline_arena: Arena,
    specs: extern struct { ptr: [*]const FnSpec, len: usize },
};

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn blaze_lazy_enter(slot_addr: usize, ctx: *LazyRuntimeCtx, arg0: u64) u64;
extern "c" fn blaze_lazy_resolve_thunk() void;

comptime {
    if (supported) {
        std.debug.assert(@offsetOf(LazyRuntimeCtx, "resolve_thunk") == 0);
        std.debug.assert(@offsetOf(LazyRuntimeCtx, "compile_cb") == 8);
        std.debug.assert(@offsetOf(LazyRuntimeCtx, "slot_table_ptr") == 16);
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_lazy_enter
            \\_blaze_lazy_enter:
            \\stp x29, x30, [sp, #-32]!
            \\mov x29, sp
            \\str x28, [sp, #16]
            \\mov x28, x1
            \\mov x16, x0
            \\mov x0, x2
            \\blr x16
            \\ldr x28, [sp, #16]
            \\ldp x29, x30, [sp], #32
            \\ret
            \\.globl _blaze_lazy_resolve_thunk
            \\_blaze_lazy_resolve_thunk:
            \\sub sp, sp, #144
            \\stp x0, x1, [sp, #0]
            \\stp x2, x3, [sp, #16]
            \\stp x4, x5, [sp, #32]
            \\stp x6, x7, [sp, #48]
            \\stp x8, x9, [sp, #64]
            \\stp x10, x11, [sp, #80]
            \\stp x12, x13, [sp, #96]
            \\stp x14, x15, [sp, #112]
            \\stp x29, x30, [sp, #128]
            \\add x29, sp, #128
            \\mov x0, x28
            \\mov x1, x16
            \\ldr x17, [x28, #8]
            \\blr x17
            \\mov x16, x0
            \\ldp x0, x1, [sp, #0]
            \\ldp x2, x3, [sp, #16]
            \\ldp x4, x5, [sp, #32]
            \\ldp x6, x7, [sp, #48]
            \\ldp x8, x9, [sp, #64]
            \\ldp x10, x11, [sp, #80]
            \\ldp x12, x13, [sp, #96]
            \\ldp x14, x15, [sp, #112]
            \\ldp x29, x30, [sp, #128]
            \\add sp, sp, #144
            \\br x16
        );
    }
}

fn emit(words: *[max_words]u32, spec: FnSpec) []const u8 {
    var n: usize = 0;
    if (spec.next_slot != null) {
        words[n] = 0xa9bf_7bfd; // stp x29, x30, [sp, #-16]!
        n += 1;
    }
    if (spec.add_const < 4096) {
        words[n] = 0x9100_0000 | (@as(u32, @intCast(spec.add_const)) << 10);
    } else {
        inline for (0..4) |i| {
            const imm: u32 = @intCast((spec.add_const >> (16 * i)) & 0xffff);
            const op: u32 = if (i == 0) 0xd280_000b else 0xf280_000b;
            words[n] = op | (@as(u32, @intCast(i)) << 21) | (imm << 5); // movz/movk x11
            n += 1;
        }
        words[n] = 0x8b0b_0000; // add x0, x0, x11
    }
    n += 1;
    if (spec.next_slot) |target| {
        words[n..][0..5].* = .{
            0xf940_0b89, // ldr x9, [x28, #16]
            0xd280_000a | (target << 5),
            0xf86a_7930, // ldr x16, [x9, x10, lsl #3]
            0xd63f_0200, // blr x16
            0xa8c1_7bfd, // ldp x29, x30, [sp], #16
        };
        n += 5;
    }
    words[n] = 0xd65f_03c0;
    return std.mem.sliceAsBytes(words[0 .. n + 1]);
}

fn compileSlotCallback(ctx: *LazyRuntimeCtx, slot_id: u32) callconv(.c) usize {
    var words: [max_words]u32 = undefined;
    const bytes = emit(&words, ctx.specs.ptr[0..ctx.specs.len][slot_id]);
    const dst = ctx.code_arena.ptr[0..ctx.code_arena.len][ctx.code_cursor..][0..bytes.len];
    pthread_jit_write_protect_np(0);
    @memcpy(dst, bytes);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(dst.ptr, dst.len);
    ctx.code_cursor += dst.len;
    const addr = @intFromPtr(dst.ptr);
    ctx.slot_table_ptr[slot_id] = addr;
    ctx.compiled_count += 1;
    return addr;
}

pub const LazyJitEngine = struct {
    allocator: std.mem.Allocator,
    ctx: LazyRuntimeCtx,

    /// Borrows immutable recipes until deinit.
    pub fn init(allocator: std.mem.Allocator, specs: []const FnSpec) !LazyJitEngine {
        if (!supported) return error.UnsupportedTarget;
        if (specs.len == 0 or specs.len > 65535) return error.InvalidSlotCount;
        std.debug.assert(specs.len <= 65535);
        for (specs) |spec| {
            if (spec.next_slot) |target| {
                if (target >= specs.len) return error.InvalidTarget;
            }
        }
        const slots = try allocator.alloc(usize, specs.len);
        errdefer allocator.free(slots);
        // Partition one MAP_JIT allocation at a page boundary.
        const split = std.mem.alignForward(usize, specs.len * 12, std.heap.pageSize());
        const mem = try std.posix.mmap(null, split + specs.len * max_words * 4, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        const stubs: [*][3]u32 = @ptrCast(mem.ptr);
        pthread_jit_write_protect_np(0);
        for (slots, 0..) |*slot, i| {
            stubs[i] = .{ 0xd280_0010 | (@as(u32, @intCast(i)) << 5), 0xf940_0391, 0xd61f_0220 };
            slot.* = @intFromPtr(mem.ptr) + i * 12;
        }
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, slots.len * 12);
        return .{ .allocator = allocator, .ctx = .{
            .resolve_thunk = @intFromPtr(&blaze_lazy_resolve_thunk),
            .compile_cb = &compileSlotCallback,
            .slot_table_ptr = slots.ptr,
            .slot_count = @intCast(slots.len),
            .compiled_count = 0,
            .code_arena = .{ .ptr = @alignCast(mem.ptr + split), .len = mem.len - split },
            .code_cursor = 0,
            .trampoline_arena = .{ .ptr = mem.ptr, .len = split },
            .specs = .{ .ptr = specs.ptr, .len = specs.len },
        } };
    }

    pub fn deinit(self: *LazyJitEngine) void {
        const arena = self.ctx.trampoline_arena;
        std.posix.munmap(arena.ptr[0 .. arena.len + self.ctx.code_arena.len]);
        self.allocator.free(self.ctx.slot_table_ptr[0..self.ctx.slot_count]);
        self.* = undefined;
    }

    pub fn callSlot(self: *LazyJitEngine, slot_id: u32, arg0: u64) u64 {
        const slots = self.ctx.slot_table_ptr[0..self.ctx.slot_count];
        return blaze_lazy_enter(slots[slot_id], &self.ctx, arg0);
    }

    pub fn compiledCount(self: *const LazyJitEngine) u32 {
        return self.ctx.compiled_count;
    }

    pub fn slotCount(self: *const LazyJitEngine) u32 {
        return self.ctx.slot_count;
    }
};

pub const Benchmark = struct {
    result: u64,
    compiled_cold: u32,
    compiled_warm: u32,
    cold_ns: u64,
    warm_ns: u64,
};

pub fn runBenchmark(allocator: std.mem.Allocator, io: std.Io) !Benchmark {
    const specs = try allocator.alloc(FnSpec, 5000);
    defer allocator.free(specs);
    for (specs, 0..) |*spec, i| {
        spec.* = .{ .add_const = i + 1, .next_slot = if (i < 39) @intCast(i + 1) else null };
    }
    var engine = try LazyJitEngine.init(allocator, specs);
    defer engine.deinit();
    const Timestamp = std.Io.Clock.Timestamp;
    const start = Timestamp.now(io, .boot);
    const cold = engine.callSlot(0, 100);
    const end = Timestamp.now(io, .boot);
    const count = engine.compiledCount();
    const warm_start = Timestamp.now(io, .boot);
    const warm = engine.callSlot(0, 100);
    const warm_end = Timestamp.now(io, .boot);
    if (warm != cold) return error.InconsistentResult;
    return .{
        .result = cold,
        .compiled_cold = count,
        .compiled_warm = engine.compiledCount(),
        .cold_ns = @intCast(start.durationTo(end).raw.nanoseconds),
        .warm_ns = @intCast(warm_start.durationTo(warm_end).raw.nanoseconds),
    };
}

test "MAP_JIT compiles only 40 of 5000 functions and reuses them" {
    if (!supported) return error.SkipZigTest;
    const b = try runBenchmark(std.testing.allocator, std.testing.io);
    std.debug.print("cold {d:.3} µs, warm {d:.3} µs\n", .{ @as(f64, @floatFromInt(b.cold_ns)) / 1000, @as(f64, @floatFromInt(b.warm_ns)) / 1000 });
    try std.testing.expectEqual(@as(u64, 920), b.result);
    try std.testing.expectEqual(@as(u32, 40), b.compiled_cold);
    try std.testing.expectEqual(@as(u32, 40), b.compiled_warm);
    if (builtin.mode == .fast) {
        try std.testing.expect(b.cold_ns < 500_000);
        try std.testing.expect(b.warm_ns < 10_000);
    }
}

test "sparse chain through slot 4999 with a wide constant" {
    if (!supported) return error.SkipZigTest;
    const specs = try std.testing.allocator.alloc(FnSpec, 5000);
    defer std.testing.allocator.free(specs);
    @memset(specs, .{});
    specs[0] = .{ .add_const = 1, .next_slot = 4999 };
    specs[4999] = .{ .add_const = 0x1234_5678_9abc_def0, .next_slot = 2500 };
    specs[2500] = .{ .add_const = 3 };
    var engine = try LazyJitEngine.init(std.testing.allocator, specs);
    defer engine.deinit();
    try std.testing.expectEqual(@as(u32, 5000), engine.slotCount());
    try std.testing.expectEqual(@as(u64, 0x1234_5678_9abc_def6), engine.callSlot(0, 2));
    try std.testing.expectEqual(@as(u32, 3), engine.compiledCount());
}
