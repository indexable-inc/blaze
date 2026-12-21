//! Apple Silicon adaptive JIT. Chain steps forward the iteration argument.
const std = @import("std");
const builtin = @import("builtin");
pub const devirt = @import("pgo_devirt.zig");
pub const supported = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;
const page = std.heap.page_size_min;
const max_slot_words: usize = 512;
pub const SlotId = u32;
pub const SlotTier = enum(u8) { uncompiled = 0, tier0 = 1, compiling_tier1 = 2, tier1 = 3 };
pub const Config = struct { call_threshold: u32 = 64, loop_threshold: u32 = 1000, enable_background_tier1: bool = true };
pub const FnSpec = union(enum) {
    chain_step: struct { add_const: u64 = 0, next_slot: ?SlotId = null },
    field_mul_u128_loop: struct { mult: u64 = 0x5851_F42D_4C95_7F2D, addend: u64 = 0x1405_7B7E_F767_814F },
    hash_loop: struct { add_const: u64 = 0x9E37_79B9_7F4A_7C15, salt1: u64 = 0xA076_1D64_78BD_642F, salt2: u64 = 0xE703_7ED1_A0B4_28DB },
    call_loop: struct { callee_slot: SlotId },
};
pub const SlotMetrics = struct { tier: SlotTier, hot_counter: u32, tier0_compile_ns: u64, tier1_compile_ns: u64, hot_swap_ns: u64, tier0_bytes: u32, tier1_bytes: u32 };
pub const EngineStats = struct { slot_count: u32, tier0_compilations: u32, tier1_enqueued: u32, tier1_promotions: u32 };

pub fn evalReference(specs: []const FnSpec, slot_id: SlotId, arg0: u64, arg1: u64) u64 {
    var id = slot_id;
    var x = arg0;
    var n = arg1;
    while (true) switch (specs[id]) {
        .chain_step => |s| {
            x +%= s.add_const;
            id = s.next_slot orelse return x;
        },
        .field_mul_u128_loop => |s| {
            while (n != 0) : (n -= 1) {
                const p = @as(u128, x) * s.mult + s.addend;
                const sum = @addWithOverflow(@as(u64, @truncate(p)), @as(u64, @truncate(p >> 64)));
                x = sum[0] +% sum[1];
            }
            return x;
        },
        .hash_loop => |s| {
            while (n != 0) : (n -= 1) {
                x +%= s.add_const;
                const p = @as(u128, x ^ s.salt1) * @as(u128, x ^ s.salt2);
                x = @as(u64, @truncate(p)) ^ @as(u64, @truncate(p >> 64));
            }
            return x;
        },
        .call_loop => |s| {
            while (n != 0) : (n -= 1) x = evalReference(specs, s.callee_slot, x, 0);
            return x;
        },
    };
}

const now = @import("platform.zig").now;

const pthread_jit_write_protect_np = @import("../store/os_fast.zig").pthread_jit_write_protect_np;
const sys_icache_invalidate = @import("../store/os_fast.zig").sys_icache_invalidate;
extern "c" fn blaze_pgo_enter(entry_addr: usize, ctx: *PgoRuntimeCtx, arg0: u64, arg1: u64) u64;
extern "c" fn blaze_pgo_resolve_thunk() void;
extern "c" fn blaze_pgo_enqueue_thunk() void;
pub const PgoRuntimeCtx = extern struct {
    resolve_thunk: usize,
    compile_tier0_cb: *const fn (*PgoRuntimeCtx, u32) callconv(.c) usize,
    slot_table_ptr: [*]usize,
    counters_ptr: [*]u32,
    enqueue_tier1_thunk: usize,
    enqueue_tier1_cb: *const fn (*PgoRuntimeCtx, u32) callconv(.c) void,
    engine_ptr: *AdaptiveJitEngine,
};
comptime {
    if (supported) {
        for (std.meta.fieldNames(PgoRuntimeCtx), 0..) |field, i| std.debug.assert(@offsetOf(PgoRuntimeCtx, field) == 8 * i);
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_pgo_enter
            \\_blaze_pgo_enter:
            \\stp x29, x30, [sp, #-32]!
            \\mov x29, sp
            \\stp x27, x28, [sp, #16]
            \\mov x28, x1
            \\ldr x27, [x28, #24]
            \\mov x16, x0
            \\mov x0, x2
            \\mov x1, x3
            \\isb
            \\blr x16
            \\ldp x27, x28, [sp, #16]
            \\ldp x29, x30, [sp], #32
            \\ret
            \\.globl _blaze_pgo_resolve_thunk
            \\_blaze_pgo_resolve_thunk:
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
            \\isb
            \\br x16
            \\.globl _blaze_pgo_enqueue_thunk
            \\_blaze_pgo_enqueue_thunk:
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
            \\ldr x17, [x28, #40]
            \\blr x17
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
            \\ret
        );
    }
}

const AtomicCount = std.atomic.Value(u32);

const Slot = struct {
    tier: std.atomic.Value(SlotTier) = .init(.uncompiled),
    // Each group is immutable after its tier is published.
    baseline_ns: u64 = 0,
    baseline_bytes: u32 = 0,
    optimized_ns: u64 = 0,
    optimized_bytes: u32 = 0,
    swap_ns: u64 = 0,
};

fn pthreadCheck(result: std.c.E) void {
    if (result != .SUCCESS) @panic("PGO pthread synchronization failed");
}

// Each chain walk marks its path with a unique root. Reaching a previous
// walk is safe. A call_loop breaks recursion because it passes a zero count.
fn validateTargets(specs: []const FnSpec, marks: []SlotId) !void {
    @memset(marks, 0);
    for (specs, 0..) |spec, root| {
        if (spec == .call_loop and spec.call_loop.callee_slot >= specs.len) return error.InvalidTarget;
        var current = root;
        const mark: u32 = @intCast(root + 1);
        while (specs[current] == .chain_step) {
            if (marks[current] == mark) return error.ChainCycle;
            if (marks[current] != 0) break;
            marks[current] = mark;
            current = specs[current].chain_step.next_slot orelse break;
            if (current >= specs.len) return error.InvalidTarget;
        }
    }
}

pub const AdaptiveJitEngine = struct {
    allocator: std.mem.Allocator,
    specs: []const FnSpec,
    config: Config,
    ctx: PgoRuntimeCtx,
    slot_table: []usize,
    counters: []u32,
    slots: []Slot,
    mapping: []align(page) u8,
    tier0_region: []u32,
    tier1_region: []u32,
    tier0_mutex: if (supported) std.c.pthread_mutex_t else void = if (supported) std.c.PTHREAD_MUTEX_INITIALIZER else {},
    queue_mutex: if (supported) std.c.pthread_mutex_t else void = if (supported) std.c.PTHREAD_MUTEX_INITIALIZER else {},
    ready: if (supported) std.c.pthread_cond_t else void = if (supported) std.c.PTHREAD_COND_INITIALIZER else {},
    worker: ?std.Thread = null,
    stopping: bool = false,
    // Each slot can win the enqueue CAS once, so no wraparound is needed.
    queue: []SlotId,
    head: usize = 0,
    tail: usize = 0,
    compiled: AtomicCount = .init(0),
    enqueued: AtomicCount = .init(0),
    promoted: AtomicCount = .init(0),

    pub fn init(allocator: std.mem.Allocator, specs: []const FnSpec, config: Config) !*AdaptiveJitEngine {
        if (!supported) return error.UnsupportedPlatform;
        if (specs.len == 0 or specs.len > 65536) return error.InvalidSlotCount;
        const queue = try allocator.alloc(SlotId, specs.len);
        errdefer allocator.free(queue);
        try validateTargets(specs, queue);
        const owned = try allocator.dupe(FnSpec, specs);
        errdefer allocator.free(owned);
        const self = try allocator.create(AdaptiveJitEngine);
        errdefer allocator.destroy(self);
        const table = try allocator.alloc(usize, specs.len);
        errdefer allocator.free(table);
        const counters = try allocator.alloc(u32, specs.len);
        errdefer allocator.free(counters);
        @memset(counters, 0);
        const slots = try allocator.alloc(Slot, specs.len);
        errdefer allocator.free(slots);
        @memset(slots, .{});

        const boundary = std.heap.pageSize();
        const start = std.mem.alignForward(usize, specs.len * 12, boundary);
        const size = std.mem.alignForward(usize, specs.len * max_slot_words * 4, boundary);
        const mem = try @import("../tier0/tier0_aarch64.zig").mapJitSlab(start + 2 * size);
        errdefer @import("../store/os_fast.zig").munmap(mem);
        const trampoline_region: [*][3]u32 = @ptrCast(mem.ptr);
        pthread_jit_write_protect_np(0);
        for (table, 0..) |*slot, i| {
            trampoline_region[i] = .{ 0xd280_0010 | (@as(u32, @intCast(i)) << 5), 0xf940_0391, 0xd61f_0220 };
            slot.* = @intFromPtr(&trampoline_region[i]);
        }
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, specs.len * 12);
        const words: [*]u32 = @ptrCast(mem.ptr);
        self.* = .{
            .allocator = allocator,
            .specs = owned,
            .config = config,
            .queue = queue,
            .slots = slots,
            .slot_table = table,
            .counters = counters,
            .mapping = mem,
            .tier0_region = words[start / 4 .. (start + size) / 4],
            .tier1_region = words[(start + size) / 4 .. mem.len / 4],
            .ctx = .{
                .resolve_thunk = @intFromPtr(&blaze_pgo_resolve_thunk),
                .compile_tier0_cb = &compileBaseline,
                .slot_table_ptr = table.ptr,
                .counters_ptr = counters.ptr,
                .enqueue_tier1_thunk = @intFromPtr(&blaze_pgo_enqueue_thunk),
                .enqueue_tier1_cb = &enqueue,
                .engine_ptr = self,
            },
        };
        errdefer self.destroySync();
        if (config.enable_background_tier1) self.worker = try std.Thread.spawn(.{}, workerMain, .{self});
        return self;
    }

    fn destroySync(self: *AdaptiveJitEngine) void {
        pthreadCheck(std.c.pthread_cond_destroy(&self.ready));
        pthreadCheck(std.c.pthread_mutex_destroy(&self.queue_mutex));
        pthreadCheck(std.c.pthread_mutex_destroy(&self.tier0_mutex));
    }

    /// All external callers must have returned before destruction.
    pub fn deinit(self: *AdaptiveJitEngine) void {
        if (!supported) return;
        if (self.worker) |worker| {
            pthreadCheck(std.c.pthread_mutex_lock(&self.queue_mutex));
            self.stopping = true;
            pthreadCheck(std.c.pthread_cond_broadcast(&self.ready));
            pthreadCheck(std.c.pthread_mutex_unlock(&self.queue_mutex));
            worker.join();
        }
        self.destroySync();
        @import("../store/os_fast.zig").munmap(self.mapping);
        const allocator = self.allocator;
        allocator.free(self.slots);
        allocator.free(self.counters);
        allocator.free(self.slot_table);
        allocator.free(self.specs);
        allocator.free(self.queue);
        allocator.destroy(self);
    }

    fn entry(self: *const AdaptiveJitEngine, id: SlotId) usize {
        return @atomicLoad(usize, &self.slot_table[id], .acquire);
    }

    pub fn call(self: *AdaptiveJitEngine, id: SlotId, a: u64, b: u64) !u64 {
        if (!supported) return error.UnsupportedPlatform;
        if (id >= self.slots.len) return error.InvalidSlot;
        return blaze_pgo_enter(self.entry(id), &self.ctx, a, b);
    }

    pub fn slotTier(self: *const AdaptiveJitEngine, id: SlotId) SlotTier {
        return self.slots[id].tier.load(.acquire);
    }

    pub fn waitForTier1(self: *AdaptiveJitEngine, id: SlotId, timeout_ns: u64) bool {
        if (!supported) return false;
        if (id >= self.slots.len or !self.config.enable_background_tier1) return false;
        const start = now();
        while (self.slotTier(id) != .tier1) {
            if (now() - start >= timeout_ns) return false;
            _ = std.c.nanosleep(&.{ .sec = 0, .nsec = 100_000 }, null);
        }
        return true;
    }

    pub fn stats(self: *const AdaptiveJitEngine) EngineStats {
        // Read dependent counts first so concurrent publication cannot
        // report more promotions than enqueues or more enqueues than compilations.
        const promotions = self.promoted.load(.acquire);
        const queued = self.enqueued.load(.acquire);
        return .{
            .slot_count = @intCast(self.slots.len),
            .tier0_compilations = self.compiled.load(.acquire),
            .tier1_enqueued = queued,
            .tier1_promotions = promotions,
        };
    }

    pub fn slotMetrics(self: *const AdaptiveJitEngine, id: SlotId) SlotMetrics {
        const tier = self.slotTier(id);
        const slot = &self.slots[id];
        return .{
            .tier = tier,
            .hot_counter = @atomicLoad(u32, &self.counters[id], .monotonic),
            .tier0_compile_ns = if (tier != .uncompiled) slot.baseline_ns else 0,
            .tier0_bytes = if (tier != .uncompiled) slot.baseline_bytes else 0,
            .tier1_compile_ns = if (tier == .tier1) slot.optimized_ns else 0,
            .tier1_bytes = if (tier == .tier1) slot.optimized_bytes else 0,
            .hot_swap_ns = if (tier == .tier1) slot.swap_ns else 0,
        };
    }

    fn emitBody(self: *AdaptiveJitEngine, id: SlotId, comptime optimized: bool) []const u32 {
        const region = if (optimized) &self.tier1_region else &self.tier0_region;
        std.debug.assert(region.*.len >= max_slot_words);
        pthread_jit_write_protect_np(0);
        const code = generate(region.*[0..max_slot_words], self.specs, id, self.config, optimized);
        pthread_jit_write_protect_np(1);
        region.* = region.*[code.len..];
        return code;
    }

    fn compileBaseline(ctx: *PgoRuntimeCtx, id: SlotId) callconv(.c) usize {
        const self = ctx.engine_ptr;
        const addr = self.entry(id);
        if (addr != @intFromPtr(self.mapping.ptr) + @as(usize, id) * 12) return addr;
        pthreadCheck(std.c.pthread_mutex_lock(&self.tier0_mutex));
        defer pthreadCheck(std.c.pthread_mutex_unlock(&self.tier0_mutex));
        if (self.slotTier(id) != .uncompiled) return self.entry(id);
        const slot = &self.slots[id];
        const start = now();
        const code = self.emitBody(id, false);
        slot.baseline_bytes = @intCast(code.len * 4);
        sys_icache_invalidate(@constCast(code.ptr), slot.baseline_bytes);
        slot.baseline_ns = now() - start;
        _ = self.compiled.fetchAdd(1, .release);
        // Publish the tier first so the first hot call can win the CAS.
        // A racer seeing the old stub must still take the mutex.
        slot.tier.store(.tier0, .release);
        @atomicStore(usize, &self.slot_table[id], @intFromPtr(code.ptr), .release);
        return @intFromPtr(code.ptr);
    }

    fn enqueue(ctx: *PgoRuntimeCtx, id: SlotId) callconv(.c) void {
        const self = ctx.engine_ptr;
        if (!self.config.enable_background_tier1) return;
        if (self.slots[id].tier.cmpxchgStrong(.tier0, .compiling_tier1, .acq_rel, .acquire) != null) return;
        pthreadCheck(std.c.pthread_mutex_lock(&self.queue_mutex));
        defer pthreadCheck(std.c.pthread_mutex_unlock(&self.queue_mutex));
        self.queue[self.tail] = id;
        self.tail += 1;
        _ = self.enqueued.fetchAdd(1, .release);
        pthreadCheck(std.c.pthread_cond_signal(&self.ready));
    }

    fn dequeue(self: *AdaptiveJitEngine) ?SlotId {
        pthreadCheck(std.c.pthread_mutex_lock(&self.queue_mutex));
        defer pthreadCheck(std.c.pthread_mutex_unlock(&self.queue_mutex));
        while (self.head == self.tail and !self.stopping)
            pthreadCheck(std.c.pthread_cond_wait(&self.ready, &self.queue_mutex));
        if (self.stopping) return null;
        defer self.head += 1;
        return self.queue[self.head];
    }

    fn workerMain(self: *AdaptiveJitEngine) void {
        _ = std.c.pthread_set_qos_class_self_np(.USER_INITIATED, 0);
        while (self.dequeue()) |id| {
            const slot = &self.slots[id];
            const start = now();
            const code = self.emitBody(id, true);
            const addr = @intFromPtr(code.ptr);
            slot.optimized_bytes = @intCast(code.len * 4);
            const flip = now();
            sys_icache_invalidate(@constCast(code.ptr), slot.optimized_bytes);
            @atomicStore(usize, &self.slot_table[id], addr, .release);
            slot.swap_ns = now() - flip;
            slot.optimized_ns = flip - start;
            _ = self.promoted.fetchAdd(1, .release);
            slot.tier.store(.tier1, .release);
        }
    }
};

pub const Encoding = struct {
    pub const umulh: u32 = 0x9bc2_7c05;
    pub const adds: u32 = 0xab03_0084;
    pub const adcs: u32 = 0xba1f_00a5;
    pub const ldadd: u32 = 0xb82e_01ed;
    pub const ldar: u32 = 0xc8df_fd50;
};
const Code = struct {
    out: []u32,
    n: usize = 0,
    id: SlotId,
    fn emit(c: *Code, w: u32) void {
        std.debug.assert(c.n < c.out.len);
        c.out[c.n] = w;
        c.n += 1;
    }
    fn block(c: *Code, words: []const u32) void {
        std.debug.assert(c.n + words.len <= c.out.len);
        @memcpy(c.out[c.n..][0..words.len], words);
        c.n += words.len;
    }
    fn literal(c: *Code, r: u32, value: u64) void {
        var v = value;
        var shift: u32 = 0;
        while (true) {
            const base: u32 = if (shift == 0) 0xd2800000 else 0xf2800000;
            c.emit(base | (shift << 21) | (@as(u32, @intCast(v & 65535)) << 5) | r);
            v >>= 16;
            if (v == 0) break;
            shift += 1;
        }
    }
    // Conditional branches address words within one body.
    fn branch(c: *Code, op: u32) usize {
        const at = c.n;
        c.emit(op);
        return at;
    }
    fn link(c: *Code, at: usize, target: usize) void {
        c.out[at] |= @as(u32, @intCast((target -% at) & 0x7ffff)) << 5;
    }
    fn here(c: *Code, at: usize) void {
        c.link(at, c.n);
    }
    fn enqueue(c: *Code) void {
        c.literal(16, c.id);
        c.block(&.{ 0xf9401391, 0xd63f0220 }); // ldr x17,[x28,#32]; blr x17
    }
    fn lookup(c: *Code, target: SlotId) void {
        c.literal(10, target);
        c.block(&.{ 0xf9400b8b, 0x8b0a0d6a, Encoding.ldar, 0xd5033fdf }); // Acquire table entry, then ISB before executing newly published code.
    }
    fn checkThreshold(c: *Code, threshold: u32, comptime site: enum { entry, backedge }) void {
        if (threshold != 0) {
            c.literal(14, threshold - 1);
            c.emit(0x6b0e01bf); // cmp w13,w14
            // Backedges also advance the shared counter between entries.
            const skip = c.branch(if (site == .entry) 0x54000003 else 0x54000001); // b.lo or b.ne
            c.enqueue();
            c.here(skip);
        }
    }
    fn backedge(c: *Code, start: usize, threshold: u32) void {
        // 2-instruction atomic u32 loop-backedge counter increment (LSE LDADD).
        c.block(&.{ 0x5280002e, Encoding.ldadd }); // mov w14,#1; ldadd w14,w13,[x15]
        c.checkThreshold(threshold, .backedge);
        c.block(&.{ 0xf94007e1, 0xf1000421, 0xf90007e1 }); // --rem
        c.link(c.branch(0x54000001), start);
        c.emit(0xf94003e0);
    }
    fn baseline(c: *Code, spec: FnSpec, config: Config) void {
        c.block(&.{ 0xa9bf7bfd, 0x910003fd, 0xd10183ff }); // frame + 96 bytes
        c.literal(15, c.id);
        c.block(&.{ 0x8b0f0b6f, 0x5280002e, Encoding.ldadd }); // x15 = x27 + id*4
        c.checkThreshold(config.call_threshold, .entry);
        // The invocation itself can bridge the last unit between two short loops.
        if (spec != .chain_step and config.loop_threshold != config.call_threshold)
            c.checkThreshold(config.loop_threshold, .entry);
        if (spec == .chain_step) {
            c.literal(2, spec.chain_step.add_const);
            c.emit(0x8b020000);
            if (spec.chain_step.next_slot) |next| {
                c.lookup(next);
                // Restore the caller frame before following an arbitrarily long chain.
                c.block(&.{ 0x910183ff, 0xa8c17bfd, 0xd61f0200 });
                return;
            }
        } else {
            const empty = c.branch(0xb4000001); // cbz x1
            c.emit(0xa90007e0); // acc,rem
            if (spec == .field_mul_u128_loop) {
                c.literal(2, spec.field_mul_u128_loop.mult);
                c.literal(3, spec.field_mul_u128_loop.addend);
                c.emit(0xa9010fe2);
            }
            const start = c.n;
            c.emit(0xf94003e0);
            switch (spec) {
                .field_mul_u128_loop => c.schoolbook(),
                .hash_loop => |s| {
                    // Baseline wyhash-mum mixing via 32x32->64 schoolbook widening multiply.
                    c.literal(2, s.add_const);
                    c.emit(0x8b020000); // add x0, x0, x2
                    c.literal(3, s.salt1);
                    c.literal(4, s.salt2);
                    c.block(&.{ 0xca040002, 0xca030000 }); // x2 = x ^ salt2; x0 = x ^ salt1
                    c.schoolbookMul();
                    c.emit(0xca050080); // eor x0, x4, x5
                },
                .call_loop => |s| {
                    c.block(&.{ 0xf9001bef, 0xaa1f03e1 }); // save x15; x1=0
                    c.lookup(s.callee_slot);
                    c.block(&.{ 0xd63f0200, 0xf9401bef });
                },
                .chain_step => unreachable,
            }
            c.emit(0xf90003e0);
            c.backedge(start, config.loop_threshold);
            c.here(empty);
        }
        c.block(&.{ 0x910183ff, 0xa8c17bfd, 0xd65f03c0 });
    }
    /// Baseline 0-regalloc 32x32->64 schoolbook widening multiply: (x0 * x2) -> (x4 = lo, x5 = hi).
    fn schoolbookMul(c: *Code) void {
        c.block(&.{
            0xd360fc04, 0xd360fc45, // x4 = x0 >> 32, x5 = x2 >> 32
            0x9ba27c06, 0x9ba57c07, 0x9ba27c88, 0x9ba57c89, // umull p0..p3
            0xa9021fe6, 0xa90327e8, 0xa9421fe6, 0xa94327e8, // spill/reload p0..p3
            0xd360fcca, // mid = p0 >> 32
            0x8b27414a, 0x8b28414a, // mid += (p1 & 0xffffffff) + (p2 & 0xffffffff)
            0xf90023ea, 0xf94023ea, // spill/reload mid at [sp, #64]
            0x2a0603e4, 0xaa0a8084, // lo = (p0 & 0xffffffff) | (mid << 32)
            0x8b478125, 0x8b4880a5, 0x8b4a80a5, // hi = p3 + (p1>>32) + (p2>>32) + (mid>>32)
            0xa90417e4, 0xa94417e4, // spill/reload (lo, hi) at [sp, #64..#72]
        });
    }
    fn schoolbook(c: *Code) void {
        c.emit(0xa9410fe2); // ldp x2, x3, [sp, #16] (mult, addend)
        c.schoolbookMul();
        c.block(&.{
            Encoding.adds, 0x9a1f00a5, // lo += addend; hi += C
            0xa90417e4, 0xa94417e4, // spill/reload (lo, hi) after addend
            0xab050080, 0x9a1f0000, // acc = lo + hi + C
        });
    }
    fn step(c: *Code, spec: FnSpec) void {
        switch (spec) {
            .field_mul_u128_loop => c.block(&.{
                0x9b027c04, Encoding.umulh, Encoding.adds, Encoding.adcs, 0xab050080, 0x9a1f0000,
            }),
            .hash_loop => c.block(&.{
                0x8b020000, // add x0, x0, x2 (add_const)
                0xca030004, // eor x4, x0, x3 (salt1)
                0xca060005, // eor x5, x0, x6 (salt2)
                0x9b057c87, // mul x7, x4, x5
                0x9bc57c88, // umulh x8, x4, x5
                0xca0800e0, // eor x0, x7, x8
            }),
            .call_loop => c.emit(0x8b020000),
            .chain_step => unreachable,
        }
    }
    fn optimizedBody(c: *Code, specs: []const FnSpec) void {
        const spec = specs[c.id];
        switch (spec) {
            .field_mul_u128_loop => |s| {
                c.literal(2, s.mult);
                c.literal(3, s.addend);
            },
            .hash_loop => |s| {
                c.literal(2, s.add_const);
                c.literal(3, s.salt1);
                c.literal(6, s.salt2);
            },
            .chain_step, .call_loop => {
                const loop = spec == .call_loop;
                var next: ?SlotId = if (loop) spec.call_loop.callee_slot else c.id;
                var total: u64 = 0;
                var hops: usize = 0;
                while (next) |id| {
                    if (specs[id] != .chain_step or (!loop and hops == 64)) break;
                    total +%= specs[id].chain_step.add_const;
                    next = specs[id].chain_step.next_slot;
                    hops += 1;
                }
                c.literal(2, total);
                if (!loop) {
                    c.emit(0x8b020000);
                    if (next) |id| {
                        c.lookup(id);
                        c.emit(0xd61f0200); // tail call preserves LR
                    } else c.emit(0xd65f03c0);
                    return;
                }
                if (next == null) {
                    c.block(&.{ 0x9b020020, 0xd65f03c0 }); // madd x0,x1,x2,x0
                    return;
                }
                // A non-chain suffix receives count zero and is therefore identity.
                // Inline the prefix as a direct register addition in the unrolled body.
            },
        }
        c.emit(0xf100103f); // cmp x1,#4
        const small = c.branch(0x54000003);
        const bulk = c.n;
        for (0..4) |_| c.step(spec);
        c.block(&.{ 0xd1001021, 0xf100103f });
        c.link(c.branch(0x54000002), bulk);
        c.here(small);
        const done = c.branch(0xb4000001);
        const tail = c.n;
        c.step(spec);
        c.emit(0xf1000421);
        c.link(c.branch(0x54000001), tail);
        c.here(done);
        c.emit(0xd65f03c0);
    }
};
fn generate(out: []u32, specs: []const FnSpec, id: SlotId, config: Config, optimized: bool) []const u32 {
    var c = Code{ .out = out, .id = id };
    if (optimized) c.optimizedBody(specs) else c.baseline(specs[id], config);
    return out[0..c.n];
}
