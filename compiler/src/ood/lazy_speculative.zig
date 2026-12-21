const std = @import("std");
const builtin = @import("builtin");
const c = std.c;
const supported = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;
const Atomic = std.atomic.Value;
const Count = Atomic(usize);
const spin = std.atomic.spinLoopHint;
extern "c" fn clock_gettime_nsec_np(clock: c.clockid_t) u64;
fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn blaze_spec_enter(slots: usize, ctx: *Context, id: usize, x: u64, d: u64) u64;
extern "c" fn blaze_spec_resolve_thunk() void;
const Context = extern struct {
    thunk: *const fn () callconv(.c) void,
    stub_base: usize,
    executed_ptr: [*]u8,
    callback: *const fn (*Context, usize) callconv(.c) usize,
    owner: *LazySpeculativeJit,
};
comptime {
    if (supported) {
        std.debug.assert(@offsetOf(Context, "thunk") == 0);
        std.debug.assert(@offsetOf(Context, "stub_base") == 8);
        std.debug.assert(@offsetOf(Context, "executed_ptr") == 16);
        std.debug.assert(@offsetOf(Context, "callback") == 24);
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_spec_enter
            \\_blaze_spec_enter:
            \\stp x29, x30, [sp, #-32]!
            \\mov x29, sp
            \\stp x27, x28, [sp, #16]
            \\mov x27, x0
            \\mov x28, x1
            \\add x16, x27, x2, lsl #3
            \\ldar x16, [x16]
            \\isb
            \\mov x0, x3
            \\mov x1, x4
            \\blr x16
            \\ldp x27, x28, [sp, #16]
            \\ldp x29, x30, [sp], #32
            \\ret
            \\.globl _blaze_spec_resolve_thunk
            \\_blaze_spec_resolve_thunk:
            \\sub sp, sp, #272
            \\stp x0, x1, [sp, #0]
            \\stp x2, x3, [sp, #16]
            \\stp x4, x5, [sp, #32]
            \\stp x6, x7, [sp, #48]
            \\stp x8, x9, [sp, #64]
            \\stp x10, x11, [sp, #80]
            \\stp x12, x13, [sp, #96]
            \\stp x14, x15, [sp, #112]
            \\stp x29, x30, [sp, #128]
            \\stp q0, q1, [sp, #144]
            \\stp q2, q3, [sp, #176]
            \\stp q4, q5, [sp, #208]
            \\stp q6, q7, [sp, #240]
            \\add x29, sp, #128
            \\mov x0, x28
            \\ldr x1, [x28, #8]
            \\sub x1, x16, x1
            \\lsr x1, x1, #2
            \\ldr x17, [x28, #24]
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
            \\ldp q0, q1, [sp, #144]
            \\ldp q2, q3, [sp, #176]
            \\ldp q4, q5, [sp, #208]
            \\ldp q6, q7, [sp, #240]
            \\add sp, sp, #272
            \\isb
            \\br x16
        );
    }
}
pub const Mode = enum { eager, lazy, lazy_speculative };
pub const Config = struct { mode: Mode = .lazy_speculative, max_workers: u32 = 17, prewarm_pool: bool = true };
pub const FnState = enum(u8) { uncompiled, compiling, ready };
pub const CompiledBy = enum(u8) { none, demand, background, hot_swap };
pub const FnKind = enum { dag_node, recurse, branch };
pub const FnSpec = struct {
    kind: FnKind = .dag_node,
    add_const: u64 = 1,
    work_iters: u32 = 0,
    compile_ir_ops: u16 = 32,
    callees: []const u32 = &.{},
    fn capacity(s: FnSpec, n: usize) !usize {
        if (s.kind == .recurse and s.callees.len == 0) return error.MissingTarget;
        if (s.callees.len > 3200) return error.TooManyEdges;
        for (s.callees) |id| if (id >= n) return error.InvalidTarget;
        return std.mem.alignForward(usize, (40 + 10 * s.callees.len) * 4, 128);
    }
};
pub fn evalReference(specs: []const FnSpec, id: u32, x: u64, d: u64) u64 {
    const s = specs[id];
    var a = x +% s.add_const;
    if (s.kind == .recurse) return if (d == 0) a else evalReference(specs, s.callees[0], a, d - 1);
    for (0..s.work_iters) |i| a = (a ^ std.math.rotr(u64, a, 17)) +% (s.work_iters - i);
    if (s.kind == .branch) {
        const i: usize = @intFromBool(d != 0);
        return if (i < s.callees.len) evalReference(specs, s.callees[i], a, d) else a;
    }
    for (s.callees) |child| a +%= evalReference(specs, child, a, d);
    return a;
}
const ScratchSlab = struct {
    words: [32768]u32 = undefined,
    n: usize = 0,
    fn put(b: *ScratchSlab, w: u32) void {
        b.words[b.n] = w;
        b.n += 1;
    }
    fn imm(b: *ScratchSlab, r: u32, v: u64) void {
        b.put(0xd2800000 | (@as(u32, @truncate(v & 65535)) << 5) | r);
        inline for (1..4) |i| {
            const part: u32 = @intCast(v >> (16 * i) & 65535);
            if (part != 0) b.put(0xf2800000 | (@as(u32, i) << 21) | (part << 5) | r);
        }
    }
    fn call(b: *ScratchSlab, id: u32) void {
        b.imm(16, id);
        b.put(0x8b100f70); // add x16,x27,x16,lsl #3
        b.put(0xc8dffe10); // ldar x16,[x16]
        b.put(0xd5033fdf);
        b.put(0xd63f0200);
    }
    fn emit(b: *ScratchSlab, id: u32, s: FnSpec) []const u8 {
        // Lower wrapping immediate additions, fold them, then reuse the dead IR storage.
        const ops = std.mem.bytesAsSlice(u16, std.mem.asBytes(&b.words))[0..s.compile_ir_ops];
        var residual = s.add_const;
        for (ops, 0..) |*op, i| {
            op.* = @truncate(residual +% i);
            residual -%= op.*;
        }
        for (ops) |*op| residual +%= @as(*volatile u16, op).*;
        b.n = 0;
        b.put(0xa9be7bfd); // save fp/lr, reserve 16 for accumulator and depth
        b.put(0x910003fd);
        b.put(0xf9400b89); // ldr x9,[x28,#16]
        b.imm(10, id);
        b.put(0x5280002b);
        b.put(0x382a692b); // strb w11,[x9,x10]
        b.imm(9, residual);
        b.put(0x8b090000);
        if (s.kind != .recurse and s.work_iters != 0) {
            b.imm(9, s.work_iters);
            b.put(0xcac04400); // eor x0,x0,x0,ror #17
            b.put(0x8b090000); // add remaining round count
            b.put(0xf1000529);
            b.put(0x54ffffa1);
        }
        switch (s.kind) {
            .dag_node => for (s.callees) |child| {
                b.put(0xa90107e0);
                b.call(child);
                b.put(0xa94107e9);
                b.put(0x8b090000);
            },
            .recurse, .branch => {
                const skip = b.n;
                b.put(0);
                if (s.kind == .recurse) {
                    b.put(0xd1000421);
                    b.call(s.callees[0]);
                } else if (s.callees.len > 1) b.call(s.callees[1]);
                const jump = b.n;
                b.put(0);
                b.words[skip] = 0xb4000001 | (@as(u32, @intCast(b.n - skip)) << 5);
                if (s.kind == .branch and s.callees.len > 0) b.call(s.callees[0]);
                b.words[jump] = 0x14000000 | @as(u32, @intCast(b.n - jump));
            },
        }
        b.put(0xa8c27bfd);
        b.put(0xd65f03c0);
        return std.mem.sliceAsBytes(b.words[0..b.n]);
    }
};
threadlocal var scratch: ScratchSlab = .{};
pub const Stats = struct {
    compiled_total: usize = 0,
    compiled_demand: usize = 0,
    compiled_background: usize = 0,
    executed_fns: usize = 0,
    speculative_hits: usize = 0,
    demand_faults: usize = 0,
    waited_on_bg: usize = 0,
    hot_swaps: usize = 0,
    speculative_hit_rate_pct: f64 = 0,
    avg_demand_fault_us: f64 = 0,
    p50_or_max_demand_fault_us: f64 = 0,
    min_ns: u64 = 0,
    max_ns: u64 = 0,
    sum_ns: u64 = 0,
};
pub const RunResult = struct { first_output_ns: u64, total_ns: u64, result: u64, stats: Stats };
const Slot = struct {
    spec: FnSpec,
    state: Atomic(FnState) = .init(.uncompiled),
    first: Atomic(CompiledBy) = .init(.none),
    enqueued: Atomic(bool) = .init(false),
    faulted: bool = false,
};
const extra = 16 * 1024 * 1024;
/// One execution thread owns runEntry, stats and shutdown. Swap callers may
/// overlap execution. Borrow immutable callee arrays through deinit.
pub const LazySpeculativeJit = struct {
    arena: std.heap.ArenaAllocator,
    ctx: Context,
    config: Config,
    mapping: []align(std.heap.page_size_min) u8,
    code_cursor: usize,
    swap_left: Count = .init(extra),
    slots: []Slot,
    slot_table: []Count,
    worklist: []Atomic(u32),
    bfs_head: Count = .init(0),
    bfs_tail: Count = .init(0),
    pending_bfs: Count = .init(1),
    workers: []std.Thread,
    started: usize = 0,
    gate: Atomic(u32) = .init(0),
    stop: Atomic(bool) = .init(false),
    emissions: Count = .init(0),
    swaps: Count = .init(0),
    reemissions: Count = .init(0),
    metrics: Stats = .{},
    first: u64 = 0,
    initialized: bool = false,

    pub fn init(allocator: std.mem.Allocator, specs: []const FnSpec, config: Config) !*LazySpeculativeJit {
        if (!supported) return error.UnsupportedPlatform;
        const n = specs.len;
        if (n == 0 or n >= 1 << 25) return error.InvalidSlotCount;
        const start = std.mem.alignForward(usize, n * 4 + 8, 16384);
        var size = start + extra;
        for (specs) |s| size += try s.capacity(n);
        var arena = std.heap.ArenaAllocator.init(allocator);
        errdefer arena.deinit();
        const a = arena.allocator();
        const j = try a.create(LazySpeculativeJit);
        const count = if (config.mode == .lazy_speculative) @min(config.max_workers, @max(1, (try std.Thread.getCpuCount()) -| 1)) else 0;
        const workers = try a.alloc(std.Thread, count);
        const slots = try a.alloc(Slot, n);
        const table = try a.alloc(Count, n);
        const queue = try a.alloc(Atomic(u32), n);
        const executed = try a.alloc(u8, n);
        @memset(executed, 0);
        const mem = try std.posix.mmap(null, size, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        errdefer std.posix.munmap(mem);
        j.* = .{ .arena = arena, .ctx = .{ .thunk = &blaze_spec_resolve_thunk, .callback = compileOnDemand, .stub_base = @intFromPtr(mem.ptr), .executed_ptr = executed.ptr, .owner = j }, .config = config, .mapping = mem, .code_cursor = start, .slots = slots, .slot_table = table, .worklist = queue, .workers = workers };
        const stubs: [*]u32 = @ptrCast(mem.ptr);
        pthread_jit_write_protect_np(0);
        for (specs, 0..) |s, i| {
            slots[i] = .{ .spec = s };
            table[i] = .init(@intFromPtr(&stubs[i]));
            queue[i] = .init(std.math.maxInt(u32));
            stubs[i] = 0x14000000 | @as(u32, @intCast(n - i));
        }
        stubs[n] = 0xf9400391;
        stubs[n + 1] = 0xd61f0220;
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, n * 4 + 8);
        errdefer j.shutdown();
        if (config.prewarm_pool) try j.startPool();
        return j;
    }
    fn startPool(j: *LazySpeculativeJit) !void {
        while (j.started < j.workers.len) : (j.started += 1) j.workers[j.started] = try std.Thread.spawn(.{}, worker, .{j});
    }
    fn wake(j: *LazySpeculativeJit) void {
        if (j.gate.swap(1, .release) == 0) {
            _ = c.__ulock_wake(.{ .op = .COMPARE_AND_WAIT, .WAKE_ALL = true, .NO_ERRNO = true }, &j.gate.raw, 0);
        }
    }
    pub fn stopSpeculation(j: *LazySpeculativeJit) void {
        if (!supported) return;
        j.stop.store(true, .release);
        j.wake();
        for (j.workers[0..j.started]) |t| t.join();
        j.started = 0;
    }
    fn shutdown(j: *LazySpeculativeJit) void {
        j.stopSpeculation();
    }
    pub fn deinit(j: *LazySpeculativeJit) void {
        if (!supported) return;
        j.shutdown();
        std.posix.munmap(j.mapping);
        const arena = j.arena;
        arena.deinit();
    }
    fn enqueue(j: *LazySpeculativeJit, ids: []const u32) void {
        for (ids) |id| {
            if (j.slots[id].enqueued.cmpxchgStrong(false, true, .monotonic, .monotonic) != null) continue;
            _ = j.pending_bfs.fetchAdd(1, .monotonic);
            j.worklist[j.bfs_tail.fetchAdd(1, .monotonic)].store(id, .release);
        }
    }
    fn worker(j: *LazySpeculativeJit) void {
        while (j.gate.load(.acquire) == 0) {
            _ = c.__ulock_wait(.{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true }, &j.gate.raw, 0, 0);
        }
        while (!j.stop.load(.acquire) and j.pending_bfs.load(.acquire) != 0) {
            const h = j.bfs_head.load(.monotonic);
            if (h >= j.bfs_tail.load(.monotonic)) {
                spin();
                continue;
            }
            if (j.bfs_head.cmpxchgStrong(h, h + 1, .monotonic, .monotonic) != null) continue;
            const item = &j.worklist[h];
            var id = item.load(.acquire);
            while (id == std.math.maxInt(u32)) : (id = item.load(.acquire)) spin();
            _ = j.resolve(id, .background);
            _ = j.pending_bfs.fetchSub(1, .acq_rel);
        }
    }
    fn publish(j: *LazySpeculativeJit, id: usize, by: CompiledBy) usize {
        const slot = &j.slots[id];
        const s = slot.spec;
        const bytes = scratch.emit(@intCast(id), s);
        _ = j.emissions.fetchAdd(1, .monotonic);
        const off = @atomicRmw(usize, &j.code_cursor, .Add, std.mem.alignForward(usize, bytes.len, 128), .monotonic);
        const dst = j.mapping[off..][0..bytes.len];
        pthread_jit_write_protect_np(0);
        @memcpy(dst, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dst.ptr, dst.len);
        const addr = @intFromPtr(dst.ptr);
        if (slot.first.load(.monotonic) == .none) slot.first.store(by, .release);
        j.slot_table[id].store(addr, .release);
        if (j.workers.len != 0 and by != .hot_swap) j.enqueue(s.callees);
        slot.state.store(.ready, .release);
        return addr;
    }
    fn resolve(j: *LazySpeculativeJit, id: usize, by: CompiledBy) usize {
        const slot = &j.slots[id];
        const state = slot.state.cmpxchgStrong(.uncompiled, .compiling, .acq_rel, .acquire) orelse return j.publish(id, by);
        if (state == .compiling and by == .demand) j.metrics.waited_on_bg += 1;
        while (slot.state.load(.acquire) == .compiling) spin();
        return j.slot_table[id].load(.acquire);
    }
    pub fn hotSwap(j: *LazySpeculativeJit, id: u32, s: FnSpec) !void {
        if (!supported) return error.UnsupportedPlatform;
        if (id >= j.slots.len) return error.InvalidTarget;
        const need = try s.capacity(j.slots.len);
        var left = j.swap_left.load(.monotonic);
        while (left >= need) {
            left = j.swap_left.cmpxchgStrong(left, left - need, .monotonic, .monotonic) orelse break;
        } else return error.CodeFull;
        const slot = &j.slots[id];
        var prev_state: FnState = .uncompiled;
        while (true) {
            const state = slot.state.load(.acquire);
            if (state != .compiling and slot.state.cmpxchgStrong(state, .compiling, .acq_rel, .acquire) == null) {
                prev_state = state;
                break;
            }
            spin();
        }
        slot.spec = s;
        _ = j.publish(id, .hot_swap);
        if (prev_state == .ready) _ = j.reemissions.fetchAdd(1, .release);
        _ = j.swaps.fetchAdd(1, .release);
    }
    pub fn runEntry(j: *LazySpeculativeJit, id: u32, x: u64, d: u64) !RunResult {
        if (!supported) return error.UnsupportedPlatform;
        if (id >= j.slots.len) return error.InvalidTarget;
        const start = now();
        if (!j.initialized) {
            if (!j.stop.load(.acquire)) try j.startPool();
            if (j.config.mode == .eager) for (0..j.slots.len) |i| {
                _ = j.resolve(i, .demand);
            };
            j.initialized = true;
        }
        j.first = if (j.slot_table[id].load(.acquire) == j.ctx.stub_base + 4 * @as(usize, id)) 0 else now();
        const result = blaze_spec_enter(@intFromPtr(j.slot_table.ptr), &j.ctx, id, x, d);
        const end = now();
        if (j.first == 0) j.first = start;
        return .{ .result = result, .first_output_ns = j.first - start, .total_ns = end - start, .stats = j.stats() };
    }
    pub fn stats(j: *LazySpeculativeJit) Stats {
        var m = j.metrics;
        m.hot_swaps = j.swaps.load(.acquire);
        for (j.slots, 0..) |*slot, i| {
            const by = slot.first.load(.acquire);
            if (by == .background) m.compiled_background += 1 else if (by != .none) m.compiled_demand += 1;
            if (j.ctx.executed_ptr[i] != 0) {
                m.executed_fns += 1;
                if (by == .background and !slot.faulted) m.speculative_hits += 1;
            }
        }
        m.compiled_total = m.compiled_demand + m.compiled_background;
        if (m.executed_fns != 0) m.speculative_hit_rate_pct = 100 * @as(f64, @floatFromInt(m.speculative_hits)) / @as(f64, @floatFromInt(m.executed_fns));
        if (m.demand_faults != 0) m.avg_demand_fault_us = @as(f64, @floatFromInt(m.sum_ns)) / @as(f64, @floatFromInt(m.demand_faults)) / 1000;
        m.p50_or_max_demand_fault_us = @as(f64, @floatFromInt(m.max_ns)) / 1000;
        return m;
    }
};
fn compileOnDemand(ctx: *Context, id: usize) callconv(.c) usize {
    const j = ctx.owner;
    const start = now();
    j.slots[id].faulted = true;
    const addr = j.resolve(id, .demand);
    const end = now();
    const dt = end - start;
    const m = &j.metrics;
    if (m.demand_faults == 0 or dt < m.min_ns) m.min_ns = dt;
    m.max_ns = @max(m.max_ns, dt);
    m.sum_ns += dt;
    m.demand_faults += 1;
    if (j.first == 0) j.first = end;
    if (m.demand_faults == 1 and j.workers.len != 0) {
        _ = j.pending_bfs.fetchSub(1, .acq_rel);
        j.wake();
    }
    return addr;
}
test {
    _ = @import("lazy_speculative_tests.zig");
}
