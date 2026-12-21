const std = @import("std");
const builtin = @import("builtin");
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

pub const VTableFn = *const fn (acc: u64, state: u64) callconv(.c) u64;
pub const DynVTable = extern struct { call: VTableFn };
pub const DynTraitObj = extern struct { state: u64, vtable: *const DynVTable };
pub const DispatchLoopFn = *const fn (obj: *const DynTraitObj, acc: u64, iters: u64) callconv(.c) u64;
pub const InlineKernel = enum(u8) { none = 0, add_const = 1, xor_mul = 2 };
pub const PromoteMode = enum { direct_bl, inlined };
pub const Config = struct { hot_threshold: u32 = 1000 };
pub const DynProfileSlot = extern struct {
    callsite_id: u32,
    total_hits: u32 = 0,
    observed_callee_ptr: usize = 0,
    mono_hits: u32 = 0,
    deopt_count: u32 = 0,
    tier: u32 = 0,

    pub fn monoRatioPermille(self: *const DynProfileSlot) u32 {
        const mono: u64 = @atomicLoad(u32, &self.mono_hits, .acquire);
        const total: u64 = @atomicLoad(u32, &self.total_hits, .acquire);
        const clamped = @min(mono, total);
        return if (total == 0) 0 else @intCast(clamped * 1000 / total);
    }
    pub fn isMonomorphicHot(self: *const DynProfileSlot, hot_threshold: u32) bool {
        const mono: u64 = @atomicLoad(u32, &self.mono_hits, .acquire);
        const total: u64 = @atomicLoad(u32, &self.total_hits, .acquire);
        const clamped = @min(mono, total);
        return total >= hot_threshold and clamped * 100 >= total * 95;
    }
};

const Block = [64]u32;
const kernels = @typeInfo(InlineKernel).@"enum".field_names.len;
/// One publisher. Dispatchers acquire immutable code and use LSE counters.
/// Quiesce callers before reading final counts or destroying the engine.
pub const DevirtEngine = struct {
    allocator: std.mem.Allocator,
    config: Config,
    slot_table: [*]usize,
    profiles: []DynProfileSlot,
    swap_ns: []u64,
    mapping: []align(std.heap.page_size_min) u8,
    blocks: [*]Block,
    registered: [kernels]usize = @splat(0),

    pub fn init(a: std.mem.Allocator, count: usize, config: Config) !*DevirtEngine {
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.UnsupportedTarget;
        // Two blocks per site plus interned kernels fit within 33 MiB.
        if (count == 0 or count > 65536) return error.InvalidSlotCount;
        const self = try a.create(DevirtEngine);
        errdefer a.destroy(self);
        const table = try a.alloc(usize, count);
        errdefer a.free(table);
        const profiles = try a.alloc(DynProfileSlot, count);
        errdefer a.free(profiles);
        const swaps = try a.alloc(u64, count);
        errdefer a.free(swaps);
        @memset(swaps, 0);
        const size = std.mem.alignForward(usize, (2 * count + kernels) * @sizeOf(Block), std.heap.pageSize());
        const mem = try std.posix.mmap(null, size, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        errdefer std.posix.munmap(mem);
        self.* = .{
            .allocator = a,
            .config = config,
            .slot_table = table.ptr,
            .profiles = profiles,
            .swap_ns = swaps,
            .mapping = mem,
            .blocks = @ptrCast(mem.ptr),
        };
        for (profiles, 0..) |*slot, i| {
            slot.* = .{ .callsite_id = @intCast(i) };
            var code = Code{};
            try code.loop(slot, null, &self.blocks[i]);
            table[i] = code.publish(&self.blocks[i]);
        }
        return self;
    }

    pub fn deinit(self: *DevirtEngine) void {
        std.posix.munmap(self.mapping);
        self.allocator.free(self.slot_table[0..self.profiles.len]);
        self.allocator.free(self.profiles);
        self.allocator.free(self.swap_ns);
        self.allocator.destroy(self);
    }

    pub fn call(self: *const DevirtEngine, id: u32, obj: *const DynTraitObj, acc: u64, iters: u64) !u64 {
        if (id >= self.profiles.len) return error.InvalidSlot;
        const entry: DispatchLoopFn = @ptrFromInt(@atomicLoad(usize, &self.slot_table[id], .acquire));
        asm volatile ("isb" ::: .{ .memory = true });
        return entry(obj, acc, iters);
    }

    pub fn emitJitCallee(self: *DevirtEngine, kind: InlineKernel) !VTableFn {
        if (kind == .none) return error.MissingBody;
        const i = @backingInt(kind);
        if (self.registered[i] == 0) {
            var code = Code{};
            code.body(kind);
            code.emit(0xd65f03c0);
            self.registered[i] = code.publish(&self.blocks[2 * self.profiles.len + i]);
        }
        return @ptrFromInt(self.registered[i]);
    }

    pub fn tryPromote(self: *DevirtEngine, callsite_id: u32, mode: PromoteMode) !bool {
        if (callsite_id >= self.profiles.len) return error.InvalidSlot;
        const slot = &self.profiles[callsite_id];
        if (slot.tier != 0 or !slot.isMonomorphicHot(self.config.hot_threshold)) return false;
        const target = @atomicLoad(usize, &slot.observed_callee_ptr, .acquire);
        if (target == 0) return false;
        var kind: InlineKernel = .none;
        for (self.registered, 0..) |addr, i| {
            if (addr == target) kind = @fromBackingInt(@intCast(i));
        }
        const dest = &self.blocks[self.profiles.len + callsite_id];
        const chosen = if (mode == .inlined) kind else InlineKernel.none;
        var code = Code{};
        try code.loop(slot, .{ .target = target, .kind = chosen, .local = kind != .none }, dest);
        const tier1_addr = code.publish(dest);
        slot.tier = if (chosen == .none) 1 else 2;
        const start = clock_gettime_nsec_np(.UPTIME_RAW);
        @atomicStore(usize, &self.slot_table[callsite_id], tier1_addr, .release);
        self.swap_ns[callsite_id] = clock_gettime_nsec_np(.UPTIME_RAW) - start;
        return true;
    }
};

const Guard = struct { target: usize, kind: InlineKernel, local: bool };
const Code = struct {
    words: Block = undefined,
    n: usize = 0,

    fn publish(c: *const Code, dest: *Block) usize {
        pthread_jit_write_protect_np(0);
        @memcpy(dest[0..c.n], c.words[0..c.n]);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dest, c.n * 4);
        return @intFromPtr(dest);
    }
    fn emit(c: *Code, w: u32) void {
        c.words[c.n] = w;
        c.n += 1;
    }
    fn literal(c: *Code, reg: u32, addr: usize) void {
        var value = addr;
        var shift: u32 = 0;
        while (true) {
            const op: u32 = if (shift == 0) 0xd2800000 else 0xf2800000;
            c.emit(op | shift << 21 | @as(u32, @intCast(value & 65535)) << 5 | reg);
            value >>= 16;
            if (value == 0) break;
            shift += 1;
        }
    }
    fn branch(c: *Code, op: u32) usize {
        const at = c.n;
        c.emit(op);
        return at;
    }
    fn link(c: *Code, at: usize, target: usize) void {
        c.words[at] |= @as(u32, @intCast((target -% at) & 0x7ffff)) << 5;
    }
    fn increment(c: *Code, comptime field: []const u8) void {
        c.emit(0x910002aa | (@offsetOf(DynProfileSlot, field) << 10)); // add x10,x21,#offset
        c.emit(0x52800029); // mov w9,#1
        c.emit(0xb869015f); // staddl w9,[x10]
    }
    fn profile(c: *Code) void {
        c.increment("total_hits");
        c.emit(0x910002aa | (@offsetOf(DynProfileSlot, "observed_callee_ptr") << 10));
        c.emit(0xf9400151); // ldr x17,[x10]
        const seen = c.branch(0xb5000011); // cbnz x17
        c.emit(0xc8b17d50); // cas x17,x16,[x10] (first observer wins)
        c.emit(0xf9400151);
        c.link(seen, c.n);
        c.emit(0xeb11021f); // cmp x16,x17
        const different = c.branch(0x54000001);
        c.increment("mono_hits");
        c.link(different, c.n);
    }
    fn body(c: *Code, kind: InlineKernel) void {
        switch (kind) {
            .none => unreachable,
            .add_const => c.emit(0x8b010000), // acc + state
            .xor_mul => {
                c.emit(0xca010000); // acc ^ state
                c.emit(0x8b001000); // x + (x << 4)
            },
        }
    }
    fn direct(c: *Code, g: Guard, dest: *Block) !void {
        const pc = @intFromPtr(&dest[c.n]);
        const delta: isize = @bitCast(g.target -% pc);
        if (delta & 3 != 0) return error.UnalignedCallee;
        if (std.math.cast(i26, delta >> 2)) |imm| {
            c.emit(0x94000000 | @as(u32, @as(u26, @bitCast(imm))));
        } else if (g.local) {
            return error.CalleeOutOfRange;
        } else {
            c.emit(0xd63f0220); // blr x17 (known external target)
        }
    }
    fn backedge(c: *Code, start: usize) void {
        c.emit(0xf1000694); // subs x20,x20,#1
        c.link(c.branch(0x54000001), start);
    }
    fn loop(c: *Code, slot: *DynProfileSlot, guard: ?Guard, dest: *Block) !void {
        c.emit(0xa9bd7bfd); // stp fp,lr,[sp,#-48]!
        c.emit(0x910003fd);
        c.emit(0xa90153f3); // stp x19,x20,[sp,#16]
        c.emit(0xa9025bf5); // stp x21,x22,[sp,#32]
        c.emit(0xaa0003f3); // x19 = obj
        c.emit(0xaa0203f4); // x20 = remaining
        c.emit(0xaa0103e0); // x0 = acc, including empty loops
        const empty = c.branch(0xb4000014);
        c.literal(21, @intFromPtr(slot));
        if (guard) |g| c.literal(22, g.target);
        const start = c.n;
        c.emit(0xf9400670); // ldr x16,[x19,#8]
        c.emit(0xf9400210); // ldr x16,[x16]
        c.emit(0xf9400261); // ldr x1,[x19]
        var done: ?usize = null;
        if (guard) |g| {
            c.emit(0xaa1603f1); // restore expected x17 after arbitrary C calls
            c.emit(0xeb11021f);
            const miss = c.branch(0x54000001);
            if (g.kind == .none) try c.direct(g, dest) else c.body(g.kind);
            c.backedge(start);
            done = c.branch(0xb4000014); // remaining == 0
            c.link(miss, c.n);
            c.increment("deopt_count");
        } else {
            c.profile();
        }
        c.emit(0xd63f0200); // blr x16
        c.backedge(start);
        if (done) |at| c.link(at, c.n);
        c.link(empty, c.n);
        c.emit(0xa9425bf5);
        c.emit(0xa94153f3);
        c.emit(0xa8c37bfd);
        c.emit(0xd65f03c0);
    }
};
