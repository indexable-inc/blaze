const std = @import("std");
const builtin = @import("builtin");
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

pub const FnDesc = struct {
    calls: []const usize = &.{},
    local: u32 = 0,
    live: u32 = 0,
};
pub const CallGraph = struct { functions: []const FnDesc };
pub const Node = struct {
    clobber: u32,
    scratch: u5,
    link: ?u5,
    arena: u5 = 20,
};
pub const IpraPlan = struct { nodes: [128]Node = undefined };
pub const CALLEE_SAVED_MASK = 0x1ff80000;
fn bit(r: u5) u32 {
    return @as(u32, 1) << r;
}

const Walk = struct {
    graph: CallGraph,
    plan: IpraPlan = .{},
    state: [128]enum { new, active, done } = @splat(.new),
    // Keep all fixed live ranges out of the pool, including ancestor ranges.
    pool: u32 = 0x1fe3fe00,

    fn visit(w: *Walk, i: usize) !u32 {
        if (i >= w.graph.functions.len) return error.InvalidCallee;
        switch (w.state[i]) {
            .active => return error.CyclicCallGraph,
            .done => return w.plan.nodes[i].clobber,
            .new => w.state[i] = .active,
        }
        const f = w.graph.functions[i];
        var children: u32 = 0;
        for (f.calls) |j| children |= try w.visit(j);
        if (children & f.live != 0) return error.LiveConflict;
        var mask = children | f.local;
        const scratch = try w.take(&mask);
        const link = if (f.calls.len != 0) try w.take(&mask) else null;
        w.plan.nodes[i] = .{ .scratch = scratch, .link = link, .clobber = mask };
        w.state[i] = .done;
        return mask;
    }
    fn take(w: *Walk, mask: *u32) !u5 {
        const free = w.pool & ~mask.*;
        if (free == 0) return error.RegisterPressure;
        const reg: u5 = @intCast(@ctz(free));
        mask.* |= bit(reg);
        return reg;
    }
};

/// x20 is initialized once at entry, outside the internal call convention.
pub fn computeIpraPlan(graph: CallGraph) !IpraPlan {
    var w: Walk = .{ .graph = graph };
    if (graph.functions.len > w.state.len) return error.GraphTooLarge;
    for (graph.functions) |f| {
        if (f.local & 0xe0140000 != 0 or f.live & 0xe0040000 != 0) return error.InvalidRegister;
        w.pool &= ~(f.local | f.live);
    }
    for (0..graph.functions.len) |i| _ = try w.visit(i);
    return w.plan;
}

pub const ArenaState = extern struct { f: [8]u64 };
pub const Quad = extern struct { a: u64, b: u64, c: u64, d: u64 };
pub const Octet = extern struct { f: [8]u64 };
fn eval(arena: *const ArenaState, seed: u64, iters: u64) Octet {
    var out: Octet = undefined;
    for (&out.f, arena.f) |*v, x| v.* = seed +% ((x +% 1 +% x +% 2) *% iters);
    return out;
}
pub fn refEvalQuad(arena: *const ArenaState, seed: u64, iters: u64) Quad {
    const f = eval(arena, seed, iters).f;
    return .{ .a = f[0], .b = f[1], .c = f[2], .d = f[3] };
}
pub fn refEvalOctet(arena: *const ArenaState, seed: u64) Octet {
    return eval(arena, seed, 1);
}

pub const Abi = enum { standard, ipra };
/// One dynamic call is one loop iteration including both subtrees.
/// Count paired transfers once, charging both lanes to bytes.
pub const CodeStats = struct {
    instructions: usize = 0,
    insts_per_call: usize = 0,
    stack_ops: usize = 0,
    stack_bytes: usize = 0,
    callee_stack_ops: usize = 0,
};

const Entry = *const fn (*const ArenaState, u64, u64, *anyopaque) callconv(.c) void;
const Block = [256]u32;
pub const Jit = struct {
    mem: []align(std.heap.page_size_min) u8,
    blocks: *[4]Block,
    counts: [4]CodeStats,
    pub fn init() !Jit {
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.UnsupportedTarget;
        const mem = try std.posix.mmap(null, std.heap.pageSize(), .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        errdefer std.posix.munmap(mem);
        var jit: Jit = .{ .mem = mem, .blocks = @ptrCast(mem.ptr), .counts = undefined };
        for (jit.blocks, &jit.counts, 0..) |*block, *count, i| {
            var code = Code{};
            count.* = try code.emit(if (i < 2) 4 else 8, i % 2 == 1);
            pthread_jit_write_protect_np(0);
            @memcpy(block[0..code.n], code.words[0..code.n]);
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(block, code.n * 4);
        }
        return jit;
    }
    pub fn deinit(j: *Jit) void {
        std.posix.munmap(j.mem);
    }
    pub fn stats(j: *const Jit, abi: Abi) CodeStats {
        return j.counts[@backingInt(abi)];
    }
    pub fn quad(j: *const Jit, abi: Abi, a: *const ArenaState, seed: u64, iters: u64) Quad {
        const call: Entry = @ptrCast(&j.blocks[@backingInt(abi)]);
        var out: Quad = undefined;
        call(a, seed, iters, &out);
        return out;
    }
    pub fn octet(j: *const Jit, abi: Abi, a: *const ArenaState, seed: u64) Octet {
        const call: Entry = @ptrCast(&j.blocks[2 + @as(usize, @backingInt(abi))]);
        var out: Octet = undefined;
        call(a, seed, 1, &out);
        return out;
    }
};

const sp = 31;
const Code = struct {
    words: Block = undefined,
    n: u32 = 0,
    s: CodeStats = .{},
    phase: enum { boundary, loop, callee } = .boundary,
    fn put(c: *Code, w: u32) void {
        c.words[c.n] = w;
        c.n += 1;
        if (c.phase != .boundary) c.s.insts_per_call += 1;
    }
    fn mov(c: *Code, d: u32, r: u32) void {
        c.put(0xaa0003e0 | (r << 16) | d);
    }
    fn add(c: *Code, d: u32, r: u32, v: u32) void {
        c.put(0x91000000 | (v << 10) | (r << 5) | d);
    }
    fn pair(c: *Code, load: bool, a: u32, b: u32, base: u32, off: u32) void {
        c.put(0xa9000000 | (@as(u32, @intFromBool(load)) << 22) | ((off / 8) << 15) | (b << 10) | (base << 5) | a);
        // x8 is always the caller's stack result slot in standard callees.
        if (c.phase != .boundary and (base == sp or base == 8)) {
            c.s.stack_ops += 1;
            c.s.stack_bytes += 16;
            if (c.phase == .callee) c.s.callee_stack_ops += 1;
        }
    }
    fn lanes(c: *Code, load: bool, r: u32, width: u32, base: u32, off: u32) void {
        var k: u32 = 0;
        while (k < width) : (k += 2) c.pair(load, r + k, r + k + 1, base, off + k * 8);
    }
    fn frame(c: *Code, restore: bool, size: u32) void {
        if (!restore) c.put(0xd10003ff | (size << 10));
        c.pair(restore, 29, 30, sp, size - 16);
        if (restore) c.add(sp, sp, size) else c.add(29, sp, size - 16);
    }
    fn saves(c: *Code, restore: bool, mask: u32) void {
        var regs: [10]u32 = @splat(31);
        var m = mask & CALLEE_SAVED_MASK;
        var len: u32 = 0;
        while (m != 0) : (m &= m - 1) {
            regs[len] = @ctz(m);
            len += 1;
        }
        const size = (len + 1) / 2 * 16;
        if (!restore) c.put(0xd10003ff | (size << 10));
        var i: u32 = 0;
        while (i < len) : (i += 2) c.pair(restore, regs[i], regs[i + 1], sp, i * 8);
        if (restore) c.add(sp, sp, size);
    }
    fn emit(c: *Code, width: u32, fast: bool) !CodeStats {
        const result = (@as(u32, 1) << @intCast(width)) - 1;
        const fixed = (result << 9) | bit(19);
        const plan = try computeIpraPlan(.{ .functions = &.{
            .{ .calls = &.{ 1, 3 }, .local = fixed, .live = fixed | bit(20) },
            .{ .calls = &.{2}, .local = result },
            .{ .local = result },
            .{ .calls = &.{4}, .local = result },
            .{ .local = result },
        } });
        const root = plan.nodes[0];
        const saved = root.clobber | bit(root.arena);
        const counter: u32 = if (fast) root.scratch else 17;
        // Standard root frame: return slot, spills, arena/count, output, FP/LR.
        const spill = width * 8;
        const args = spill * 2;
        if (fast) {
            c.saves(false, saved);
            c.mov(root.link.?, 30);
            c.mov(root.arena, 0);
            c.mov(19, 3);
        } else {
            c.frame(false, args + 48);
            c.pair(false, 0, 2, sp, args);
            c.pair(false, 3, 31, sp, args + 16);
        }
        c.mov(counter, 2);
        for (0..width) |k| c.mov(9 + @as(u32, @intCast(k)), 1);
        const skip = c.n;
        c.put(0);
        c.phase = .loop;
        const start = c.n;
        var calls: [2]u32 = undefined;
        for (&calls) |*pc| {
            if (!fast) {
                c.lanes(false, 9, width, sp, spill);
                c.pair(true, 0, 17, sp, args);
                c.add(8, sp, 0);
            }
            pc.* = c.n;
            c.put(0);
            if (!fast) {
                c.lanes(true, 0, width, sp, 0);
                c.lanes(true, 9, width, sp, spill);
                c.pair(true, 31, 17, sp, args);
            }
            var k: u32 = 0;
            while (k < width) : (k += 1) c.put(0x8b000000 | (k << 16) | ((9 + k) << 5) | (9 + k));
        }
        c.put(0xf1000400 | (counter << 5) | counter);
        if (!fast) {
            c.put(0xf90003f1 | (((args + 8) / 8) << 10));
            c.s.stack_ops += 1;
            c.s.stack_bytes += 8;
        }
        c.put(0x54000001 | (((start -% c.n) & 0x7ffff) << 5));
        c.phase = .boundary;
        c.words[skip] = 0xb4000000 | ((c.n - skip) << 5) | counter;
        if (!fast) c.pair(true, 3, 31, sp, args + 16);
        c.lanes(false, 9, width, if (fast) 19 else 3, 0);
        if (fast) {
            c.mov(30, root.link.?);
            c.saves(true, saved);
        } else c.frame(true, args + 48);
        c.put(0xd65f03c0);
        c.phase = .callee;
        for (calls, 0..) |pc, i| {
            const mid = plan.nodes[1 + 2 * i];
            const leaf = plan.nodes[2 + 2 * i];
            c.words[pc] = 0x94000000 | (c.n - pc);
            if (fast) c.mov(mid.link.?, 30) else {
                c.frame(false, spill + 32);
                c.pair(false, 8, 31, sp, spill);
                c.add(8, sp, 0);
            }
            const bl = c.n;
            c.put(0);
            if (!fast) {
                c.lanes(true, 0, width, sp, 0);
                c.pair(true, 8, 31, sp, spill);
            }
            const tmp: u32 = if (fast) mid.scratch else 9;
            c.put(0xd2800000 | (@as(u32, @intCast(i + 1)) << 5) | tmp);
            var k: u32 = 0;
            while (k < width) : (k += 1) c.put(0x8b000000 | (tmp << 16) | (k << 5) | k);
            if (!fast) {
                c.lanes(false, 0, width, 8, 0);
                c.frame(true, spill + 32);
            }
            c.put(0xd65f0000 | (@as(u32, if (fast) mid.link.? else 30) << 5));
            c.words[bl] = 0x94000000 | (c.n - bl);
            const base: u32 = if (fast) leaf.scratch else 9;
            c.mov(base, if (fast) leaf.arena else 0);
            c.lanes(true, 0, width, base, 0);
            if (!fast) c.lanes(false, 0, width, 8, 0);
            c.put(0xd65f03c0);
        }
        c.s.instructions = c.n;
        return c.s;
    }
};
