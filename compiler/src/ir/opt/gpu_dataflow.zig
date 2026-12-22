//! Root-reachable SSA liveness, then closed linear intervals in instruction
//! order after DCE. Definition is the local value ID. Dead and unused values
//! end at definition. Phi operands are read at predecessor terminators.
//! Pressure counts overlapping retained value intervals, not physical registers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Pool = @import("../../codegen/gpu/ring_pool.zig").Pool;
pub const supported = @import("../../codegen/gpu/msl.zig").supported;
const Allocator = std.mem.Allocator;
const none = 65535;
const root = 256;
const produces = 512;
const indirect = 1024;

fn observable(f: *const ssa.Function, x: ssa.Inst) bool {
    if (x.op.isSideEffecting()) return true;
    switch (x.op) {
        .sfi_load8, .sfi_load64 => return true,
        .load8, .load16, .load32, .load64 => {
            const ptr = f.insts.get(x.lhs);
            const width: u64 = x.op.accessWidth();
            return ptr.op != .stack_alloc or x.rhs + width > ptr.lhs;
        },
        .sdiv, .udiv, .urem => {
            const d = f.insts.get(x.rhs);
            if (d.op != .const_u64 or d.constVal() == 0) return true;
            if (x.op != .sdiv or d.constVal() != std.math.maxInt(u64)) return false;
            const n = f.insts.get(x.lhs);
            return n.op != .const_u64 or n.constVal() == 1 << 63;
        },
        else => return false,
    }
}

fn extra(x: ssa.Inst) usize {
    return switch (x.op) {
        .call, .syscall, .phi => x.rhs,
        .call_indirect => @as(usize, x.rhs) + 1,
        .select, .atomic_cas, .memchr => 3,
        else => 0,
    };
}

fn pair(lo: u32, hi: u32) u32 {
    return (lo & none) | (hi << 16);
}

pub const Batch = struct {
    slab: []align(std.heap.page_size_min) u8,
    a: Allocator,
    io: std.Io,
    pool: ?Pool = null,
    offsets: []u32,
    peak: []u32,
    // Two parallel words per instruction: opcode/flags/count and
    // lhs/rhs (or index into the variable-arity use stream).
    meta: []u32,
    args: []u32,
    dead: []u32,
    last: []u32,
    scratch: []u32,
    edges: []u32,
    ready: bool = false,

    /// Requires verified SSA. Local IDs and operand counts reserve 16 bits.
    pub fn init(a: Allocator, io: std.Io, funcs: []const ssa.Function) !Batch {
        const m = funcs.len;
        if (m > std.math.maxInt(u32) / 32) return error.BatchTooLarge;
        var n: usize = 0;
        var e: usize = 0;
        for (funcs) |*f| {
            if (f.insts.len > none) return error.FunctionTooLarge;
            n += f.insts.len;
            for (0..f.insts.len) |i| {
                const count = extra(f.insts.get(i));
                if (count > none) return error.TooManyOperands;
                e += count;
            }
            if (n + e > std.math.maxInt(u32)) return error.BatchTooLarge;
        }
        const len = 2 * m + 2 + 5 * n + e;
        if (len > std.math.maxInt(u32)) return error.BatchTooLarge;
        const slab = try std.heap.page_allocator.alignedAlloc(u8, .fromByteUnits(std.heap.page_size_min), std.mem.alignForward(usize, len * 4, std.heap.pageSize()));
        errdefer std.heap.page_allocator.free(slab);
        const w = std.mem.bytesAsSlice(u32, slab);
        w[0] = @intCast(m);
        const data = w[2 * m + 2 ..];
        const b = Batch{
            .a = a,
            .io = io,
            .slab = slab,
            .offsets = w[1..][0 .. m + 1],
            .peak = w[m + 2 ..][0..m],
            .meta = data[0..n],
            .args = data[n..][0..n],
            .dead = data[2 * n ..][0..n],
            .last = data[3 * n ..][0..n],
            .scratch = data[4 * n ..][0..n],
            .edges = data[5 * n ..][0..e],
        };
        var cursor: u32 = 0;
        b.offsets[0] = 0;
        for (funcs, 0..) |*f, k| {
            const base = b.offsets[k];
            b.offsets[k + 1] = base + @as(u32, @intCast(f.insts.len));
            for (0..f.insts.len) |i| {
                const x = f.insts.get(i);
                const j = base + i;
                const at: u32 = @intCast(i);
                var flags: u32 = @backingInt(x.op);
                if (observable(f, x)) flags |= root;
                if (x.op.producesValue() and x.ty != .void) flags |= produces;
                const count: u32 = @intCast(extra(x));
                if (count != 0) {
                    flags |= indirect | (count << 16);
                    b.args[j] = cursor;
                    const out = b.edges[cursor..][0..count];
                    switch (x.op) {
                        .phi => for (f.phiArgsOf(i), out) |inc, *edge| {
                            edge.* = pair(inc.value, f.blocks.items[inc.block].inst_end - 1);
                        },
                        .call, .call_indirect, .syscall => {
                            for (f.callArgsOf(i), 0..) |arg, t| out[t] = pair(arg, at);
                            if (x.op == .call_indirect) out[count - 1] = pair(x.aux, at);
                        },
                        else => for ([_]u32{ x.lhs, x.rhs, x.aux }, out) |v, *edge| {
                            edge.* = pair(v, at);
                        },
                    }
                    cursor += count;
                } else b.args[j] = switch (x.op) {
                    .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .argument_area, .stack_alloc, .block, .trap, .jump, .unwind, .caught, .atomic_fence, .nop, .phi, .call, .syscall => ssa.NONE,
                    .atomic_load, .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64, .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => pair(x.lhs, none),
                    else => pair(x.lhs, x.rhs),
                };
                b.meta[j] = flags;
            }
        }
        return b;
    }

    pub fn deinit(b: *Batch) void {
        if (b.pool) |*p| p.deinit();
        std.heap.page_allocator.free(b.slab);
        b.* = undefined;
    }

    /// Independent worklist flood. Each instruction is pushed at most once.
    pub fn cpu(b: *Batch) void {
        for (b.peak, 0..) |*peak, k| {
            const base = b.offsets[k];
            const end = b.offsets[k + 1];
            const work = b.scratch[base..end];
            var top: usize = 0;
            for (base..end) |j| {
                b.last[j] = @intCast(j - base);
                b.dead[j] = @intFromBool(b.meta[j] & root == 0);
                if (b.dead[j] == 0) {
                    work[top] = @intCast(j);
                    top += 1;
                }
            }
            while (top != 0) {
                top -= 1;
                const j = work[top];
                const arg = b.args[j];
                const direct = [_]u32{ pair(arg, j - base), pair(arg >> 16, j - base) };
                const uses = if (b.meta[j] & indirect != 0) b.edges[arg..][0 .. b.meta[j] >> 16] else &direct;
                for (uses) |edge| {
                    const v = edge & none;
                    if (v == none) continue;
                    const id = base + v;
                    b.last[id] = @max(b.last[id], edge >> 16);
                    if (b.dead[id] != 0) {
                        b.dead[id] = 0;
                        work[top] = id;
                        top += 1;
                    }
                }
            }
            @memset(work, 0);
            peak.* = 0;
            var active: u32 = 0;
            for (base..end, work) |j, *expire| {
                if (b.dead[j] == 0 and b.meta[j] & produces != 0) {
                    active += 1;
                    work[b.last[j]] += 1;
                }
                peak.* = @max(peak.*, active);
                active -= expire.*;
            }
        }
        b.ready = true;
    }

    pub fn run(b: *Batch) !void {
        if (!supported or b.peak.len == 0) return b.cpu();
        b.ready = false;
        if (b.pool == null) b.pool = try Pool.wrap(b.a, b.io, &.{b.slab});
        const p = &b.pool.?;
        const pipe = try p.pipeline(shader, "flow");
        try p.begin();
        try p.dispatch(pipe, &.{0}, 32 * b.peak.len, 32);
        _ = try p.finish();
        b.ready = true;
    }

    /// Apply once to the unchanged input functions. Prefix ranks remap
    /// both block boundaries and forward references before any moves.
    pub fn applyDeadMask(b: *Batch, a: Allocator, funcs: []ssa.Function) !void {
        if (!b.ready or funcs.len != b.peak.len) return error.InvalidBatch;
        var max: usize = 0;
        var incoming: usize = 0;
        for (funcs, 0..) |*f, k| {
            if (f.insts.len != b.offsets[k + 1] - b.offsets[k]) return error.InvalidBatch;
            max = @max(max, f.insts.len);
            incoming = @max(incoming, f.phi_incomings.items.len);
        }
        const map = try a.alloc(u32, max + 1);
        defer a.free(map);
        const phi = try a.alloc(ssa.PhiIncoming, incoming);
        defer a.free(phi);
        for (funcs, 0..) |*f, k| {
            const mask = b.dead[b.offsets[k]..b.offsets[k + 1]];
            map[0] = 0;
            for (mask, 0..) |d, i| map[i + 1] = map[i] + 1 - d;
            for (f.blocks.items) |*block| {
                block.inst_start = map[block.inst_start];
                block.inst_end = map[block.inst_end];
            }
            var used: u32 = 0;
            for (mask, 0..) |d, i| if (d == 0) {
                var x = f.insts.get(i);
                if (x.op == .phi) {
                    @memcpy(phi[used..][0..x.rhs], f.phiArgsOf(i));
                    x.lhs = used;
                    used += x.rhs;
                }
                f.insts.set(map[i], x);
            };
            f.phi_incomings.shrinkRetainingCapacity(used);
            @memcpy(f.phi_incomings.items, phi[0..used]);
            f.insts.shrinkRetainingCapacity(map[mask.len]);
            @import("remap.zig").values(f, map);
        }
        b.ready = false;
    }
};

// One Apple SIMD group per function. Atomic minimum gives each value
// monotone state dead(2) -> pending(1) -> processed(0), even in cycles.
const shader =
    \\#include <metal_stdlib>
    \\using namespace metal;
    \\kernel void flow(device uint *w [[buffer(0)]],
    \\ uint k [[threadgroup_position_in_grid]], uint lane [[thread_index_in_threadgroup]]) {
    \\ uint m=w[0], total=w[m+1], base=w[k+1], n=w[k+2]-base;
    \\ device uint *meta=w+2*m+2+base, *args=meta+total;
    \\ device atomic_uint *state=(device atomic_uint *)(args+total);
    \\ device atomic_uint *last=state+total, *ends=last+total;
    \\ device uint *edges=w+2*m+2+5*total;
    \\ constexpr auto relaxed=memory_order_relaxed;
    \\ for(uint i=lane;i<n;i+=32){
    \\   atomic_store_explicit(state+i,(meta[i]&256)?1u:2u,relaxed);
    \\   atomic_store_explicit(last+i,i,relaxed);
    \\   atomic_store_explicit(ends+i,0u,relaxed);
    \\ }
    \\ bool changed;
    \\ do {
    \\   simdgroup_barrier(mem_flags::mem_device);
    \\   changed=false;
    \\   for(int i=int(n)-1-int(lane);i>=0;i-=32){
    \\     if(atomic_load_explicit(state+i,relaxed)!=1) continue;
    \\     atomic_store_explicit(state+i,0u,relaxed);
    \\     uint a=args[i], h=meta[i];
    \\     bool ext=(h&1024)!=0;
    \\     for(uint t=0;t<(ext?h>>16:2u);++t){
    \\       uint edge=ext?edges[a+t]:((a>>(16*t))&65535u)|(uint(i)<<16);
    \\       uint v=edge&65535u;
    \\       if(v==65535) continue;
    \\       atomic_fetch_max_explicit(last+v,edge>>16,relaxed);
    \\       if(atomic_fetch_min_explicit(state+v,1u,relaxed)==2) changed=true;
    \\     }
    \\   }
    \\ } while(simd_any(changed));
    \\ simdgroup_barrier(mem_flags::mem_device);
    \\ for(uint i=lane;i<n;i+=32){
    \\   if(atomic_load_explicit(state+i,relaxed)) atomic_store_explicit(state+i,1u,relaxed);
    \\   else if(meta[i]&512)
    \\     atomic_fetch_add_explicit(ends+atomic_load_explicit(last+i,relaxed),1u,relaxed);
    \\ }
    \\ simdgroup_barrier(mem_flags::mem_device);
    \\ if(!lane){
    \\   uint pressure=0, peak=0;
    \\   for(uint i=0;i<n;++i){
    \\     if((meta[i]&512) && !atomic_load_explicit(state+i,relaxed)) ++pressure;
    \\     peak=max(pressure,peak);
    \\     pressure-=atomic_load_explicit(ends+i,relaxed);
    \\   }
    \\   w[m+2+k]=peak;
    \\ }
    \\}
;
