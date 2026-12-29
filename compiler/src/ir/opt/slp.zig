//! Straight-line Superword-Level Parallelism (SLP) auto-vectorizer.
//!
//! Scans each basic block for groups of contiguous same-width scalar stores (16x u8, 8x u16, 4x u32/f32, 2x u64/f64),
//! builds a bounded bottom-up isomorphic expression DAG of vectorizable operations, checks memory alias safety and
//! scalar-vs-vector profitability, and emits 128-bit vector loads, ALU operations, and stores.
//!
//! Soundness invariants:
//! - Moving all N scalar stores in a seed group to the last store `last_store` is allowed only when no intervening
//!   instruction in `(first_store, last_store)` can observe or conflict with the 16-byte store span (no calls, traps,
//!   atomics, divisions, or potentially overlapping loads/stores).
//! - Merging N contiguous scalar loads into one `load128` at `last_load` is allowed only when all N loads reside in
//!   the same basic block and no intervening write or side effect in `(first_load, last_load)` can alias the 16-byte
//!   load span (including any seed store moved across the load window).
//! - Narrow integer right shifts (`lsr` for width < 8) vectorize only when the raw shifted operand is proven
//!   zero-extended to the lane width so high bits above the lane never leak into the shifted result.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const memory = @import("memory_ssa.zig");
const Plan = @import("rewrite.zig");
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Function = ssa.Function;
const Inst = ssa.Inst;
const IrType = ssa.IrType;
const Op = ssa.Op;
const V = ssa.VectorOp;
const Id = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const heap = std.heap;

const max_lanes: usize = 16;
const max_depth: u8 = 16;
const max_nodes: usize = 64;
const max_block_stores: usize = 512;
const max_groups_per_block: usize = 64;
const max_peel_hops: usize = 16;

comptime {
    assert(max_lanes == 16);
    assert(max_depth >= 4 and max_depth <= 32);
    assert(max_nodes >= 16 and max_nodes <= 256);
    assert(max_block_stores >= max_lanes);
}

/// Cheap pre-filter: requires non-cold, bounded size, and at least two scalar stores or FP loop phis.
pub fn candidate(f: *const Function) bool {
    if (f.attrs.cold or f.machine != null or f.blocks.items.len == 0 or f.insts.len > cost.flow_insts) return false;
    var stores: u32 = 0;
    var fp_phis: u32 = 0;
    for (f.insts.items(.op), f.insts.items(.ty)) |op, ty| {
        if (op.isStore() and op != .store128) {
            stores += 1;
            if (stores >= 2) return true;
        } else if (op == .phi and (ty == .f64 or ty == .f32)) {
            fp_phis += 1;
            if (fp_phis >= 2) return true;
        }
    }
    return false;
}

pub fn run(a: Allocator, f: *Function, scratch: Allocator) !bool {
    if (!candidate(f)) return false;
    var arena = heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();

    const n_insts = f.insts.len;
    const def_block = try s.alloc(BlockId, n_insts);
    @memset(def_block, NONE);
    for (f.blocks.items, 0..) |blk, b_idx| {
        @memset(def_block[blk.inst_start..blk.inst_end], @intCast(b_idx));
    }

    const use_count = try s.alloc(u32, n_insts);
    @memset(use_count, 0);
    for (0..n_insts) |i| {
        var it = f.operands(i);
        while (it.next()) |use| {
            if (use.value < n_insts) use_count[use.value] +|= 1;
        }
    }

    const block_edited = try s.alloc(bool, f.blocks.items.len);
    @memset(block_edited, false);

    var plan: Plan = .{ .a = s, .base = n_insts };
    var changed = false;
    for (f.blocks.items, 0..) |_, b_idx| {
        if (try vectorizeBlock(s, f, @intCast(b_idx), def_block, use_count, &plan)) {
            block_edited[b_idx] = true;
            changed = true;
        }
    }

    var fp_phis: u32 = 0;
    for (f.insts.items(.op), f.insts.items(.ty)) |op, ty| {
        if (op == .phi and (ty == .f64 or ty == .f32)) {
            fp_phis += 1;
            if (fp_phis >= 2) break;
        }
    }
    if (fp_phis >= 2) {
        if (try vectorizeLoopPhis(a, s, f, def_block, use_count, block_edited, &plan)) {
            changed = true;
        }
    }

    if (!changed) return false;
    _ = try plan.commit(a, f);
    return true;
}

const StoreInfo = struct {
    inst: Id,
    base: Id,
    offset: u64,
    width: u8,
};

fn storeBefore(_: void, x: StoreInfo, y: StoreInfo) bool {
    if (x.width != y.width) return x.width < y.width;
    if (x.base != y.base) return x.base < y.base;
    if (x.offset != y.offset) return x.offset < y.offset;
    return x.inst < y.inst;
}

const AcceptedStore = struct {
    first_store: Id,
    last_store: Id,
    span: memory.Access,
};

const AcceptedLoad = struct {
    emit_at: Id,
    span: memory.Access,
};

const AddrChoice = struct {
    ptr: Id,
    off: u32,
};

const LaneKind = enum {
    int,
    f32,
    f64,

    fn vecType(self: LaneKind, width: u8) IrType {
        return switch (self) {
            .f32 => .f32x4,
            .f64 => .f64x2,
            .int => switch (width) {
                1 => .u8x16,
                2 => .u16x8,
                4 => .u32x4,
                8 => .u64x2,
                else => unreachable,
            },
        };
    }
};

const NodeKind = enum {
    load,
    widen_f32_load,
    phi_seed,
    constant,
    splat,
    gather,
    binop,
    shift_imm,
    fneg,
};

const no_widen_pair: u16 = math.maxInt(u16);

const SharedWidenLoad = struct {
    addr: AddrChoice,
    emit_at: Id,
    span: memory.Access,
    lo_val: Id = NONE,
    hi_val: Id = NONE,
};

const TreeNode = struct {
    kind: NodeKind,
    lanes: [max_lanes]Id = @splat(NONE),
    vop: V = .vand128,
    vaux: u32 = 0,
    left: u16 = 0,
    right: u16 = 0,
    addr: AddrChoice = .{ .ptr = NONE, .off = 0 },
    first_load: Id = NONE,
    emit_at: Id = NONE,
    base: Id = NONE,
    base_off: u64 = 0,
    widen_loads: [2]Id = .{ NONE, NONE },
    widen_pair_id: u16 = no_widen_pair,
    widen_hi: bool = false,
    const_words: [2]u64 = .{ 0, 0 },
    splat_val: Id = NONE,
};

const Tree = struct {
    f: *const Function,
    blk_id: BlockId,
    def_block: []const BlockId,
    use_count: []const u32,
    accepted: []const AcceptedStore,
    width: u8,
    lane_count: u8,
    kind: LaneKind,
    is_phi_seed: bool = false,
    seed_stores: [max_lanes]Id = @splat(NONE),
    seed_phis: [max_lanes]Id = @splat(NONE),
    seed_nexts: [max_lanes]Id = @splat(NONE),
    store_span: memory.Access = undefined,
    first_store: Id = NONE,
    last_store: Id,
    nodes: [max_nodes]TreeNode = undefined,
    node_count: u16 = 0,
    internal_ops: u16 = 0,
    has_load: bool = false,
    scalar_cost: u32 = 0,
    vector_cost: u32 = 0,

    fn laneMask(self: *const Tree) u64 {
        return switch (self.width) {
            1 => 0xff,
            2 => 0xffff,
            4 => 0xffff_ffff,
            8 => math.maxInt(u64),
            else => unreachable,
        };
    }

    fn laneBits(self: *const Tree) u8 {
        return self.width * 8;
    }

    fn isAvailableBefore(self: *const Tree, v: Id, pos: Id) bool {
        if (v >= self.f.insts.len) return false;
        return self.def_block[v] != self.blk_id or v < pos;
    }

    fn isSeedStore(self: *const Tree, inst: Id) bool {
        for (self.seed_stores[0..self.lane_count]) |s| {
            if (s == inst) return true;
        }
        return false;
    }

    fn findNode(self: *const Tree, lanes: []const Id) ?u16 {
        for (self.nodes[0..self.node_count], 0..) |*nd, idx| {
            if (mem.eql(Id, nd.lanes[0..self.lane_count], lanes)) return @intCast(idx);
        }
        return null;
    }

    fn addNode(self: *Tree, node: TreeNode) ?u16 {
        if (self.node_count >= max_nodes) return null;
        const idx = self.node_count;
        self.nodes[idx] = node;
        self.node_count += 1;
        return idx;
    }

    /// Unwraps transparent copies, bit-preserving reinterprets, and no-op low-bit truncation masks.
    fn peel(self: *const Tree, raw: Id) Id {
        var v = raw;
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        const mask = self.laneMask();
        for (0..max_peel_hops) |_| {
            if (v >= ops.len) break;
            const x = self.f.insts.get(v);
            switch (x.op) {
                .copy => v = x.lhs,
                .reinterpret => {
                    const src_ty = tys[x.lhs];
                    const ok = switch (self.kind) {
                        .f32 => src_ty == .f32 or src_ty == .u32 or src_ty == .u64,
                        .f64 => src_ty == .f64 or src_ty == .u64 or src_ty == .ptr,
                        .int => switch (self.width) {
                            8 => src_ty == .u64 or src_ty == .ptr or src_ty == .f64,
                            4 => src_ty == .u64 or src_ty == .ptr or src_ty == .u32 or src_ty == .f32,
                            2 => src_ty == .u64 or src_ty == .ptr or src_ty == .u16,
                            1 => src_ty == .u64 or src_ty == .ptr or src_ty == .u8,
                            else => false,
                        },
                    };
                    if (!ok) break;
                    v = x.lhs;
                },
                .bit_and => {
                    if (self.kind != .int or self.width >= 8) break;
                    if (constValOf(self.f, x.rhs)) |c| {
                        if ((c & mask) == mask) {
                            v = x.lhs;
                            continue;
                        }
                    }
                    if (constValOf(self.f, x.lhs)) |c| {
                        if ((c & mask) == mask) {
                            v = x.rhs;
                            continue;
                        }
                    }
                    break;
                },
                else => break,
            }
        }
        return v;
    }

    fn build(self: *Tree, raw_lanes: []const Id, depth: u8) ?u16 {
        assert(raw_lanes.len == self.lane_count);
        var lanes: [max_lanes]Id = @splat(NONE);
        for (raw_lanes, 0..) |v, k| {
            lanes[k] = self.peel(v);
            if (!self.isAvailableBefore(lanes[k], self.last_store)) return null;
        }
        if (self.findNode(lanes[0..self.lane_count])) |existing| return existing;

        // 0. Loop-carried accumulator PHI seed -> directly reads the vectorized loop PHI.
        if (self.is_phi_seed and mem.eql(Id, lanes[0..self.lane_count], self.seed_phis[0..self.lane_count])) {
            var nd: TreeNode = .{ .kind = .phi_seed };
            @memcpy(nd.lanes[0..self.lane_count], lanes[0..self.lane_count]);
            return self.addNode(nd);
        }

        // 1. All constants -> packed constant vector.
        if (self.tryConstant(lanes[0..self.lane_count])) |idx| return idx;

        // 2. Identical scalar across all lanes -> splat.
        if (self.trySplat(lanes[0..self.lane_count])) |idx| return idx;

        // 3. Contiguous loads from the same base pointer in this block -> load128.
        if (self.tryLoad(lanes[0..self.lane_count])) |idx| return idx;

        // 4. Isomorphic vectorizable ALU operation (within depth and node budget).
        if (depth < max_depth) {
            if (self.tryOp(lanes[0..self.lane_count], depth)) |idx| return idx;
        }

        // 5. Fallback gather leaf (only for narrow lane counts where packing can amortize).
        return self.tryGather(lanes[0..self.lane_count]);
    }

    fn tryConstant(self: *Tree, lanes: []const Id) ?u16 {
        var words: [2]u64 = .{ 0, 0 };
        const bits: u32 = self.laneBits();
        const mask = self.laneMask();
        for (lanes, 0..) |v, k| {
            const c = constValOf(self.f, v) orelse return null;
            const lane_val = c & mask;
            const bit_pos: u32 = @intCast(k * bits);
            words[bit_pos / 64] |= lane_val << @intCast(bit_pos % 64);
        }
        var nd: TreeNode = .{ .kind = .constant, .const_words = words };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        return self.addNode(nd);
    }

    fn trySplat(self: *Tree, lanes: []const Id) ?u16 {
        const first = lanes[0];
        for (lanes[1..]) |v| if (v != first) return null;
        const ty = self.f.insts.items(.ty)[first];
        const ok = switch (self.width) {
            8 => ty.isIntOrPtr() or ty == .f64,
            4 => ty.isIntOrPtr() or ty == .f32,
            2, 1 => ty.isIntOrPtr(),
            else => false,
        };
        if (!ok) return null;
        var nd: TreeNode = .{ .kind = .splat, .splat_val = first };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        return self.addNode(nd);
    }

    fn tryLoad(self: *Tree, lanes: []const Id) ?u16 {
        const ops = self.f.insts.items(.op);
        const lhss = self.f.insts.items(.lhs);
        const rhss = self.f.insts.items(.rhs);

        const load_op: Op = switch (self.width) {
            1 => .load8,
            2 => .load16,
            4 => .load32,
            8 => .load64,
            else => return null,
        };
        var first_load: Id = math.maxInt(Id);
        var last_load: Id = 0;
        var base: Id = NONE;
        var off0: u64 = 0;

        for (lanes, 0..) |v, k| {
            if (ops[v] != load_op or self.def_block[v] != self.blk_id) return null;
            const p = constAddrBase(self.f, lhss[v]);
            const total = p.offset +% rhss[v];
            if (k == 0) {
                base = p.base;
                off0 = total;
            } else if (p.base != base or total < off0 or total -% off0 != @as(u64, k) * self.width) return null;

            if (v < first_load) first_load = v;
            if (v > last_load) last_load = v;
        }
        assert(first_load <= last_load);
        if (last_load >= self.last_store) return null;

        const addr = chooseAddr(
            self.f,
            self.def_block,
            self.blk_id,
            base,
            off0,
            lhss[lanes[0]],
            rhss[lanes[0]],
            last_load,
        ) orelse
            return null;
        const load_span = memory.Access.init(self.f, addr.ptr, addr.off, 16);

        // Verify no intervening store or side effect in `(first_load, last_load)` can alias `load_span`.
        if (!self.loadWindowSafe(first_load, last_load, load_span)) return null;

        var nd: TreeNode = .{
            .kind = .load,
            .addr = addr,
            .emit_at = last_load,
        };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        self.has_load = true;
        return self.addNode(nd);
    }

    fn loadWindowSafe(self: *const Tree, first_load: Id, last_load: Id, load_span: memory.Access) bool {
        const ops = self.f.insts.items(.op);
        const lhss = self.f.insts.items(.lhs);
        const auxs = self.f.insts.items(.aux);

        var m: Id = first_load + 1;
        while (m < last_load) : (m += 1) {
            const op = ops[m];
            if (op == .nop) continue;
            if (self.isSeedStore(m)) {
                if (self.store_span.overlapsExact(load_span, self.f)) return false;
                continue;
            }
            if (op.isStore()) {
                const w = op.accessWidth();
                if (w == 0) return false;
                const store_acc = memory.Access.init(self.f, lhss[m], auxs[m], w);
                if (store_acc.overlapsExact(load_span, self.f)) return false;
                continue;
            }
            if (op.isSideEffecting() or
                op == .udiv or op == .sdiv or op == .urem or
                (op.readsMemory() and !op.isLoad()))
            {
                return false;
            }
        }
        for (self.accepted) |prev| {
            if (prev.last_store > first_load and prev.last_store < last_load) {
                if (prev.span.overlapsExact(load_span, self.f)) return false;
            }
        }
        return true;
    }

    fn tryOp(self: *Tree, lanes: []const Id, depth: u8) ?u16 {
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        const op0 = ops[lanes[0]];
        const ty0 = tys[lanes[0]];

        for (lanes[1..]) |v| {
            if (ops[v] != op0 or tys[v] != ty0) return null;
        }
        // Reject duplicate scalar instructions inside one ALU bundle so we never double-count savings.
        for (lanes, 0..) |v, i| {
            for (lanes[i + 1 ..]) |u| if (v == u) return null;
        }

        if (op0 == .float_resize) {
            if (self.kind == .f64 and self.width == 8 and ty0 == .f64) {
                return self.tryWidenF32Load(lanes);
            }
            return null;
        }

        if (op0 == .fneg) {
            if ((self.kind == .f32 and ty0 == .f32) or (self.kind == .f64 and ty0 == .f64)) {
                var child: [max_lanes]Id = @splat(NONE);
                for (lanes, 0..) |v, k| child[k] = self.f.insts.items(.lhs)[v];
                const left = self.build(child[0..self.lane_count], depth + 1) orelse return null;
                var nd: TreeNode = .{ .kind = .fneg, .left = left };
                @memcpy(nd.lanes[0..self.lane_count], lanes);
                self.internal_ops += 1;
                return self.addNode(nd);
            }
            return null;
        }

        if (op0 == .shl or op0 == .lsr or op0 == .asr or op0 == .ror32 or op0 == .ror) {
            return self.tryShift(lanes, op0, depth);
        }

        const vop = mapBinaryVectorOp(op0, self.kind, self.width, ty0) orelse return null;
        // Only integer ops are bit-exact under operand swapping; FP `fadd`/`fmul` preserve operand-order NaN payloads.
        const commutative = self.kind == .int and !vop.ordered();

        var lhs_lanes: [max_lanes]Id = @splat(NONE);
        var rhs_lanes: [max_lanes]Id = @splat(NONE);
        lhs_lanes[0] = self.f.insts.items(.lhs)[lanes[0]];
        rhs_lanes[0] = self.f.insts.items(.rhs)[lanes[0]];
        const l0_peeled = self.peel(lhs_lanes[0]);
        const r0_peeled = self.peel(rhs_lanes[0]);

        for (lanes[1..], 1..) |v, k| {
            const lk = self.f.insts.items(.lhs)[v];
            const rk = self.f.insts.items(.rhs)[v];
            if (commutative and self.preferSwapped(l0_peeled, r0_peeled, self.peel(lk), self.peel(rk), k)) {
                lhs_lanes[k] = rk;
                rhs_lanes[k] = lk;
            } else {
                lhs_lanes[k] = lk;
                rhs_lanes[k] = rk;
            }
        }

        const saved_count = self.node_count;
        const saved_ops = self.internal_ops;
        const saved_load = self.has_load;

        const left = self.build(lhs_lanes[0..self.lane_count], depth + 1) orelse {
            self.node_count = saved_count;
            self.internal_ops = saved_ops;
            self.has_load = saved_load;
            return null;
        };
        const right = self.build(rhs_lanes[0..self.lane_count], depth + 1) orelse {
            self.node_count = saved_count;
            self.internal_ops = saved_ops;
            self.has_load = saved_load;
            return null;
        };

        var nd: TreeNode = .{
            .kind = .binop,
            .vop = vop,
            .vaux = vop.encode(),
            .left = left,
            .right = right,
        };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        self.internal_ops += 1;
        return self.addNode(nd);
    }

    fn preferSwapped(self: *const Tree, l0: Id, r0: Id, lk: Id, rk: Id, k: usize) bool {
        const direct = self.pairAffinity(l0, lk, k) + self.pairAffinity(r0, rk, k);
        const swapped = self.pairAffinity(l0, rk, k) + self.pairAffinity(r0, lk, k);
        return swapped > direct;
    }

    fn pairAffinity(self: *const Tree, a: Id, b: Id, k: usize) u8 {
        if (a == b) return 4;
        const ops = self.f.insts.items(.op);
        const oa = ops[a];
        const ob = ops[b];
        if (oa != ob) return 0;
        if (oa == .const_u64) return 3;
        if (oa.isLoad() and oa.accessWidth() == self.width) {
            const pa = constAddrBase(self.f, self.f.insts.items(.lhs)[a]);
            const pb = constAddrBase(self.f, self.f.insts.items(.lhs)[b]);
            if (pa.base == pb.base) {
                const da = pa.offset +% self.f.insts.items(.rhs)[a];
                const db = pb.offset +% self.f.insts.items(.rhs)[b];
                if (db -% da == @as(u64, k) * self.width) return 5;
            }
        }
        return 1;
    }

    fn tryShift(self: *Tree, lanes: []const Id, op: Op, depth: u8) ?u16 {
        if (self.kind != .int) return null;
        const bits = self.laneBits();
        // Every lane must share the exact same constant shift amount.
        const raw_amt = constValOf(self.f, self.f.insts.items(.rhs)[lanes[0]]) orelse return null;
        for (lanes[1..]) |v| {
            const amt = constValOf(self.f, self.f.insts.items(.rhs)[v]) orelse return null;
            if (amt != raw_amt) return null;
        }

        const lhss = self.f.insts.items(.lhs);
        var vop: V = undefined;
        var turn_by: u8 = 0;

        switch (op) {
            .shl => {
                const eff: u8 = @intCast(raw_amt & 63);
                if (eff == 0 or eff >= bits) return null;
                vop = .vshli;
                turn_by = eff;
            },
            .lsr => {
                const eff: u8 = @intCast(raw_amt & 63);
                if (eff == 0 or eff >= bits) return null;
                if (self.width < 8) {
                    for (lanes) |v| {
                        if (!memory.zeroExtended(self.f, lhss[v], self.width)) return null;
                    }
                }
                vop = .vshri;
                turn_by = eff;
            },
            .asr => {
                if (self.width != 8) return null;
                const eff: u8 = @intCast(raw_amt & 63);
                if (eff == 0 or eff >= 64) return null;
                vop = .vsari;
                turn_by = eff;
            },
            .ror32 => {
                if (self.width != 4) return null;
                const eff: u8 = @intCast(raw_amt % 32);
                if (eff == 0) return null;
                vop = .vroli;
                turn_by = 32 - eff;
            },
            .ror => {
                if (self.width != 8) return null;
                const eff: u8 = @intCast(raw_amt & 63);
                if (eff == 0) return null;
                vop = .vroli;
                turn_by = 64 - eff;
            },
            else => return null,
        }

        var child: [max_lanes]Id = @splat(NONE);
        for (lanes, 0..) |v, k| child[k] = lhss[v];

        const saved_count = self.node_count;
        const saved_ops = self.internal_ops;
        const saved_load = self.has_load;
        const left = self.build(child[0..self.lane_count], depth + 1) orelse {
            self.node_count = saved_count;
            self.internal_ops = saved_ops;
            self.has_load = saved_load;
            return null;
        };
        const turn: V.Turn = .{ .width = bits, .by = turn_by };
        var nd: TreeNode = .{
            .kind = .shift_imm,
            .vop = vop,
            .vaux = turn.encode(vop),
            .left = left,
        };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        self.internal_ops += 1;
        return self.addNode(nd);
    }

    fn tryWidenF32Load(self: *Tree, lanes: []const Id) ?u16 {
        assert(lanes.len == 2);
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        const lhss = self.f.insts.items(.lhs);
        const rhss = self.f.insts.items(.rhs);

        var loads: [2]Id = .{ NONE, NONE };
        var base: Id = NONE;
        var off0: u64 = 0;

        for (lanes, 0..) |v, k| {
            const raw_src = lhss[v];
            if (raw_src >= ops.len or tys[raw_src] != .f32) return null;
            const lv = peelF32Load(self.f, raw_src);
            if (lv >= ops.len or ops[lv] != .load32 or self.def_block[lv] != self.blk_id) return null;
            const p = constAddrBase(self.f, lhss[lv]);
            const total = p.offset +% rhss[lv];
            if (k == 0) {
                base = p.base;
                off0 = total;
            } else if (p.base != base or total < off0 or total -% off0 != 4) {
                return null;
            }
            loads[k] = lv;
        }
        if (loads[0] == loads[1]) return null;
        const first_load = @min(loads[0], loads[1]);
        const last_load = @max(loads[0], loads[1]);
        if (last_load >= self.last_store) return null;

        const addr = chooseAddr(
            self.f,
            self.def_block,
            self.blk_id,
            base,
            off0,
            lhss[loads[0]],
            rhss[loads[0]],
            last_load,
        ) orelse return null;
        const load_span = memory.Access.init(self.f, addr.ptr, addr.off, 8);
        if (!self.loadWindowSafe(first_load, last_load, load_span)) return null;

        var nd: TreeNode = .{
            .kind = .widen_f32_load,
            .addr = addr,
            .first_load = first_load,
            .emit_at = last_load,
            .base = base,
            .base_off = off0,
            .widen_loads = loads,
        };
        @memcpy(nd.lanes[0..2], lanes);
        self.has_load = true;
        self.internal_ops += 1;
        return self.addNode(nd);
    }

    fn tryGather(self: *Tree, lanes: []const Id) ?u16 {
        // Gathering 8 or 16 arbitrary scalars into a 128-bit vector is rarely profitable.
        if (self.lane_count > 4) return null;
        const tys = self.f.insts.items(.ty);
        for (lanes) |v| {
            const ty = tys[v];
            const ok = switch (self.width) {
                8 => ty.isIntOrPtr() or ty == .f64,
                4 => ty.isIntOrPtr() or ty == .f32,
                else => false,
            };
            if (!ok) return null;
        }
        var nd: TreeNode = .{ .kind = .gather };
        @memcpy(nd.lanes[0..self.lane_count], lanes);
        return self.addNode(nd);
    }

    /// Computes exact internal tree use counts and checks whether vector cost strictly beats scalar cost.
    fn profitable(self: *Tree) bool {
        if (self.node_count == 0) return false;
        // Require either vectorized ALU work, contiguous load-to-store copy, or >=4-lane constant store.
        if (self.internal_ops == 0 and !self.has_load and self.lane_count < 4) return false;

        // Count how many uses of each scalar instruction in the tree come from inside the tree (including seed stores).
        const root_idx = self.node_count - 1;
        var sc: u32 = if (self.is_phi_seed) 0 else @as(u32, self.lane_count) * 2; // N scalar stores
        var vc: u32 = if (self.is_phi_seed) 0 else 2; // 1 store128

        for (self.nodes[0..self.node_count], 0..) |*nd, idx| {
            switch (nd.kind) {
                .phi_seed => {},
                .load => {
                    const saved = self.countSavedLanes(nd, idx == root_idx);
                    sc += saved * 2;
                    vc += 2;
                },
                .widen_f32_load => {
                    const saved_cvt = self.countSavedLanes(nd, idx == root_idx);
                    var saved_loads: u32 = 0;
                    for (0..2) |k| {
                        const cvt_v = nd.lanes[k];
                        const internal = self.countInternalUses(cvt_v, idx == root_idx);
                        if (self.use_count[cvt_v] <= internal and
                            self.peelChainUsesF32(self.f.insts.items(.lhs)[cvt_v], nd.widen_loads[k]) and
                            self.use_count[nd.widen_loads[k]] <= 1)
                        {
                            saved_loads += 1;
                        }
                    }
                    sc += saved_cvt * 2 + saved_loads * 2;
                    vc += 4;
                },
                .constant => {
                    vc += if (nd.const_words[0] == nd.const_words[1]) 1 else 2;
                },
                .splat => {
                    vc += if (self.width == 2) 3 else 1;
                },
                .gather => {
                    vc += if (self.lane_count == 2) (if (self.kind != .int) 3 else 2) else 7;
                },
                .fneg => {
                    const saved = self.countSavedLanes(nd, idx == root_idx);
                    sc += saved;
                    vc += 2; // splat sign bit + vxor128
                },
                .shift_imm => {
                    const saved = self.countSavedLanes(nd, idx == root_idx);
                    sc += saved;
                    vc += 1;
                },
                .binop => {
                    const saved = self.countSavedLanes(nd, idx == root_idx);
                    sc += saved * scalarOpCost(nd.vop);
                    vc += vectorOpCost(nd.vop);
                },
            }
        }
        self.scalar_cost = sc;
        self.vector_cost = vc;
        return vc < sc;
    }

    /// Counts lanes of `nd` whose scalar instructions become dead once the seed stores are replaced.
    fn countSavedLanes(self: *const Tree, nd: *const TreeNode, is_root: bool) u32 {
        if (self.is_phi_seed and is_root) return self.lane_count;
        var saved: u32 = 0;
        for (nd.lanes[0..self.lane_count]) |v| {
            // An instruction with external uses stays live after vectorization, so it saves zero scalar work.
            const internal = self.countInternalUses(v, is_root);
            if (self.use_count[v] <= internal) saved += 1;
        }
        return saved;
    }

    fn peelChainUsesF32(self: *const Tree, raw: Id, target: Id) bool {
        var v = raw;
        const ops = self.f.insts.items(.op);
        for (0..max_peel_hops) |_| {
            if (v == target) return true;
            if (v >= ops.len or self.use_count[v] > 1) return false;
            const x = self.f.insts.get(v);
            if (x.op == .copy or x.op == .reinterpret) {
                v = x.lhs;
                continue;
            }
            return false;
        }
        return v == target;
    }

    fn countInternalUses(self: *const Tree, target: Id, is_root: bool) u32 {
        var count: u32 = 0;
        if (is_root) {
            for (self.seed_stores[0..self.lane_count]) |s| {
                if (self.peelChainUses(self.f.insts.items(.rhs)[s], target)) count += 1;
            }
        }
        for (self.nodes[0..self.node_count]) |*parent| {
            switch (parent.kind) {
                .binop, .shift_imm, .fneg => {
                    for (parent.lanes[0..self.lane_count]) |p| {
                        const inst = self.f.insts.get(p);
                        if (self.peelChainUses(inst.lhs, target)) count += 1;
                        if (parent.kind == .binop and self.peelChainUses(inst.rhs, target)) count += 1;
                    }
                },
                else => {},
            }
        }
        return count;
    }

    /// True if `raw` equals `target` or reaches `target` through single-use peeled wrapper instructions.
    fn peelChainUses(self: *const Tree, raw: Id, target: Id) bool {
        var v = raw;
        const ops = self.f.insts.items(.op);
        const mask = self.laneMask();
        for (0..max_peel_hops) |_| {
            if (v == target) return true;
            if (v >= ops.len or self.use_count[v] > 1) return false;
            const x = self.f.insts.get(v);
            switch (x.op) {
                .copy, .reinterpret => v = x.lhs,
                .bit_and => {
                    if (self.kind != .int or self.width >= 8) return false;
                    if (constValOf(self.f, x.rhs)) |c| {
                        if ((c & mask) == mask) {
                            v = x.lhs;
                            continue;
                        }
                    }
                    if (constValOf(self.f, x.lhs)) |c| {
                        if ((c & mask) == mask) {
                            v = x.rhs;
                            continue;
                        }
                    }
                    return false;
                },
                else => return false,
            }
        }
        return v == target;
    }

    /// Emits tree nodes (loads at their `emit_at`, ALU ops staged at `stage_pos`), returning the root vector ID.
    fn emitBody(
        self: *const Tree,
        plan: *Plan,
        shared_widens: []const SharedWidenLoad,
        phi_vec: Id,
    ) !Id {
        assert(self.node_count > 0);
        var vals: [max_nodes]Id = @splat(NONE);
        const vec_ty = self.kind.vecType(self.width);

        // Pass 1: emit contiguous vector loads and unpaired 8-byte f32->f64 widen loads at their `emit_at`.
        for (self.nodes[0..self.node_count], 0..) |*nd, idx| {
            if (nd.kind == .load) {
                const loaded = try plan.emit(.{
                    .op = .load128,
                    .ty = vec_ty,
                    .lhs = nd.addr.ptr,
                    .rhs = nd.addr.off,
                });
                try plan.stage(nd.emit_at, .insert);
                vals[idx] = loaded;
            } else if (nd.kind == .widen_f32_load) {
                if (nd.widen_pair_id != no_widen_pair) {
                    const sw = shared_widens[nd.widen_pair_id];
                    vals[idx] = if (nd.widen_hi) sw.hi_val else sw.lo_val;
                    assert(vals[idx] != NONE);
                } else {
                    const w64 = try plan.emit(.{
                        .op = .load64,
                        .ty = .u64,
                        .lhs = nd.addr.ptr,
                        .rhs = nd.addr.off,
                    });
                    const v = try plan.emit(.{
                        .op = .v128,
                        .ty = V.vsplat64.valueType(),
                        .lhs = w64,
                        .rhs = w64,
                        .aux = V.vsplat64.encode(),
                    });
                    const widened = try plan.emit(.{
                        .op = .v128,
                        .ty = .f64x2,
                        .lhs = v,
                        .rhs = v,
                        .aux = V.vf32_to_f64_lo.encode(),
                    });
                    try plan.stage(nd.emit_at, .insert);
                    vals[idx] = widened;
                }
            }
        }

        // Pass 2: emit all remaining nodes in bottom-up topological order (children always have smaller indices).
        for (self.nodes[0..self.node_count], 0..) |*nd, idx| {
            if (nd.kind == .load or nd.kind == .widen_f32_load) continue;
            vals[idx] = switch (nd.kind) {
                .load, .widen_f32_load => unreachable,
                .phi_seed => blk: {
                    assert(phi_vec != NONE);
                    break :blk phi_vec;
                },
                .constant => try emitConstant(plan, nd.const_words),
                .splat => try emitSplat(plan, self.f, nd.splat_val, self.width),
                .gather => try emitGather(plan, self.f, nd.lanes[0..self.lane_count], self.width),
                .binop => blk: {
                    assert(nd.left < idx);
                    assert(nd.right < idx);
                    break :blk try plan.emit(.{
                        .op = .v128,
                        .ty = nd.vop.valueType(),
                        .lhs = vals[nd.left],
                        .rhs = vals[nd.right],
                        .aux = nd.vaux,
                    });
                },
                .shift_imm => blk: {
                    assert(nd.left < idx);
                    break :blk try plan.emit(.{
                        .op = .v128,
                        .ty = nd.vop.valueType(),
                        .lhs = vals[nd.left],
                        .rhs = vals[nd.left],
                        .aux = nd.vaux,
                    });
                },
                .fneg => blk: {
                    assert(nd.left < idx);
                    const sign_word: u64 = if (self.kind == .f32)
                        0x8000_0000_8000_0000
                    else
                        @as(u64, 1) << 63;
                    const mask_vec = try emitConstant(plan, .{ sign_word, sign_word });
                    break :blk try plan.emit(.{
                        .op = .v128,
                        .ty = V.vxor128.valueType(),
                        .lhs = vals[nd.left],
                        .rhs = mask_vec,
                        .aux = V.vxor128.encode(),
                    });
                },
            };
        }

        const root_val = vals[self.node_count - 1];
        assert(root_val != NONE);
        return root_val;
    }

    /// Emits all loads at their `emit_at` positions, then ALU ops and `store128` at `last_store`.
    fn emitStore(self: *const Tree, plan: *Plan, store_addr: AddrChoice, shared_widens: []const SharedWidenLoad) !void {
        const root_val = try self.emitBody(plan, shared_widens, NONE);
        _ = try plan.emit(.{
            .op = .store128,
            .ty = .void,
            .lhs = store_addr.ptr,
            .rhs = root_val,
            .aux = store_addr.off,
        });
        try plan.stage(self.last_store, .replace);

        for (self.seed_stores[0..self.lane_count]) |s| {
            if (s == self.last_store) continue;
            _ = try plan.emit(.{ .op = .nop, .ty = .void });
            try plan.stage(s, .replace);
        }
    }
};

fn emitConstant(plan: *Plan, words: [2]u64) !Id {
    const lo = try plan.emit(Inst.makeConst(.u64, words[0]));
    if (words[0] == words[1]) {
        return plan.emit(.{
            .op = .v128,
            .ty = V.vsplat64.valueType(),
            .lhs = lo,
            .rhs = lo,
            .aux = V.vsplat64.encode(),
        });
    }
    const hi = try plan.emit(Inst.makeConst(.u64, words[1]));
    return plan.emit(.{ .op = .v128, .ty = V.vwords.valueType(), .lhs = lo, .rhs = hi, .aux = V.vwords.encode() });
}

fn emitSplat(plan: *Plan, f: *const Function, v: Id, width: u8) !Id {
    const ty = f.insts.items(.ty)[v];
    return switch (width) {
        8 => plan.emit(.{ .op = .v128, .ty = V.vsplat64.valueType(), .lhs = v, .rhs = v, .aux = V.vsplat64.encode() }),
        4 => blk: {
            const word = if (ty == .f32)
                try plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = v })
            else
                v;
            break :blk plan.emit(.{
                .op = .v128,
                .ty = V.vsplat32.valueType(),
                .lhs = word,
                .rhs = word,
                .aux = V.vsplat32.encode(),
            });
        },
        2 => blk: {
            const masked = try plan.immediate(.bit_and, v, 0xffff);
            const rep = try plan.immediate(.mul, masked, 0x0001_0001_0001_0001);
            break :blk plan.emit(.{
                .op = .v128,
                .ty = V.vsplat64.valueType(),
                .lhs = rep,
                .rhs = rep,
                .aux = V.vsplat64.encode(),
            });
        },
        1 => plan.emit(.{ .op = .v128, .ty = V.splat.valueType(), .lhs = v, .rhs = v, .aux = V.splat.encode() }),
        else => unreachable,
    };
}

fn emitGather(plan: *Plan, f: *const Function, lanes: []const Id, width: u8) !Id {
    const tys = f.insts.items(.ty);
    if (width == 8) {
        assert(lanes.len == 2);
        const lo = if (tys[lanes[0]] == .f64)
            try plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = lanes[0] })
        else
            lanes[0];
        const hi = if (tys[lanes[1]] == .f64)
            try plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = lanes[1] })
        else
            lanes[1];
        return plan.emit(.{ .op = .v128, .ty = V.vwords.valueType(), .lhs = lo, .rhs = hi, .aux = V.vwords.encode() });
    }
    assert(width == 4 and lanes.len == 4);
    var words: [4]Id = undefined;
    for (lanes, 0..) |v, k| {
        words[k] = if (tys[v] == .f32)
            try plan.emit(.{ .op = .reinterpret, .ty = .u64, .lhs = v })
        else
            v;
    }
    const lo0 = try plan.immediate(.bit_and, words[0], 0xffff_ffff);
    const lo1 = try plan.immediate(.shl, words[1], 32);
    const lo = try plan.binary(.bit_or, lo0, lo1);
    const hi0 = try plan.immediate(.bit_and, words[2], 0xffff_ffff);
    const hi1 = try plan.immediate(.shl, words[3], 32);
    const hi = try plan.binary(.bit_or, hi0, hi1);
    return plan.emit(.{ .op = .v128, .ty = V.vwords.valueType(), .lhs = lo, .rhs = hi, .aux = V.vwords.encode() });
}

fn constValOf(f: *const Function, id: Id) ?u64 {
    if (id >= f.insts.len) return null;
    const x = f.insts.get(id);
    if (x.op == .const_u64) return x.constVal();
    return null;
}

fn chooseAddr(
    f: *const Function,
    def_block: []const BlockId,
    blk_id: BlockId,
    base: Id,
    off0: u64,
    orig_ptr: Id,
    orig_off: u32,
    emit_pos: Id,
) ?AddrChoice {
    const max_off = math.maxInt(u32) - 16;
    if (off0 <= max_off and base < f.insts.len and f.insts.items(.ty)[base].isIntOrPtr()) {
        if (def_block[base] != blk_id or base < emit_pos) {
            return .{ .ptr = base, .off = @intCast(off0) };
        }
    }
    if (orig_off <= max_off and orig_ptr < f.insts.len and f.insts.items(.ty)[orig_ptr].isIntOrPtr()) {
        if (def_block[orig_ptr] != blk_id or orig_ptr < emit_pos) {
            return .{ .ptr = orig_ptr, .off = orig_off };
        }
    }
    return null;
}

fn mapBinaryVectorOp(op: Op, kind: LaneKind, width: u8, ty: IrType) ?V {
    switch (kind) {
        .f32 => {
            if (ty != .f32) return null;
            return switch (op) {
                .fadd => .vadd_f32x4,
                .fsub => .vsub_f32x4,
                .fmul => .vmul_f32x4,
                .fdiv => .vdiv_f32x4,
                else => null,
            };
        },
        .f64 => {
            if (ty != .f64) return null;
            return switch (op) {
                .fadd => .vadd_f64x2,
                .fsub => .vsub_f64x2,
                .fmul => .vmul_f64x2,
                .fdiv => .vdiv_f64x2,
                else => null,
            };
        },
        .int => {
            if (!ty.isIntOrPtr()) return null;
            return switch (op) {
                .add => switch (width) {
                    1 => .vadd_u8x16,
                    2 => .vadd_u16x8,
                    4 => .vadd_u32x4,
                    8 => .vadd_u64x2,
                    else => null,
                },
                .sub => switch (width) {
                    1 => .vsub_u8x16,
                    2 => .vsub_u16x8,
                    4 => .vsub_u32x4,
                    8 => .vsub_u64x2,
                    else => null,
                },
                .mul => switch (width) {
                    1 => .vmul_u8x16,
                    2 => .vmul_u16x8,
                    4 => .vmul_u32x4,
                    8 => .vmul_u64x2,
                    else => null,
                },
                .bit_and => .vand128,
                .bit_or => .vor128,
                .bit_xor => .vxor128,
                else => null,
            };
        },
    }
}

fn scalarOpCost(vop: V) u32 {
    return switch (vop) {
        .vdiv_f32x4, .vdiv_f64x2 => 4,
        .vmul_u8x16,
        .vmul_u16x8,
        .vmul_u32x4,
        .vmul_u64x2,
        .vadd_f32x4,
        .vsub_f32x4,
        .vmul_f32x4,
        .vadd_f64x2,
        .vsub_f64x2,
        .vmul_f64x2,
        => 2,
        else => 1,
    };
}

fn vectorOpCost(vop: V) u32 {
    return switch (vop) {
        .vmul_u64x2, .vdiv_f32x4, .vdiv_f64x2 => 4,
        .vmul_u8x16 => 3,
        .vmul_u16x8, .vmul_u32x4, .vadd_f32x4, .vsub_f32x4, .vmul_f32x4, .vadd_f64x2, .vsub_f64x2, .vmul_f64x2 => 2,
        else => 1,
    };
}

fn detectLaneKind(f: *const Function, width: u8, vals: []const Id) LaneKind {
    if (width != 4 and width != 8) return .int;
    const want_ty: IrType = if (width == 4) .f32 else .f64;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    for (vals) |raw| {
        var v = raw;
        var found = false;
        for (0..max_peel_hops) |_| {
            if (v >= ops.len) break;
            if (tys[v] == want_ty) {
                found = true;
                break;
            }
            const x = f.insts.get(v);
            if (x.op == .copy or x.op == .reinterpret) {
                v = x.lhs;
                continue;
            }
            break;
        }
        if (!found) return .int;
    }
    return if (width == 4) .f32 else .f64;
}

fn storeWindowSafe(
    f: *const Function,
    seed_stores: []const Id,
    first_store: Id,
    last_store: Id,
    store_span: memory.Access,
    accepted: []const AcceptedStore,
    accepted_loads: []const AcceptedLoad,
) bool {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);

    var m: Id = first_store + 1;
    while (m < last_store) : (m += 1) {
        if (mem.findScalar(Id, seed_stores, m) != null) continue;
        const op = ops[m];
        if (op == .nop) continue;
        if (op.isStore()) {
            const w = op.accessWidth();
            if (w == 0) return false;
            const acc = memory.Access.init(f, lhss[m], auxs[m], w);
            if (acc.overlapsExact(store_span, f)) return false;
            continue;
        }
        if (op.isLoad() or op == .peek128) {
            const w = op.accessWidth();
            if (w == 0) return false;
            const acc = memory.Access.init(f, lhss[m], rhss[m], w);
            if (acc.overlapsExact(store_span, f)) return false;
            continue;
        }
        if (op.isSideEffecting() or op.readsMemory() or op == .udiv or op == .sdiv or op == .urem) return false;
    }
    for (accepted) |prev| {
        const overlaps_range = prev.last_store >= first_store and prev.first_store <= last_store;
        if (overlaps_range and prev.span.overlapsExact(store_span, f)) return false;
    }
    for (accepted_loads) |prev_load| {
        if (prev_load.emit_at > first_store and prev_load.emit_at < last_store) {
            if (prev_load.span.overlapsExact(store_span, f)) return false;
        }
    }
    return true;
}

/// Peels only constant-offset pointer arithmetic (`copy`, `reinterpret`, `add`/`sub`/`gep` by a constant),
/// preserving dynamic base pointers such as loop chunk pointers `gep(base, i, stride)` with exact offsets.
fn constAddrBase(f: *const Function, ptr: Id) struct { base: Id, offset: u64 } {
    var cur = ptr;
    var off: u64 = 0;
    const ops = f.insts.items(.op);
    for (0..max_peel_hops) |_| {
        if (cur >= ops.len) break;
        const x = f.insts.get(cur);
        switch (x.op) {
            .copy, .reinterpret => cur = x.lhs,
            .add => if (constValOf(f, x.rhs)) |c| {
                off +%= c;
                cur = x.lhs;
            } else if (constValOf(f, x.lhs)) |c| {
                off +%= c;
                cur = x.rhs;
            } else break,
            .sub => if (constValOf(f, x.rhs)) |c| {
                off -%= c;
                cur = x.lhs;
            } else break,
            .gep => if (constValOf(f, x.rhs)) |c| {
                off +%= c *% x.aux;
                cur = x.lhs;
            } else break,
            else => break,
        }
    }
    return .{ .base = cur, .offset = off };
}

fn peelF32Load(f: *const Function, raw: Id) Id {
    var v = raw;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    for (0..max_peel_hops) |_| {
        if (v >= ops.len) break;
        const x = f.insts.get(v);
        switch (x.op) {
            .copy => v = x.lhs,
            .reinterpret => {
                const st = tys[x.lhs];
                if (st != .f32 and st != .u32 and st != .u64) break;
                v = x.lhs;
            },
            else => break,
        }
    }
    return v;
}

fn emitPack(plan: *Plan, f: *const Function, vals: []const Id, width: u8) !Id {
    const bits: u32 = width * 8;
    const mask: u64 = if (width == 8) math.maxInt(u64) else (@as(u64, 1) << @intCast(bits)) - 1;
    var words: [2]u64 = .{ 0, 0 };
    var all_const = true;
    for (vals, 0..) |v, k| {
        if (constValOf(f, v)) |c| {
            const bit_pos: u32 = @intCast(k * bits);
            words[bit_pos / 64] |= (c & mask) << @intCast(bit_pos % 64);
        } else {
            all_const = false;
            break;
        }
    }
    if (all_const) return emitConstant(plan, words);
    var all_same = true;
    for (vals[1..]) |v| {
        if (v != vals[0]) {
            all_same = false;
            break;
        }
    }
    if (all_same) return emitSplat(plan, f, vals[0], width);
    return emitGather(plan, f, vals, width);
}

fn extractFpLanes(plan: *Plan, vec: Id, width: u8, kind: LaneKind) ![max_lanes]Id {
    var out: [max_lanes]Id = @splat(NONE);
    const w0 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = vec, .rhs = vec, .aux = V.vword0.encode() });
    const w1 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = vec, .rhs = vec, .aux = V.vword1.encode() });
    if (width == 8) {
        assert(kind == .f64);
        out[0] = try plan.emit(.{ .op = .reinterpret, .ty = .f64, .lhs = w0 });
        out[1] = try plan.emit(.{ .op = .reinterpret, .ty = .f64, .lhs = w1 });
        return out;
    }
    assert(width == 4 and kind == .f32);
    const hi0 = try plan.immediate(.lsr, w0, 32);
    const hi1 = try plan.immediate(.lsr, w1, 32);
    out[0] = try plan.emit(.{ .op = .reinterpret, .ty = .f32, .lhs = w0 });
    out[1] = try plan.emit(.{ .op = .reinterpret, .ty = .f32, .lhs = hi0 });
    out[2] = try plan.emit(.{ .op = .reinterpret, .ty = .f32, .lhs = w1 });
    out[3] = try plan.emit(.{ .op = .reinterpret, .ty = .f32, .lhs = hi1 });
    return out;
}

const WidenRef = struct {
    tree_idx: u16,
    node_idx: u16,
};

fn sharedLoadWindowSafe(
    f: *const Function,
    first_load: Id,
    last_load: Id,
    span: memory.Access,
    accepted_stores: []const AcceptedStore,
) bool {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const auxs = f.insts.items(.aux);
    var m: Id = first_load + 1;
    while (m < last_load) : (m += 1) {
        const op = ops[m];
        if (op == .nop) continue;
        if (op.isStore()) {
            const w = op.accessWidth();
            if (w == 0) return false;
            const store_acc = memory.Access.init(f, lhss[m], auxs[m], w);
            if (store_acc.overlapsExact(span, f)) return false;
            continue;
        }
        if (op.isSideEffecting() or
            op == .udiv or op == .sdiv or op == .urem or
            (op.readsMemory() and !op.isLoad()))
        {
            return false;
        }
    }
    for (accepted_stores) |prev| {
        if (prev.last_store >= first_load and prev.first_store <= last_load) {
            if (prev.span.overlapsExact(span, f)) return false;
        }
    }
    return true;
}

/// Pairs adjacent 8-byte `widen_f32_load` leaves across accepted trees in `blk_id` into shared 16-byte
/// `load128` + `(vf32_to_f64_lo, vf32_to_f64_hi)` bundles so AVX2 pairs them into a single `vcvtps2pd ymm, [mem]`.
fn pairWidenLoads(
    s: Allocator,
    f: *const Function,
    blk_id: BlockId,
    def_block: []const BlockId,
    trees: []Tree,
    accepted_stores: []const AcceptedStore,
) ![]SharedWidenLoad {
    var refs: ArrayList(WidenRef) = .empty;
    for (trees, 0..) |*t, ti| {
        for (t.nodes[0..t.node_count], 0..) |*nd, ni| {
            if (nd.kind == .widen_f32_load) {
                try refs.append(s, .{ .tree_idx = @intCast(ti), .node_idx = @intCast(ni) });
            }
        }
    }
    if (refs.items.len < 2) return &.{};

    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    var shared: ArrayList(SharedWidenLoad) = .empty;

    for (refs.items, 0..) |r0, i| {
        const nd0 = &trees[r0.tree_idx].nodes[r0.node_idx];
        if (nd0.widen_pair_id != no_widen_pair) continue;
        for (refs.items[i + 1 ..]) |r1| {
            const nd1 = &trees[r1.tree_idx].nodes[r1.node_idx];
            if (nd1.widen_pair_id != no_widen_pair) continue;
            if (nd0.base != nd1.base) continue;
            const lo_ref: WidenRef = if (nd0.base_off +% 8 == nd1.base_off)
                r0
            else if (nd1.base_off +% 8 == nd0.base_off)
                r1
            else
                continue;
            const hi_ref: WidenRef = if (lo_ref.tree_idx == r0.tree_idx and lo_ref.node_idx == r0.node_idx) r1 else r0;
            const lo_nd = &trees[lo_ref.tree_idx].nodes[lo_ref.node_idx];
            const hi_nd = &trees[hi_ref.tree_idx].nodes[hi_ref.node_idx];
            const min_first = @min(lo_nd.first_load, hi_nd.first_load);
            const max_last = @max(lo_nd.emit_at, hi_nd.emit_at);
            const min_last = @min(lo_nd.emit_at, hi_nd.emit_at);
            const min_limit = @min(trees[lo_ref.tree_idx].last_store, trees[hi_ref.tree_idx].last_store);
            const emit_at = if (max_last < min_limit) max_last else if (min_last < min_limit) min_last else continue;
            const addr = chooseAddr(
                f,
                def_block,
                blk_id,
                lo_nd.base,
                lo_nd.base_off,
                lhss[lo_nd.widen_loads[0]],
                rhss[lo_nd.widen_loads[0]],
                emit_at,
            ) orelse continue;
            const span = memory.Access.init(f, addr.ptr, addr.off, 16);
            if (!sharedLoadWindowSafe(f, min_first, max_last, span, accepted_stores)) continue;

            const pair_id: u16 = @intCast(shared.items.len);
            try shared.append(s, .{ .addr = addr, .emit_at = emit_at, .span = span });
            lo_nd.widen_pair_id = pair_id;
            lo_nd.widen_hi = false;
            hi_nd.widen_pair_id = pair_id;
            hi_nd.widen_hi = true;
            break;
        }
    }
    return shared.items;
}

fn emitSharedWidens(plan: *Plan, shared: []SharedWidenLoad) !void {
    for (shared) |*sw| {
        const vec = try plan.emit(.{
            .op = .load128,
            .ty = .f32x4,
            .lhs = sw.addr.ptr,
            .rhs = sw.addr.off,
        });
        sw.lo_val = try plan.emit(.{
            .op = .v128,
            .ty = .f64x2,
            .lhs = vec,
            .rhs = vec,
            .aux = V.vf32_to_f64_lo.encode(),
        });
        sw.hi_val = try plan.emit(.{
            .op = .v128,
            .ty = .f64x2,
            .lhs = vec,
            .rhs = vec,
            .aux = V.vf32_to_f64_hi.encode(),
        });
        try plan.stage(sw.emit_at, .insert);
    }
}

fn vectorizeBlock(
    s: Allocator,
    f: *const Function,
    blk_id: BlockId,
    def_block: []const BlockId,
    use_count: []const u32,
    plan: *Plan,
) !bool {
    const blk = f.blocks.items[blk_id];
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);

    var stores: ArrayList(StoreInfo) = .empty;
    var i: Id = blk.inst_start + 1;
    while (i < blk.inst_end - 1) : (i += 1) {
        const op = ops[i];
        if (!op.isStore() or op == .store128) continue;
        const w = op.accessWidth();
        if (w != 1 and w != 2 and w != 4 and w != 8) continue;
        const p = constAddrBase(f, lhss[i]);
        if (stores.items.len >= max_block_stores) break;
        try stores.append(s, .{
            .inst = i,
            .base = p.base,
            .offset = p.offset +% auxs[i],
            .width = w,
        });
    }
    if (stores.items.len < 2) return false;

    mem.sortUnstable(StoreInfo, stores.items, {}, storeBefore);
    const used = try s.alloc(bool, stores.items.len);
    @memset(used, false);
    var accepted: [max_groups_per_block]AcceptedStore = undefined;
    var accepted_trees: ArrayList(Tree) = .empty;
    var accepted_addrs: ArrayList(AddrChoice) = .empty;
    var accepted_len: usize = 0;
    var accepted_loads: ArrayList(AcceptedLoad) = .empty;

    var idx: usize = 0;
    while (idx < stores.items.len and accepted_len < max_groups_per_block) : (idx += 1) {
        if (used[idx]) continue;
        const head = stores.items[idx];
        const lane_count: u8 = @intCast(16 / head.width);
        assert(lane_count >= 2 and lane_count <= max_lanes);

        var run_indices: [max_lanes]usize = undefined;
        var seed_stores: [max_lanes]Id = @splat(NONE);
        var seed_vals: [max_lanes]Id = @splat(NONE);
        run_indices[0] = idx;
        seed_stores[0] = head.inst;
        seed_vals[0] = rhss[head.inst];

        var found: u8 = 1;
        var scan: usize = idx + 1;
        while (scan < stores.items.len and found < lane_count) : (scan += 1) {
            if (used[scan]) continue;
            const cur = stores.items[scan];
            if (cur.width != head.width or cur.base != head.base) break;
            const want_off = head.offset +% @as(u64, found) * head.width;
            if (cur.offset < want_off) continue;
            if (cur.offset > want_off) break;
            run_indices[found] = scan;
            seed_stores[found] = cur.inst;
            seed_vals[found] = rhss[cur.inst];
            found += 1;
        }
        if (found != lane_count) continue;

        var first_s: Id = math.maxInt(Id);
        var last_s: Id = 0;
        for (seed_stores[0..lane_count]) |st| {
            if (st < first_s) first_s = st;
            if (st > last_s) last_s = st;
        }
        assert(first_s < last_s);

        const store_addr = chooseAddr(
            f,
            def_block,
            blk_id,
            head.base,
            head.offset,
            lhss[head.inst],
            auxs[head.inst],
            last_s,
        ) orelse continue;
        const store_span = memory.Access.init(f, store_addr.ptr, store_addr.off, 16);
        if (!storeWindowSafe(
            f,
            seed_stores[0..lane_count],
            first_s,
            last_s,
            store_span,
            accepted[0..accepted_len],
            accepted_loads.items,
        )) {
            continue;
        }

        const kind = detectLaneKind(f, head.width, seed_vals[0..lane_count]);
        var tree: Tree = .{
            .f = f,
            .blk_id = blk_id,
            .def_block = def_block,
            .use_count = use_count,
            .accepted = accepted[0..accepted_len],
            .width = head.width,
            .lane_count = lane_count,
            .kind = kind,
            .seed_stores = seed_stores,
            .store_span = store_span,
            .first_store = first_s,
            .last_store = last_s,
        };
        if (tree.build(seed_vals[0..lane_count], 0) == null) continue;
        if (!tree.profitable()) continue;

        for (tree.nodes[0..tree.node_count]) |*nd| {
            if (nd.kind == .load) {
                try accepted_loads.append(s, .{
                    .emit_at = nd.emit_at,
                    .span = memory.Access.init(f, nd.addr.ptr, nd.addr.off, 16),
                });
            } else if (nd.kind == .widen_f32_load) {
                try accepted_loads.append(s, .{
                    .emit_at = nd.emit_at,
                    .span = memory.Access.init(f, nd.addr.ptr, nd.addr.off, 8),
                });
            }
        }
        try accepted_trees.append(s, tree);
        try accepted_addrs.append(s, store_addr);
        for (run_indices[0..lane_count]) |ri| used[ri] = true;
        accepted[accepted_len] = .{ .first_store = first_s, .last_store = last_s, .span = store_span };
        accepted_len += 1;
    }

    if (accepted_len == 0) return false;
    const shared = try pairWidenLoads(s, f, blk_id, def_block, accepted_trees.items, accepted[0..accepted_len]);
    try emitSharedWidens(plan, shared);
    for (accepted_trees.items, accepted_addrs.items) |*tree, addr| {
        try tree.emitStore(plan, addr, shared);
    }
    return true;
}

const UseGraph = struct {
    starts: []u32,
    users: []Id,

    fn build(s: Allocator, f: *const Function) !UseGraph {
        const n = f.insts.len;
        const counts = try s.alloc(u32, n);
        @memset(counts, 0);
        var total: usize = 0;
        for (0..n) |i| {
            var it = f.operands(i);
            while (it.next()) |use| {
                if (use.value < n) {
                    counts[use.value] += 1;
                    total += 1;
                }
            }
        }
        const starts = try s.alloc(u32, n + 1);
        var acc: u32 = 0;
        for (0..n) |i| {
            starts[i] = acc;
            acc += counts[i];
            counts[i] = starts[i];
        }
        starts[n] = acc;
        const users = try s.alloc(Id, total);
        for (0..n) |i| {
            var it = f.operands(i);
            while (it.next()) |use| {
                if (use.value < n) {
                    users[counts[use.value]] = @intCast(i);
                    counts[use.value] += 1;
                }
            }
        }
        return .{ .starts = starts, .users = users };
    }

    fn of(self: UseGraph, v: Id) []const Id {
        return self.users[self.starts[v]..self.starts[v + 1]];
    }
};

const PhiCand = struct {
    phi: Id,
    init_val: Id,
    next_val: Id,
    ty: IrType,
    next_op: Op,
    load_width: u8,
    load_base: Id,
    load_offset: u64,
};

fn phiCandBefore(_: void, x: PhiCand, y: PhiCand) bool {
    if (x.ty != y.ty) return @backingInt(x.ty) < @backingInt(y.ty);
    if (x.next_op != y.next_op) return @backingInt(x.next_op) < @backingInt(y.next_op);
    if (x.load_width != y.load_width) return x.load_width < y.load_width;
    if (x.load_base != y.load_base) return x.load_base < y.load_base;
    if (x.load_offset != y.load_offset) return x.load_offset < y.load_offset;
    return x.phi < y.phi;
}

const LoadKey = struct {
    base: Id = NONE,
    offset: u64 = 0,
    width: u8 = 0,
};

fn findPrimaryLoad(f: *const Function, def_block: []const BlockId, latch: BlockId, root: Id, depth: u8) LoadKey {
    if (depth == 0 or root >= f.insts.len or def_block[root] != latch) return .{};
    const x = f.insts.get(root);
    if (x.op == .load32 or x.op == .load64) {
        const p = constAddrBase(f, x.lhs);
        return .{ .base = p.base, .offset = p.offset +% x.rhs, .width = x.op.accessWidth() };
    }
    switch (x.op) {
        .copy, .reinterpret, .float_resize, .fneg => return findPrimaryLoad(f, def_block, latch, x.lhs, depth - 1),
        .fadd, .fsub, .fmul, .fdiv => {
            const kl = findPrimaryLoad(f, def_block, latch, x.lhs, depth - 1);
            const kr = findPrimaryLoad(f, def_block, latch, x.rhs, depth - 1);
            if (kl.width == 0) return kr;
            if (kr.width == 0) return kl;
            if (kl.base != kr.base) return if (kl.base < kr.base) kl else kr;
            return if (kl.offset <= kr.offset) kl else kr;
        },
        else => return .{},
    }
}

const PhiExit = union(enum) {
    exit_phis: struct {
        exit_blk: BlockId,
        phis: [max_lanes]Id,
    },
    direct_next: BlockId,
    direct_phi: BlockId,
};

const PendingPhiGroup = struct {
    init_vals: [max_lanes]Id,
    exit: PhiExit,
};

fn markLoopBlocks(s: Allocator, f: *const Function, head: BlockId, latch: BlockId) ![]bool {
    const in_loop = try s.alloc(bool, f.blocks.items.len);
    @memset(in_loop, false);
    in_loop[head] = true;
    if (latch == head) return in_loop;
    var work: ArrayList(BlockId) = .empty;
    in_loop[latch] = true;
    try work.append(s, latch);
    while (work.items.len > 0) {
        const b = work.pop().?;
        for (f.predsOf(b)) |p| {
            if (!in_loop[p]) {
                in_loop[p] = true;
                try work.append(s, p);
            }
        }
    }
    return in_loop;
}

fn isTreeNodeInst(tree: *const Tree, v: Id) bool {
    for (tree.nodes[0..tree.node_count]) |*nd| {
        if (nd.kind == .phi_seed) continue;
        for (nd.lanes[0..tree.lane_count]) |lane| {
            if (lane == v) return true;
        }
    }
    return false;
}

fn uniqueSinglePredExit(f: *const Function, from: BlockId, in_loop: []const bool) ?BlockId {
    const term = f.terminator(from);
    if (term.op != .branch) return null;
    var found: ?BlockId = null;
    for ([_]BlockId{ term.rhs, term.aux }) |succ| {
        if (in_loop[succ]) continue;
        if (found != null and found.? != succ) return null;
        found = succ;
    }
    const exit_blk = found orelse return null;
    const preds = f.predsOf(exit_blk);
    return if (preds.len == 1 and preds[0] == from) exit_blk else null;
}

fn classifyPhiExit(
    f: *const Function,
    dom: *const ssa.DomInfo,
    def_block: []const BlockId,
    uses: UseGraph,
    head: BlockId,
    latch: BlockId,
    in_loop: []const bool,
    tree: *const Tree,
    used_exit_phis: []const bool,
) ?PhiExit {
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lane_count = tree.lane_count;
    const phi_ty = tys[tree.seed_phis[0]];

    var phi_ext_count: usize = 0;
    var next_ext_count: usize = 0;
    var phi_only_in_root = true;

    for (0..lane_count) |k| {
        const pk = tree.seed_phis[k];
        const nk = tree.seed_nexts[k];
        for (uses.of(pk)) |u| {
            const ub = def_block[u];
            if (in_loop[ub]) {
                if (!isTreeNodeInst(tree, u)) return null;
                if (u != nk) phi_only_in_root = false;
            } else {
                phi_ext_count += 1;
            }
        }
        for (uses.of(nk)) |u| {
            if (u == pk) continue;
            if (in_loop[def_block[u]]) return null;
            next_ext_count += 1;
        }
    }

    // Case E3: rotated loop with matching scalar exit PHIs in one exit block.
    if (phi_ext_count == 0 and next_ext_count == lane_count) {
        var exit_blk: BlockId = NONE;
        var exit_phis: [max_lanes]Id = @splat(NONE);
        var ok = true;
        for (0..lane_count) |k| {
            const nk = tree.seed_nexts[k];
            const pk = tree.seed_phis[k];
            var ep: Id = NONE;
            for (uses.of(nk)) |u| {
                if (u == pk) continue;
                if (ep != NONE) {
                    ok = false;
                    break;
                }
                ep = u;
            }
            if (!ok or ep == NONE or ops[ep] != .phi or tys[ep] != phi_ty or used_exit_phis[ep]) {
                ok = false;
                break;
            }
            const eb = def_block[ep];
            if (in_loop[eb] or (exit_blk != NONE and exit_blk != eb)) {
                ok = false;
                break;
            }
            exit_blk = eb;
            // Verify `latch` appears exactly once and supplies `nk`, and every other pred can hold a pack.
            var latch_hits: usize = 0;
            for (f.phiArgsOf(ep)) |inc| {
                if (inc.block == latch) {
                    if (inc.value != nk) {
                        ok = false;
                        break;
                    }
                    latch_hits += 1;
                } else {
                    const pt = f.terminator(inc.block).op;
                    if (pt != .jump and pt != .branch) {
                        ok = false;
                        break;
                    }
                }
            }
            if (!ok or latch_hits != 1) {
                ok = false;
                break;
            }
            for (exit_phis[0..k]) |prev_ep| {
                if (prev_ep == ep) ok = false;
            }
            exit_phis[k] = ep;
        }
        if (ok and exit_blk != NONE) {
            return .{ .exit_phis = .{ .exit_blk = exit_blk, .phis = exit_phis } };
        }
    }

    // Case E1: single-predecessor exit from `latch` consuming `next[k]` directly.
    if (phi_ext_count == 0 and next_ext_count > 0) {
        if (uniqueSinglePredExit(f, latch, in_loop)) |exit_blk| {
            var all_dom = true;
            for (0..lane_count) |k| {
                const nk = tree.seed_nexts[k];
                const pk = tree.seed_phis[k];
                for (uses.of(nk)) |u| {
                    if (u == pk) continue;
                    if (!dom.dominates(exit_blk, def_block[u])) all_dom = false;
                }
            }
            if (all_dom) return .{ .direct_next = exit_blk };
        }
    }

    // Case E2: non-rotated loop exiting directly from `head` to a single-predecessor exit consuming `phi[k]`.
    if (next_ext_count == 0 and phi_ext_count > 0 and phi_only_in_root) {
        if (uniqueSinglePredExit(f, head, in_loop)) |exit_blk| {
            var all_dom = true;
            for (0..lane_count) |k| {
                const pk = tree.seed_phis[k];
                for (uses.of(pk)) |u| {
                    if (in_loop[def_block[u]]) continue;
                    if (!dom.dominates(exit_blk, def_block[u])) all_dom = false;
                }
            }
            if (all_dom) return .{ .direct_phi = exit_blk };
        }
    }

    return null;
}

fn firstNonPhi(f: *const Function, blk_id: BlockId) Id {
    const blk = f.blocks.items[blk_id];
    const ops = f.insts.items(.op);
    var i: Id = blk.inst_start + 1;
    while (i < blk.inst_end and ops[i] == .phi) : (i += 1) {}
    assert(i < blk.inst_end);
    return i;
}

fn phiIncomingFrom(f: *const Function, phi_id: Id, pred: BlockId) ?Id {
    for (f.phiArgsOf(phi_id)) |inc| {
        if (inc.block == pred) return inc.value;
    }
    return null;
}

fn emitPhiGroup(
    a: Allocator,
    f: *Function,
    dom: *const ssa.DomInfo,
    plan: *Plan,
    head: BlockId,
    entry: BlockId,
    latch: BlockId,
    tree: *const Tree,
    group: PendingPhiGroup,
    shared_widens: []const SharedWidenLoad,
) !void {
    const lane_count = tree.lane_count;
    const vec_ty = tree.kind.vecType(tree.width);
    const latch_term: Id = f.blocks.items[latch].inst_end - 1;

    // For `exit_phis`, hoist `init_vec` into a common dominating predecessor of `entry` and `exit_blk` when
    // both edges carry identical initial values, so loop and exit PHIs share one vector incoming home.
    var shared_pred: BlockId = NONE;
    var init_vec: Id = NONE;
    switch (group.exit) {
        .exit_phis => |ep| {
            const preds = f.predsOf(ep.exit_blk);
            for (preds) |p| {
                if (p == latch or !dom.dominates(p, entry)) continue;
                var same = true;
                for (0..lane_count) |k| {
                    const pv = phiIncomingFrom(f, ep.phis[k], p) orelse {
                        same = false;
                        break;
                    };
                    if (pv != group.init_vals[k]) {
                        same = false;
                        break;
                    }
                }
                if (same) {
                    shared_pred = p;
                    break;
                }
            }
        },
        .direct_next, .direct_phi => {},
    }

    const pack_blk = if (shared_pred != NONE) shared_pred else entry;
    init_vec = try emitPack(plan, f, group.init_vals[0..lane_count], tree.width);
    try plan.stage(f.blocks.items[pack_blk].inst_end - 1, .insert);

    const phi_start: u32 = @intCast(f.phi_incomings.items.len);
    const vec_phi = try plan.emit(.{
        .op = .phi,
        .ty = vec_ty,
        .lhs = phi_start,
        .rhs = 2,
        .aux = head,
    });
    try plan.stage(f.blocks.items[head].inst_start + 1, .insert);

    const vec_next = try tree.emitBody(plan, shared_widens, vec_phi);
    try plan.stage(latch_term, .insert);

    try f.phi_incomings.append(a, .{ .block = entry, .value = init_vec });
    try f.phi_incomings.append(a, .{ .block = latch, .value = vec_next });

    switch (group.exit) {
        .exit_phis => |ep| {
            const args0 = f.phiArgsOf(ep.phis[0]);
            const n_preds: u32 = @intCast(args0.len);
            var exit_inc_vals: [16]ssa.PhiIncoming = undefined;
            assert(n_preds <= exit_inc_vals.len);
            for (args0, 0..) |inc, idx| {
                if (inc.block == latch) {
                    exit_inc_vals[idx] = .{ .block = latch, .value = vec_next };
                } else if (inc.block == shared_pred) {
                    exit_inc_vals[idx] = .{ .block = inc.block, .value = init_vec };
                } else {
                    var pvals: [max_lanes]Id = @splat(NONE);
                    for (0..lane_count) |k| {
                        pvals[k] = phiIncomingFrom(f, ep.phis[k], inc.block).?;
                    }
                    const pv = try emitPack(plan, f, pvals[0..lane_count], tree.width);
                    try plan.stage(f.blocks.items[inc.block].inst_end - 1, .insert);
                    exit_inc_vals[idx] = .{ .block = inc.block, .value = pv };
                }
            }
            const exit_start: u32 = @intCast(f.phi_incomings.items.len);
            const vec_exit_phi = try plan.emit(.{
                .op = .phi,
                .ty = vec_ty,
                .lhs = exit_start,
                .rhs = n_preds,
                .aux = ep.exit_blk,
            });
            try plan.stage(f.blocks.items[ep.exit_blk].inst_start + 1, .insert);
            try f.phi_incomings.appendSlice(a, exit_inc_vals[0..n_preds]);

            const extracted = try extractFpLanes(plan, vec_exit_phi, tree.width, tree.kind);
            try plan.stage(firstNonPhi(f, ep.exit_blk), .insert);
            for (0..lane_count) |k| {
                try plan.replace(ep.phis[k], extracted[k]);
            }
        },
        .direct_next => |exit_blk| {
            const extracted = try extractFpLanes(plan, vec_next, tree.width, tree.kind);
            try plan.stage(firstNonPhi(f, exit_blk), .insert);
            for (0..lane_count) |k| {
                try plan.replace(tree.seed_phis[k], group.init_vals[k]);
                try plan.replace(tree.seed_nexts[k], extracted[k]);
            }
        },
        .direct_phi => |exit_blk| {
            const extracted = try extractFpLanes(plan, vec_phi, tree.width, tree.kind);
            try plan.stage(firstNonPhi(f, exit_blk), .insert);
            for (0..lane_count) |k| {
                try plan.replace(tree.seed_nexts[k], group.init_vals[k]);
                try plan.replace(tree.seed_phis[k], extracted[k]);
            }
        },
    }
}

fn vectorizeLoopPhis(
    a: Allocator,
    s: Allocator,
    f: *Function,
    def_block: []const BlockId,
    use_count: []const u32,
    block_edited: []const bool,
    plan: *Plan,
) !bool {
    const dom = try ssa.computeDominators(s, f);
    const uses = try UseGraph.build(s, f);
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const used_exit_phis = try s.alloc(bool, f.insts.len);
    @memset(used_exit_phis, false);

    var changed = false;
    for (f.blocks.items, 0..) |blk, b_idx| {
        const head: BlockId = @intCast(b_idx);
        const preds = f.predsOf(head);
        if (preds.len != 2) continue;
        const d0 = dom.dominates(head, preds[0]);
        const d1 = dom.dominates(head, preds[1]);
        if (d0 == d1) continue;
        const latch = if (d0) preds[0] else preds[1];
        const entry = if (d0) preds[1] else preds[0];
        if (entry == head or block_edited[latch]) continue;
        const et = f.terminator(entry).op;
        const lt = f.terminator(latch).op;
        if ((et != .jump and et != .branch) or (lt != .jump and lt != .branch)) continue;

        var cands: ArrayList(PhiCand) = .empty;
        var p: Id = blk.inst_start + 1;
        while (p < blk.inst_end and ops[p] == .phi) : (p += 1) {
            const ty = tys[p];
            if (ty != .f64 and ty != .f32) continue;
            const args = f.phiArgsOf(p);
            if (args.len != 2) continue;
            const k = @intFromBool(args[0].block == latch);
            const next_val = args[1 - k].value;
            const init_val = args[k].value;
            if (def_block[next_val] != latch) continue;
            const nop = ops[next_val];
            if (nop != .fadd and nop != .fsub and nop != .fmul and nop != .fdiv and nop != .fneg) continue;
            if (tys[next_val] != ty) continue;
            const lk = findPrimaryLoad(f, def_block, latch, next_val, 8);
            if (lk.width == 0) continue;
            try cands.append(s, .{
                .phi = p,
                .init_val = init_val,
                .next_val = next_val,
                .ty = ty,
                .next_op = nop,
                .load_width = lk.width,
                .load_base = lk.base,
                .load_offset = lk.offset,
            });
        }
        if (cands.items.len < 2) continue;
        mem.sortUnstable(PhiCand, cands.items, {}, phiCandBefore);

        const in_loop = try markLoopBlocks(s, f, head, latch);
        const used_cand = try s.alloc(bool, cands.items.len);
        @memset(used_cand, false);
        var trees: ArrayList(Tree) = .empty;
        var groups: ArrayList(PendingPhiGroup) = .empty;

        var idx: usize = 0;
        while (idx < cands.items.len and trees.items.len < max_groups_per_block) : (idx += 1) {
            if (used_cand[idx]) continue;
            const first = cands.items[idx];
            const width: u8 = if (first.ty == .f64) 8 else 4;
            const lane_count: u8 = 16 / width;
            const kind: LaneKind = if (first.ty == .f64) .f64 else .f32;

            var run_idx: [max_lanes]usize = undefined;
            var seed_phis: [max_lanes]Id = @splat(NONE);
            var seed_nexts: [max_lanes]Id = @splat(NONE);
            var init_vals: [max_lanes]Id = @splat(NONE);
            run_idx[0] = idx;
            seed_phis[0] = first.phi;
            seed_nexts[0] = first.next_val;
            init_vals[0] = first.init_val;

            var found: u8 = 1;
            var scan: usize = idx + 1;
            while (scan < cands.items.len and found < lane_count) : (scan += 1) {
                if (used_cand[scan]) continue;
                const cur = cands.items[scan];
                if (cur.ty != first.ty or
                    cur.next_op != first.next_op or
                    cur.load_width != first.load_width or
                    cur.load_base != first.load_base) break;
                const want_off = first.load_offset +% @as(u64, found) * first.load_width;
                if (cur.load_offset < want_off) continue;
                if (cur.load_offset > want_off) break;
                run_idx[found] = scan;
                seed_phis[found] = cur.phi;
                seed_nexts[found] = cur.next_val;
                init_vals[found] = cur.init_val;
                found += 1;
            }
            if (found != lane_count) continue;

            var tree: Tree = .{
                .f = f,
                .blk_id = latch,
                .def_block = def_block,
                .use_count = use_count,
                .accepted = &.{},
                .width = width,
                .lane_count = lane_count,
                .kind = kind,
                .is_phi_seed = true,
                .seed_phis = seed_phis,
                .seed_nexts = seed_nexts,
                .last_store = f.blocks.items[latch].inst_end - 1,
            };
            if (tree.build(seed_nexts[0..lane_count], 0) == null) continue;
            // Require the tree to actually consume the PHI seed (so we never vectorize unrelated expressions).
            const uses_seed = for (tree.nodes[0..tree.node_count]) |*nd| {
                if (nd.kind == .phi_seed) break true;
            } else false;
            if (!uses_seed or !tree.profitable()) continue;

            const exit_info = classifyPhiExit(
                f,
                &dom,
                def_block,
                uses,
                head,
                latch,
                in_loop,
                &tree,
                used_exit_phis,
            ) orelse continue;
            if (exit_info == .exit_phis) {
                const ep = exit_info.exit_phis;
                if (f.phiArgsOf(ep.phis[0]).len > 16) continue;
                for (0..lane_count) |k| used_exit_phis[ep.phis[k]] = true;
            }

            try trees.append(s, tree);
            try groups.append(s, .{ .init_vals = init_vals, .exit = exit_info });
            for (run_idx[0..lane_count]) |ri| used_cand[ri] = true;
        }

        if (trees.items.len == 0) continue;
        const shared = try pairWidenLoads(s, f, latch, def_block, trees.items, &.{});
        try emitSharedWidens(plan, shared);
        for (trees.items, groups.items) |*tree, grp| {
            try emitPhiGroup(a, f, &dom, plan, head, entry, latch, tree, grp, shared);
        }
        changed = true;
    }
    return changed;
}

// ============================================================================
// Tests
// ============================================================================

fn expectInterpMatch(
    a: Allocator,
    orig: *const Function,
    opt: *const Function,
    in_a: []const u8,
    in_b: []const u8,
    out_len: usize,
) !void {
    var m_orig: ssa.Module = .{};
    defer m_orig.deinit(a);
    _ = try m_orig.addFunction(a, try orig.clone(a));
    var m_opt: ssa.Module = .{};
    defer m_opt.deinit(a);
    _ = try m_opt.addFunction(a, try opt.clone(a));

    var io_orig = ssa.Interp.init(a, &m_orig, .{});
    var io_opt = ssa.Interp.init(a, &m_opt, .{});
    const sa0 = try io_orig.allocate(@intCast(in_a.len), 16);
    const sb0 = try io_orig.allocate(@intCast(in_b.len), 16);
    const so0 = try io_orig.allocate(@intCast(out_len), 16);
    const sa1 = try io_opt.allocate(@intCast(in_a.len), 16);
    const sb1 = try io_opt.allocate(@intCast(in_b.len), 16);
    const so1 = try io_opt.allocate(@intCast(out_len), 16);

    for (in_a, 0..) |byte, k| {
        try io_orig.store(.{ .slot = sa0 }, @intCast(k), 1, .{ .word = byte });
        try io_opt.store(.{ .slot = sa1 }, @intCast(k), 1, .{ .word = byte });
    }
    for (in_b, 0..) |byte, k| {
        try io_orig.store(.{ .slot = sb0 }, @intCast(k), 1, .{ .word = byte });
        try io_opt.store(.{ .slot = sb1 }, @intCast(k), 1, .{ .word = byte });
    }
    for (0..out_len) |k| {
        try io_orig.store(.{ .slot = so0 }, @intCast(k), 1, .{ .word = 0 });
        try io_opt.store(.{ .slot = so1 }, @intCast(k), 1, .{ .word = 0 });
    }

    _ = try io_orig.run(&m_orig.functions.items[0], &.{ .{ .slot = sa0 }, .{ .slot = sb0 }, .{ .slot = so0 } });
    _ = try io_opt.run(&m_opt.functions.items[0], &.{ .{ .slot = sa1 }, .{ .slot = sb1 }, .{ .slot = so1 } });

    for (0..out_len) |k| {
        const w0 = try (try io_orig.load(.{ .slot = so0 }, @intCast(k), 1)).bits();
        const w1 = try (try io_opt.load(.{ .slot = so1 }, @intCast(k), 1)).bits();
        try testing.expectEqual(w0, w1);
    }
}

test "slp vectorizes u8, u16, u32, u64 straight-line arithmetic with exact interpreter equivalence" {
    const a = testing.allocator;
    const widths = [_]u8{ 1, 2, 4, 8 };
    for (widths) |w| {
        const lanes: usize = 16 / w;
        var b = try ssa.SsaBuilder.init(a, "vec_int", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const c3 = try b.constU64(3);
        const mask = if (w == 8) math.maxInt(u64) else (@as(u64, 1) << @intCast(w * 8)) - 1;
        const cmask = try b.constU64(mask);
        for (0..lanes) |k| {
            const off: u32 = @intCast(k * w);
            const va = switch (w) {
                1 => try b.load8(pa, off),
                2 => try b.load16(pa, off),
                4 => try b.load32(pa, off),
                8 => try b.load64(pa, off),
                else => unreachable,
            };
            const vb = switch (w) {
                1 => try b.load8(pb, off),
                2 => try b.load16(pb, off),
                4 => try b.load32(pb, off),
                8 => try b.load64(pb, off),
                else => unreachable,
            };
            var sum = try b.add(va, vb);
            if (w < 8) sum = try b.bitAnd(sum, cmask);
            const xored = try b.bitXor(sum, try b.lsr(va, c3));
            switch (w) {
                1 => try b.store8(po, xored, off),
                2 => try b.store16(po, xored, off),
                4 => try b.store32(po, xored, off),
                8 => try b.store64(po, xored, off),
                else => unreachable,
            }
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);

        try testing.expect(try run(a, &opt, a));
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        try ssa.validateFuncWithScratch(scratch.allocator(), &opt, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, opt.insts.items(.op), .store128));
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, opt.insts.items(.op), .load128));

        var bytes_a: [16]u8 = undefined;
        var bytes_b: [16]u8 = undefined;
        for (0..16) |k| {
            bytes_a[k] = @truncate(k * 37 + 11);
            bytes_b[k] = @truncate(k * 53 + 201);
        }
        try expectInterpMatch(a, &orig, &opt, &bytes_a, &bytes_b, 16);
    }
}

test "slp vectorizes 4x f32 and 2x f64 expressions bit-exactly" {
    const a = testing.allocator;
    inline for (.{ 4, 8 }) |w| {
        const lanes: usize = 16 / w;
        const fty: IrType = if (w == 4) .f32 else .f64;
        var b = try ssa.SsaBuilder.init(a, "vec_fp", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const scale = if (w == 4)
            try b.constTyped(.f32, @as(u32, @bitCast(@as(f32, 2.5))))
        else
            try b.constTyped(.f64, @bitCast(@as(f64, 2.5)));
        for (0..lanes) |k| {
            const off: u32 = @intCast(k * w);
            const ra = if (w == 4) try b.load32(pa, off) else try b.load64(pa, off);
            const rb = if (w == 4) try b.load32(pb, off) else try b.load64(pb, off);
            const fa = try b.reinterpret(ra, fty);
            const fb = try b.reinterpret(rb, fty);
            const prod = try b.fmul(fa, scale);
            const res = try b.fsub(try b.fadd(prod, fb), try b.fneg(fa));
            const bits = try b.reinterpret(res, .u64);
            if (w == 4) try b.store32(po, bits, off) else try b.store64(po, bits, off);
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);

        try testing.expect(try run(a, &opt, a));
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        try ssa.validateFuncWithScratch(scratch.allocator(), &opt, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, opt.insts.items(.op), .store128));
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, opt.insts.items(.op), .load128));

        if (w == 4) {
            const fa = [_]f32{ -0.0, 1.5, -3.25, 1024.75 };
            const fb = [_]f32{ 0.5, -2.0, 0.125, -42.5 };
            try expectInterpMatch(a, &orig, &opt, mem.sliceAsBytes(&fa), mem.sliceAsBytes(&fb), 16);
        } else {
            const fa = [_]f64{ -0.0, -12345.625 };
            const fb = [_]f64{ 0.25, 999.125 };
            try expectInterpMatch(a, &orig, &opt, mem.sliceAsBytes(&fa), mem.sliceAsBytes(&fb), 16);
        }
    }
}

test "slp rejects aliasing interleaved stores, intervening traps, and non-contiguous offsets" {
    const a = testing.allocator;

    // 1. Potentially aliasing raw pointers with interleaved store-before-load: must NOT reorder.
    {
        var b = try ssa.SsaBuilder.init(a, "alias", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            const v = try b.load32(src, off);
            try b.store32(dst, try b.add(v, try b.constU64(1)), off);
        }
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        // No noalias bits set: `dst` may alias `src`, so store[0] before load[1] cannot be reordered.
        try testing.expect(!try run(a, &f, a));
    }

    // 2. Intervening division (possible trap) between stores: must NOT sink stores past it.
    {
        var b = try ssa.SsaBuilder.init(a, "trap_div", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const denom = try b.param(2);
        var vals: [4]Id = undefined;
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            vals[k] = try b.add(try b.load32(src, off), try b.constU64(7));
        }
        try b.store32(dst, vals[0], 0);
        try b.store32(dst, vals[1], 4);
        const q = try b.udiv(try b.constU64(100), denom);
        try b.store32(dst, vals[2], 8);
        try b.store32(dst, vals[3], 12);
        try b.ret(q);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 0b11;
        try testing.expect(!try run(a, &f, a));
    }

    // 3. Non-contiguous offsets (stride 8 for store32): must NOT vectorize.
    {
        var b = try ssa.SsaBuilder.init(a, "strided", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 8);
            const v = try b.add(try b.load32(src, off), try b.constU64(1));
            try b.store32(dst, v, off);
        }
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 0b11;
        try testing.expect(!try run(a, &f, a));
    }

    // 4. Narrow lsr on unmasked add (bit 32 carry could leak into bit 31): must NOT use vshri_32.
    {
        var b = try ssa.SsaBuilder.init(a, "unmasked_lsr", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const c1 = try b.constU64(1);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            const sum = try b.add(try b.load32(pa, off), try b.load32(pb, off));
            try b.store32(po, try b.lsr(sum, c1), off);
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);
        _ = try run(a, &opt, a);
        // Even if SLP ran or refused, semantics must remain exact when `a + b` overflows u32.
        const a_vals = [_]u32{ 0xffff_ffff, 0x8000_0000, 0xdead_beef, 1 };
        const b_vals = [_]u32{ 2, 0x8000_0000, 0x4000_0000, 3 };
        try expectInterpMatch(a, &orig, &opt, mem.sliceAsBytes(&a_vals), mem.sliceAsBytes(&b_vals), 16);
    }
    // 5. Intervening memchr or SFI load between stores: must NOT sink stores past memory readers.
    {
        var b = try ssa.SsaBuilder.init(a, "memchr_barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const needle = try b.param(2);
        var vals: [4]Id = undefined;
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            vals[k] = try b.add(try b.load32(src, off), try b.constU64(1));
        }
        try b.store32(dst, vals[0], 0);
        try b.store32(dst, vals[1], 4);
        const found = try b.memchr(dst, needle, try b.constU64(16));
        try b.store32(dst, vals[2], 8);
        try b.store32(dst, vals[3], 12);
        try b.ret(found);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 0b11;
        try testing.expect(!try run(a, &f, a));
    }
    {
        var b = try ssa.SsaBuilder.init(a, "sfi_load_barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const addr = try b.param(2);
        var vals: [4]Id = undefined;
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            vals[k] = try b.add(try b.load32(src, off), try b.constU64(1));
        }
        try b.store32(dst, vals[0], 0);
        try b.store32(dst, vals[1], 4);
        const peeked = try b.sfiLoad8(addr);
        try b.store32(dst, vals[2], 8);
        try b.store32(dst, vals[3], 12);
        try b.ret(peeked);
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 0b11;
        try testing.expect(!try run(a, &f, a));
    }
}

test "slp handles commutative operands, DAG reuse, dynamic splats, external-use cost gate, and --without slp" {
    const a = testing.allocator;
    const passes = @import("../passes.zig");

    // 1. Commutative operand swap + DAG reuse + dynamic scalar splat on 4x u32.
    {
        var b = try ssa.SsaBuilder.init(a, "comm_dag_splat", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const k_param = try b.param(3);
        for (0..4) |lane| {
            const off: u32 = @intCast(lane * 4);
            const va = try b.load32(pa, off);
            const vb = try b.load32(pb, off);
            const sq = try b.mul(va, va);
            const sum = if (lane % 2 == 0) try b.add(sq, vb) else try b.add(vb, sq);
            const scaled = try b.bitXor(sum, k_param);
            try b.store32(po, scaled, off);
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);

        try testing.expect(try run(a, &opt, a));
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        try ssa.validateFuncWithScratch(scratch.allocator(), &opt, null);
        // DAG deduplication ensures `pa` is loaded once (2 total load128s: `pa` and `pb`).
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, opt.insts.items(.op), .load128));
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, opt.insts.items(.op), .store128));

        var m_orig: ssa.Module = .{};
        defer m_orig.deinit(a);
        _ = try m_orig.addFunction(a, try orig.clone(a));
        var m_opt: ssa.Module = .{};
        defer m_opt.deinit(a);
        _ = try m_opt.addFunction(a, try opt.clone(a));
        var io0 = ssa.Interp.init(a, &m_orig, .{});
        var io1 = ssa.Interp.init(a, &m_opt, .{});
        const in_a = [_]u32{ 3, 17, 1000, 0xdead_beef };
        const in_b = [_]u32{ 9, 42, 777, 0x1234_5678 };
        const sa0 = try io0.allocate(16, 16);
        const sb0 = try io0.allocate(16, 16);
        const so0 = try io0.allocate(16, 16);
        const sa1 = try io1.allocate(16, 16);
        const sb1 = try io1.allocate(16, 16);
        const so1 = try io1.allocate(16, 16);
        for (mem.sliceAsBytes(&in_a), 0..) |byte, idx| {
            try io0.store(.{ .slot = sa0 }, @intCast(idx), 1, .{ .word = byte });
            try io1.store(.{ .slot = sa1 }, @intCast(idx), 1, .{ .word = byte });
        }
        for (mem.sliceAsBytes(&in_b), 0..) |byte, idx| {
            try io0.store(.{ .slot = sb0 }, @intCast(idx), 1, .{ .word = byte });
            try io1.store(.{ .slot = sb1 }, @intCast(idx), 1, .{ .word = byte });
        }
        _ = try io0.run(
            &m_orig.functions.items[0],
            &.{ .{ .slot = sa0 }, .{ .slot = sb0 }, .{ .slot = so0 }, .{ .word = 0x55aa_33cc } },
        );
        _ = try io1.run(
            &m_opt.functions.items[0],
            &.{ .{ .slot = sa1 }, .{ .slot = sb1 }, .{ .slot = so1 }, .{ .word = 0x55aa_33cc } },
        );
        for (0..16) |idx| {
            try testing.expectEqual(
                try (try io0.load(.{ .slot = so0 }, @intCast(idx), 1)).bits(),
                try (try io1.load(.{ .slot = so1 }, @intCast(idx), 1)).bits(),
            );
        }
    }

    // 2. External-use cost gate: storing 2 gathered u64 values that remain live outside must NOT vectorize.
    {
        var b = try ssa.SsaBuilder.init(a, "ext_use", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const out = try b.param(0);
        const p0 = try b.mul(try b.param(1), try b.param(2));
        const p1 = try b.mul(try b.param(3), try b.param(4));
        try b.store64(out, p0, 0);
        try b.store64(out, p1, 8);
        try b.ret(try b.add(p0, p1));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 3. `--without slp` parses and disables the pass cleanly.
    {
        const set = passes.parse("slp").?;
        try testing.expect(set.contains(.slp));
        const saved = passes.left_out;
        defer passes.left_out = saved;
        passes.left_out = set;
        try testing.expect(!passes.runs(.slp));
    }
}

test "slp widens 4x and 2x f32-to-f64 stores bit-exactly without over-reading 2x buffers" {
    const a = testing.allocator;
    const edge_a = [_]f32{ -0.0, @bitCast(@as(u32, 0x0000_0001)), math.inf(f32), math.nan(f32) };
    const edge_b = [_]f32{ 2.5, -42.125, -1.0, 0.5 };

    // 1. 4x f32 -> f64 multiply-store merges each pair of 8-byte widens into one shared load128 + lo/hi.
    {
        var b = try ssa.SsaBuilder.init(a, "widen4", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        for (0..4) |k| {
            const off_f: u32 = @intCast(k * 4);
            const off_d: u32 = @intCast(k * 8);
            const fa = try b.convertFloat(try b.reinterpret(try b.load32(pa, off_f), .f32), .f64, false);
            const fb = try b.convertFloat(try b.reinterpret(try b.load32(pb, off_f), .f32), .f64, false);
            try b.store64(po, try b.reinterpret(try b.fmul(fa, fb), .u64), off_d);
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);

        try testing.expect(try run(a, &opt, a));
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        try ssa.validateFuncWithScratch(scratch.allocator(), &opt, null);
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, opt.insts.items(.op), .store128));
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, opt.insts.items(.op), .load128));
        try expectInterpMatch(a, &orig, &opt, mem.sliceAsBytes(&edge_a), mem.sliceAsBytes(&edge_b), 32);
    }

    // 2. 2x f32 -> f64 on an exact 8-byte buffer must emit load64 (zero 16-byte load128 over-read).
    {
        var b = try ssa.SsaBuilder.init(a, "widen2_exact8", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        for (0..2) |k| {
            const off_f: u32 = @intCast(k * 4);
            const off_d: u32 = @intCast(k * 8);
            const fa = try b.convertFloat(try b.reinterpret(try b.load32(pa, off_f), .f32), .f64, false);
            const fb = try b.convertFloat(try b.reinterpret(try b.load32(pb, off_f), .f32), .f64, false);
            try b.store64(po, try b.reinterpret(try b.fadd(fa, fb), .u64), off_d);
        }
        try b.ret(NONE);
        var orig = try b.finish();
        defer orig.deinit(a);
        orig.param_noalias_mask = 0b111;
        var opt = try orig.clone(a);
        defer opt.deinit(a);

        try testing.expect(try run(a, &opt, a));
        var scratch = heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        try ssa.validateFuncWithScratch(scratch.allocator(), &opt, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, opt.insts.items(.op), .store128));
        try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, opt.insts.items(.op), .load128));
        try expectInterpMatch(a, &orig, &opt, mem.sliceAsBytes(edge_a[0..2]), mem.sliceAsBytes(edge_b[0..2]), 16);
    }

    // 3. Negative control: potentially aliasing store between [0..8] and [8..16] loads must not merge to load128.
    {
        var b = try ssa.SsaBuilder.init(a, "widen_alias", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const po = try b.param(1);
        const f0 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 0), .f32), .f64, false);
        const f1 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 4), .f32), .f64, false);
        try b.store64(po, try b.reinterpret(f0, .u64), 0);
        try b.store64(po, try b.reinterpret(f1, .u64), 8);
        const f2 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 8), .f32), .f64, false);
        const f3 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 12), .f32), .f64, false);
        try b.store64(po, try b.reinterpret(f2, .u64), 16);
        try b.store64(po, try b.reinterpret(f3, .u64), 24);
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        // No noalias mask: po may alias pa, so [0..8] and [8..16] cannot merge across the intervening store to po.
        _ = try run(a, &f, a);
        try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .load128));
    }
}

test "slp vectorizes loop-carried f32-to-f64 accumulator phis bit-exactly across exit shapes" {
    const a = testing.allocator;
    const pipeline = @import("pipeline.zig");

    inline for (.{ 4, 8 }) |chunk| {
        for ([_]bool{ true, false }) |rotated| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "dot_widen", &.{ .ptr, .ptr, .u64 }, .f64);
            defer b.deinit();
            for (0..chunk + 1) |slot| try b.declareVar(@intCast(slot), if (slot == 0) .u64 else .f64);
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = if (!rotated) try b.createBlock() else head;
            const exit = try b.createBlock();

            b.switchToBlock(entry);
            const pa = try b.param(0);
            const pb = try b.param(1);
            const n = try b.param(2);
            const zero_u = try b.constU64(0);
            const zero_f = try b.constTyped(.f64, 0);
            try b.writeVar(0, entry, zero_u);
            for (0..chunk) |k| try b.writeVar(@intCast(1 + k), entry, zero_f);
            if (rotated) {
                try b.branch(try b.cmp(.cmp_ult, zero_u, n), head, exit);
            } else {
                try b.jump(head);
            }

            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            if (!rotated) {
                try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
                b.switchToBlock(body);
                try b.sealBlock(body);
            }
            const ca = try b.gep(pa, i, chunk * 4);
            const cb = try b.gep(pb, i, chunk * 4);
            for (0..chunk) |k| {
                const off: u32 = @intCast(k * 4);
                const xa = try b.convertFloat(try b.reinterpret(try b.load32(ca, off), .f32), .f64, false);
                const xb = try b.convertFloat(try b.reinterpret(try b.load32(cb, off), .f32), .f64, false);
                const cur = try b.readVar(@intCast(1 + k), body);
                try b.writeVar(@intCast(1 + k), body, try b.fadd(cur, try b.fmul(xa, xb)));
            }
            const next_i = try b.add(i, try b.constU64(1));
            try b.writeVar(0, body, next_i);
            if (rotated) {
                try b.branch(try b.cmp(.cmp_ult, next_i, n), head, exit);
            } else {
                try b.jump(head);
            }
            try b.sealBlock(head);

            b.switchToBlock(exit);
            try b.sealBlock(exit);
            var sum = try b.fadd(try b.readVar(1, exit), try b.readVar(2, exit));
            var lane: usize = 2;
            while (lane < chunk) : (lane += 2) {
                const v0 = try b.readVar(@intCast(1 + lane), exit);
                const v1 = try b.readVar(@intCast(2 + lane), exit);
                sum = try b.fadd(sum, try b.fadd(v0, v1));
            }
            try b.ret(sum);

            const before = try m.addFunction(a, try b.finish());
            var opt_f = try m.functions.items[before].clone(a);
            _ = try pipeline.optimizeFunc(a, &opt_f);
            try ssa.validateFunc(a, &opt_f, null);

            // Must emit shared 16-byte f32 loads and packed f64x2 loop PHIs with zero scalar float_resize in loop.
            const ops = opt_f.insts.items(.op);
            try testing.expect(mem.countScalar(Op, ops, .load128) >= (chunk / 4) * 2);
            var vec_phis: usize = 0;
            for (ops, opt_f.insts.items(.ty)) |op, ty| {
                if (op == .phi and ty == .f64x2) vec_phis += 1;
            }
            try testing.expect(vec_phis >= chunk / 2);

            const after = try m.addFunction(a, opt_f);
            var interp: ssa.Interp = .init(a, &m, .{});
            const sa = try interp.allocate(3 * chunk * 4, 16);
            const sb = try interp.allocate(3 * chunk * 4, 16);
            const specials = [_]f32{
                -0.0,
                @bitCast(@as(u32, 0x0000_0001)),
                1.5,
                -3.25,
                0.125,
                -0.0,
                1024.75,
                @bitCast(@as(u32, 0x007f_ffff)),
            };
            for (0..3 * chunk) |idx| {
                const va: u32 = @bitCast(specials[idx % specials.len] * @as(f32, @floatFromInt(1 + (idx % 5))));
                const vb: u32 = @bitCast(specials[(idx + 3) % specials.len] + 0.25);
                try interp.store(.{ .slot = sa }, @intCast(idx * 4), 4, .{ .word = va });
                try interp.store(.{ .slot = sb }, @intCast(idx * 4), 4, .{ .word = vb });
            }
            for ([_]u64{ 0, 1, 3 }) |chunks| {
                const args = [_]ssa.Interp.Value{ .{ .slot = sa }, .{ .slot = sb }, .{ .word = chunks } };
                interp.fuel = 200_000;
                const want = (try interp.call(before, &args)).word;
                interp.fuel = 200_000;
                try testing.expectEqual(want, (try interp.call(after, &args)).word);
            }
            // Also verify +Inf, -Inf, and qNaN lanes stay bit-exact under packed f64x2 widening.
            const nonfinite = [_]u32{
                0x7f80_0000, // +Inf
                0xff80_0000, // -Inf
                0x7fc0_0001, // qNaN with payload
                0x8000_0000, // -0.0
            };
            for (0..chunk) |idx| {
                try interp.store(.{ .slot = sa }, @intCast(idx * 4), 4, .{ .word = nonfinite[idx % nonfinite.len] });
                try interp.store(.{ .slot = sb }, @intCast(idx * 4), 4, .{ .word = @as(u32, @bitCast(@as(f32, 1.0))) });
            }
            const nf_args = [_]ssa.Interp.Value{ .{ .slot = sa }, .{ .slot = sb }, .{ .word = 1 } };
            interp.fuel = 200_000;
            const nf_want = (try interp.call(before, &nf_args)).word;
            interp.fuel = 200_000;
            try testing.expectEqual(nf_want, (try interp.call(after, &nf_args)).word);
        }
    }
}

test "slp rejects loop-carried accumulator phis with an extra in-loop scalar use" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "dot_with_side_store", &.{ .ptr, .ptr, .ptr, .u64 }, .f64);
    defer b.deinit();
    for (0..5) |slot| try b.declareVar(@intCast(slot), if (slot == 0) .u64 else .f64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const out = try b.param(2);
    const n = try b.param(3);
    const zero_u = try b.constU64(0);
    const zero_f = try b.constTyped(.f64, 0);
    try b.writeVar(0, entry, zero_u);
    for (0..4) |k| try b.writeVar(@intCast(1 + k), entry, zero_f);
    try b.branch(try b.cmp(.cmp_ult, zero_u, n), head, exit);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const ca = try b.gep(pa, i, 16);
    const cb = try b.gep(pb, i, 16);
    for (0..4) |k| {
        const off: u32 = @intCast(k * 4);
        const xa = try b.convertFloat(try b.reinterpret(try b.load32(ca, off), .f32), .f64, false);
        const xb = try b.convertFloat(try b.reinterpret(try b.load32(cb, off), .f32), .f64, false);
        const cur = try b.readVar(@intCast(1 + k), head);
        if (k == 0) try b.store64(out, try b.reinterpret(cur, .u64), 0);
        try b.writeVar(@intCast(1 + k), head, try b.fadd(cur, try b.fmul(xa, xb)));
    }
    const next_i = try b.add(i, try b.constU64(1));
    try b.writeVar(0, head, next_i);
    try b.branch(try b.cmp(.cmp_ult, next_i, n), head, exit);
    try b.sealBlock(head);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const s0 = try b.fadd(try b.readVar(1, exit), try b.readVar(2, exit));
    const s1 = try b.fadd(try b.readVar(3, exit), try b.readVar(4, exit));
    try b.ret(try b.fadd(s0, s1));

    var f = try b.finish();
    defer f.deinit(a);
    _ = try run(a, &f, a);
    try ssa.validateFunc(a, &f, null);
    // Pair (acc0, acc1) has an external in-loop use on acc0 and must stay scalar; (acc2, acc3) may still vectorize
    // (1 loop PHI in `head` + 1 exit PHI in `exit`).
    var head_vec_phis: usize = 0;
    var total_vec_phis: usize = 0;
    const head_blk = f.blocks.items[head];
    for (f.insts.items(.op), f.insts.items(.ty), 0..) |op, ty, inst_i| {
        if (op == .phi and ty == .f64x2) {
            total_vec_phis += 1;
            if (inst_i >= head_blk.inst_start and inst_i < head_blk.inst_end) head_vec_phis += 1;
        }
    }
    try testing.expectEqual(@as(usize, 1), head_vec_phis);
    try testing.expectEqual(@as(usize, 2), total_vec_phis);
}

test "slp preserves FP NaN operand order, division trap order, and rejects multi-exit phi loops" {
    const a = testing.allocator;

    // 1. Distinct qNaN payloads + sNaN: FP `fmul` with reversed operand order across lanes must NOT swap operands.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "fp_nan_order", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const a0 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 0), .f32), .f64, false);
        const b0 = try b.convertFloat(try b.reinterpret(try b.load32(pb, 0), .f32), .f64, false);
        const a1 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 4), .f32), .f64, false);
        const b1 = try b.convertFloat(try b.reinterpret(try b.load32(pb, 4), .f32), .f64, false);
        // Lane 0 is a0 * b0, lane 1 is b1 * a1 (reversed!).
        try b.store64(po, try b.reinterpret(try b.fmul(a0, b0), .u64), 0);
        try b.store64(po, try b.reinterpret(try b.fmul(b1, a1), .u64), 8);
        try b.ret(NONE);

        const before = try m.addFunction(a, try b.finish());
        var opt_f = try m.functions.items[before].clone(a);
        _ = try run(a, &opt_f, a);
        try ssa.validateFunc(a, &opt_f, null);
        const after = try m.addFunction(a, opt_f);

        var interp: ssa.Interp = .init(a, &m, .{});
        const sa = try interp.allocate(16, 16);
        const sb = try interp.allocate(16, 16);
        const so_before = try interp.allocate(16, 16);
        const so_after = try interp.allocate(16, 16);
        // Distinct qNaN payloads and signaling NaN across lanes.
        try interp.store(.{ .slot = sa }, 0, 4, .{ .word = 0x7fc0_0011 });
        try interp.store(.{ .slot = sb }, 0, 4, .{ .word = 0x7fc0_0022 });
        try interp.store(.{ .slot = sa }, 4, 4, .{ .word = 0x7f80_0001 }); // sNaN
        try interp.store(.{ .slot = sb }, 4, 4, .{ .word = 0x7fc0_0033 }); // qNaN
        _ = try interp.call(before, &.{ .{ .slot = sa }, .{ .slot = sb }, .{ .slot = so_before } });
        _ = try interp.call(after, &.{ .{ .slot = sa }, .{ .slot = sb }, .{ .slot = so_after } });
        for (0..2) |k| {
            const want = (try interp.load(.{ .slot = so_before }, @intCast(k * 8), 8)).word;
            const got = (try interp.load(.{ .slot = so_after }, @intCast(k * 8), 8)).word;
            try testing.expectEqual(want, got);
        }
    }

    // 2. Intervening `udiv` between two `load32`s must block widening load merge so trap order is preserved.
    {
        var b = try ssa.SsaBuilder.init(a, "trap_order_udiv", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const po = try b.param(1);
        const d = try b.param(2);
        const a0 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 0), .f32), .f64, false);
        const q = try b.udiv(try b.constU64(1), d);
        const a1 = try b.convertFloat(try b.reinterpret(try b.load32(pa, 4), .f32), .f64, false);
        try b.store64(po, try b.reinterpret(try b.fadd(a0, a0), .u64), 0);
        try b.store64(po, try b.reinterpret(try b.fadd(a1, a1), .u64), 8);
        try b.ret(q);

        var f = try b.finish();
        defer f.deinit(a);
        _ = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        // Must not widen-merge the two `load32`s across `udiv` (both loads stay on opposite sides of `udiv`).
        const ops = f.insts.items(.op);
        try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, ops, .load64));
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, ops, .load32));
        for (ops, f.insts.items(.aux)) |op, aux| {
            if (op == .v128) {
                const vop = V.decode(aux);
                try testing.expect(vop != .vf32_to_f64_lo and vop != .vf32_to_f64_hi);
            }
        }
    }

    // 3. Multi-exit loop: two distinct exit blocks reading loop-carried accumulators must not vectorize PHIs.
    {
        var b = try ssa.SsaBuilder.init(a, "multi_exit_phi", &.{ .ptr, .ptr, .u64 }, .f64);
        defer b.deinit();
        for (0..5) |slot| try b.declareVar(@intCast(slot), if (slot == 0) .u64 else .f64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const mid = try b.createBlock();
        const exit_a = try b.createBlock();
        const exit_b = try b.createBlock();

        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const zero_u = try b.constU64(0);
        const zero_f = try b.constTyped(.f64, 0);
        try b.writeVar(0, entry, zero_u);
        for (0..4) |k| try b.writeVar(@intCast(1 + k), entry, zero_f);
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), mid, exit_a);

        b.switchToBlock(mid);
        try b.sealBlock(mid);
        const ca = try b.gep(pa, i, 16);
        const cb = try b.gep(pb, i, 16);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 4);
            const xa = try b.convertFloat(try b.reinterpret(try b.load32(ca, off), .f32), .f64, false);
            const xb = try b.convertFloat(try b.reinterpret(try b.load32(cb, off), .f32), .f64, false);
            const cur = try b.readVar(@intCast(1 + k), mid);
            try b.writeVar(@intCast(1 + k), mid, try b.fadd(cur, try b.fmul(xa, xb)));
        }
        const next_i = try b.add(i, try b.constU64(1));
        try b.writeVar(0, mid, next_i);
        try b.branch(try b.cmp(.cmp_ult, next_i, try b.constU64(4)), head, exit_b);
        try b.sealBlock(head);

        b.switchToBlock(exit_a);
        try b.sealBlock(exit_a);
        try b.ret(try b.fadd(try b.readVar(1, exit_a), try b.readVar(2, exit_a)));

        b.switchToBlock(exit_b);
        try b.sealBlock(exit_b);
        const eb0 = try b.fadd(try b.readVar(1, exit_b), try b.readVar(2, exit_b));
        const eb1 = try b.fadd(try b.readVar(3, exit_b), try b.readVar(4, exit_b));
        try b.ret(try b.fadd(eb0, eb1));

        var f = try b.finish();
        defer f.deinit(a);
        _ = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        // Pair (acc1, acc2) escapes via both `exit_a` and `exit_b` and must stay scalar;
        // (acc3, acc4) escapes only via single-pred `exit_b` and may vectorize to 1 loop PHI.
        var vec_phis: usize = 0;
        for (f.insts.items(.op), f.insts.items(.ty)) |op, ty| {
            if (op == .phi and ty == .f64x2) vec_phis += 1;
        }
        try testing.expectEqual(@as(usize, 1), vec_phis);
    }
}
