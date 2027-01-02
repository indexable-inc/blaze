//! Lowers NEON-shaped byte-mask extractions (`shrn(mask, 4)` and 64-byte `vpairs_u8x16` reductions)
//! into native x86-64 `vmask_u8x16` (`pmovmskb` / `vpmovmskb`) before vector home lowering.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const bit_count = opt.BitCount;
const Plan = opt.Rewrite;
const Bits = @import("../../fast/bitset.zig").Bitset;
const Function = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const regalloc_decode = @import("regalloc_decode.zig");

const mask64_weights: u64 = 0x80402010_08040201;

/// Rewrites byte-mask `shrn(_, 4)` groups and 64-byte `vpairs_u8x16` bitmask trees to `vmask_u8x16`,
/// and folds bytewise sign-bit-preserving wrappers feeding `vmask_u8x16` directly to their underlying vector.
/// Returns `null` when nothing matches.
pub fn lower(a: Allocator, source: *const Function) !?Function {
    const ops = source.insts.items(.op);
    const auxs = source.insts.items(.aux);
    const shrn_enc = ssa.VectorOp.shrn.encode();
    const word0_enc = ssa.VectorOp.vword0.encode();
    const mask_enc = ssa.VectorOp.vmask_u8x16.encode();
    const max_enc = ssa.VectorOp.max.encode();
    var has_shrn = false;
    var has_word0 = false;
    var has_mask = false;
    var has_max = false;
    for (ops, auxs) |op, aux| {
        if (op != .v128) continue;
        if (aux == shrn_enc) has_shrn = true;
        if (aux == word0_enc) has_word0 = true;
        if (aux == mask_enc) has_mask = true;
        if (aux == max_enc) has_max = true;
    }
    if (!has_shrn and !has_word0 and !has_mask and !has_max) return null;

    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const s = arena.allocator();

    const n = ops.len;
    var constants = try Bits.init(s, n);
    const values = try s.alloc(u64, n);
    for (ops, values, 0..) |op, *v, i| {
        if (op == .const_u64) {
            constants.set(i);
            v.* = source.constValueAt(i);
        }
    }
    const known: opt.Facts = .{
        .ops = ops,
        .tys = source.insts.items(.ty),
        .lhs = source.insts.items(.lhs),
        .rhs = source.insts.items(.rhs),
        .aux = auxs,
        .is_const = constants,
        .is_bool = .{ .words = &.{}, .bit_len = 0 },
        .values = values,
    };

    var plan: Plan = .{ .a = s, .base = n };
    defer plan.deinit();

    // 1. Rewrite 64-byte `vpairs_u8x16` bitmask trees (`mask64`) to 4x `vmask_u8x16` + shifts/ORs.
    var mask64_hits: usize = 0;
    if (has_word0) {
        for (0..n) |i| {
            const id: Id = @intCast(i);
            if (ops[i] != .v128 or auxs[i] != word0_enc) continue;
            const parts = matchMask64(source, id) orelse continue;
            const p0 = opt.vector_rules.signBitSource(&known, parts[0]);
            const p1 = opt.vector_rules.signBitSource(&known, parts[1]);
            const p2 = opt.vector_rules.signBitSource(&known, parts[2]);
            const p3 = opt.vector_rules.signBitSource(&known, parts[3]);
            const m0 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = p0, .rhs = p0, .aux = mask_enc });
            const m1 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = p1, .rhs = p1, .aux = mask_enc });
            const m2 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = p2, .rhs = p2, .aux = mask_enc });
            const m3 = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = p3, .rhs = p3, .aux = mask_enc });
            const c16 = try plan.emit(ssa.Inst.makeConst(.u64, 16));
            const c32 = try plan.emit(ssa.Inst.makeConst(.u64, 32));
            const lo = try plan.binary(.bit_or, m0, try plan.binary(.shl, m1, c16));
            const hi = try plan.binary(.bit_or, m2, try plan.binary(.shl, m3, c16));
            _ = try plan.binary(.bit_or, lo, try plan.binary(.shl, hi, c32));
            try plan.stage(id, .replace);
            mask64_hits += 1;
        }
    }

    // Build CSR user lists when needed for `shrn` group closure or zero-tested `max` lowering.
    var uses: UserGraph = .{ .off = &.{}, .users = &.{}, .counts = &.{} };
    if (has_shrn or has_max) {
        const use_counts = try s.alloc(u32, n);
        @memset(use_counts, 0);
        for (0..n) |u| {
            var it = source.operands(u);
            while (it.next()) |in| {
                if (in.value < n) use_counts[in.value] += 1;
            }
        }
        const use_off = try s.alloc(u32, n + 1);
        var total_uses: u32 = 0;
        for (0..n) |i| {
            use_off[i] = total_uses;
            total_uses += use_counts[i];
        }
        use_off[n] = total_uses;
        const users = try s.alloc(Id, total_uses);
        const cursor = try s.dupe(u32, use_off[0..n]);
        for (0..n) |u| {
            var it = source.operands(u);
            while (it.next()) |in| {
                if (in.value < n) {
                    users[cursor[in.value]] = @intCast(u);
                    cursor[in.value] += 1;
                }
            }
        }
        uses = .{ .off = use_off, .users = users, .counts = use_counts };
    }

    // 2. Rewrite closed `shrn(byte_mask, 4)` groups to `vmask_u8x16` (1-insn `pmovmskb`/`vpmovmskb`).
    var shrn_hits: usize = 0;
    if (has_shrn) {
        const block_of = try s.alloc(Block, n);
        for (source.blocks.items, 0..) |blk, bi| {
            @memset(block_of[blk.inst_start..blk.inst_end], @intCast(bi));
        }

        const lane_counts = try findLaneCounts(s, source, uses);

        var visited = try Bits.init(s, n);
        for (0..n) |i| {
            const seed: Id = @intCast(i);
            if (visited.get(seed)) continue;
            if (!isByteMaskShrn4(source, seed)) continue;
            if (try rewriteShrnGroup(s, source, &known, block_of, uses, lane_counts, &visited, &plan, seed)) {
                shrn_hits += 1;
            }
        }
    }

    // 3. Fold sign-bit-preserving wrappers feeding existing `vmask_u8x16` ops.
    var sign_hits: usize = 0;
    if (has_mask) {
        for (0..n) |i| {
            if (ops[i] != .v128 or auxs[i] != mask_enc) continue;
            const in_vec = source.insts.items(.lhs)[i];
            const src = opt.vector_rules.signBitSource(&known, in_vec);
            if (src == in_vec) continue;
            _ = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = src, .rhs = src, .aux = mask_enc });
            try plan.stage(@intCast(i), .replace);
            sign_hits += 1;
        }
    }

    // 4. Rewrite zero-tested `max(v)` (e.g. `loop_search.prefix` any-nonzero checks) to `vmask_u8x16`.
    var max_hits: usize = 0;
    if (has_max) {
        const eq_enc = ssa.VectorOp.veq_u8x16.encode();
        const splat64_enc = ssa.VectorOp.vsplat64.encode();
        outer: for (0..n) |i| {
            if (ops[i] != .v128 or auxs[i] != max_enc) continue;
            const id: Id = @intCast(i);
            const ulist = uses.of(id);
            if (ulist.len == 0) continue;
            for (ulist) |u| {
                const ux = source.insts.get(u);
                if (!((ux.op == .branch and ux.lhs == id) or isZeroCompare(source, u, id) != null)) {
                    continue :outer;
                }
            }
            const in_vec = source.insts.items(.lhs)[i];
            if (onlySignBitSource(source, &known, in_vec)) |src| {
                _ = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = src, .rhs = src, .aux = mask_enc });
            } else {
                const zero_w = try plan.emit(ssa.Inst.makeConst(.u64, 0));
                const zero_v = try plan.emit(.{
                    .op = .v128,
                    .ty = .u8x16,
                    .lhs = zero_w,
                    .rhs = zero_w,
                    .aux = splat64_enc,
                });
                const eq_zero = try plan.emit(.{
                    .op = .v128,
                    .ty = .u8x16,
                    .lhs = in_vec,
                    .rhs = zero_v,
                    .aux = eq_enc,
                });
                const zero_mask = try plan.emit(.{
                    .op = .v128,
                    .ty = .u64,
                    .lhs = eq_zero,
                    .rhs = eq_zero,
                    .aux = mask_enc,
                });
                _ = try plan.immediate(.bit_xor, zero_mask, 0xffff);
            }
            try plan.stage(id, .replace);
            max_hits += 1;
        }
    }

    if (mask64_hits == 0 and shrn_hits == 0 and sign_hits == 0 and max_hits == 0) return null;
    assert(plan.edits.items.len != 0);

    var out = try source.clone(a);
    errdefer out.deinit(a);
    _ = try plan.commit(a, &out);
    try deadCodeSweep(s, &out);
    return out;
}

const UserGraph = struct {
    off: []const u32,
    users: []const Id,
    counts: []const u32,

    fn of(g: UserGraph, v: Id) []const Id {
        return g.users[g.off[v]..g.off[v + 1]];
    }
};

fn vectorOp(f: *const Function, id: Id) ?ssa.VectorOp {
    if (id >= f.insts.len or f.insts.items(.op)[id] != .v128) return null;
    return ssa.VectorOp.decode(f.insts.items(.aux)[id]);
}

/// Whether every byte of 128-bit vector `id` is provably either `0x00` or `0xff`.
fn isByteMask(f: *const Function, id: Id, depth: u8) bool {
    if (depth == 0 or id >= f.insts.len) return false;
    const x = f.insts.get(id);
    if (x.op == .copy) return isByteMask(f, x.lhs, depth - 1);
    if (x.op != .v128) return false;
    const vop = ssa.VectorOp.decode(x.aux) orelse return false;
    return switch (vop) {
        .veq_u8x16, .vgt_i8x16 => true,
        .vor128, .vand128, .vxor128 => isByteMask(f, x.lhs, depth - 1) and isByteMask(f, x.rhs, depth - 1),
        .vsplat64 => blk: {
            if (x.lhs >= f.insts.len or f.insts.items(.op)[x.lhs] != .const_u64) break :blk false;
            const c = f.constValueAt(x.lhs);
            break :blk c == 0 or c == std.math.maxInt(u64);
        },
        .splat => blk: {
            if (x.lhs >= f.insts.len or f.insts.items(.op)[x.lhs] != .const_u64) break :blk false;
            const c = f.constValueAt(x.lhs) & 0xff;
            break :blk c == 0 or c == 0xff;
        },
        else => false,
    };
}

fn isSignBitMask(f: *const Function, id: Id, depth: u8) bool {
    if (depth == 0 or id >= f.insts.len) return false;
    const x = f.insts.get(id);
    if (x.op == .copy) return isSignBitMask(f, x.lhs, depth - 1);
    const vop = vectorOp(f, id) orelse return false;
    const sign_bytes: u64 = 0x8080_8080_8080_8080;
    return switch (vop) {
        .vsplat64 => x.lhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            f.constValueAt(x.lhs) == sign_bytes,
        .vsplat32 => x.lhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            (f.constValueAt(x.lhs) & 0xffff_ffff) == 0x8080_8080,
        .splat => x.lhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            (f.constValueAt(x.lhs) & 0xff) == 0x80,
        .vwords => x.lhs < f.insts.len and x.rhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            f.insts.items(.op)[x.rhs] == .const_u64 and
            f.constValueAt(x.lhs) == sign_bytes and
            f.constValueAt(x.rhs) == sign_bytes,
        else => false,
    };
}

/// When every byte of `raw` is either `0x00` or has bit 7 set (`0x80`/`0xff`), returns the vector whose byte
/// sign bits determine whether any byte of `raw` is non-zero.
fn onlySignBitSource(f: *const Function, known: *const opt.Facts, raw: Id) ?Id {
    var cur = raw;
    for (0..8) |_| {
        if (cur >= f.insts.len) return null;
        if (f.insts.items(.op)[cur] == .copy) {
            cur = f.insts.items(.lhs)[cur];
            continue;
        }
        break;
    }
    if (isByteMask(f, cur, 16)) return opt.vector_rules.signBitSource(known, cur);
    if (vectorOp(f, cur) == .vand128) {
        const x = f.insts.get(cur);
        if (isSignBitMask(f, x.rhs, 4)) return opt.vector_rules.signBitSource(known, x.lhs);
        if (isSignBitMask(f, x.lhs, 4)) return opt.vector_rules.signBitSource(known, x.rhs);
    }
    return null;
}

fn isByteMaskShrn4(f: *const Function, id: Id) bool {
    if (vectorOp(f, id) != .shrn) return false;
    const x = f.insts.get(id);
    if (x.rhs >= f.insts.len or f.insts.items(.op)[x.rhs] != .const_u64) return false;
    if (f.constValueAt(x.rhs) != 4) return false;
    return isByteMask(f, x.lhs, 16);
}

fn isWeights(f: *const Function, id: Id) bool {
    if (id >= f.insts.len) return false;
    const x = f.insts.get(id);
    if (x.op == .copy) return isWeights(f, x.lhs);
    const vop = vectorOp(f, id) orelse return false;
    return switch (vop) {
        .vsplat64 => x.lhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            f.constValueAt(x.lhs) == mask64_weights,
        .vwords => x.lhs < f.insts.len and x.rhs < f.insts.len and
            f.insts.items(.op)[x.lhs] == .const_u64 and
            f.insts.items(.op)[x.rhs] == .const_u64 and
            f.constValueAt(x.lhs) == mask64_weights and
            f.constValueAt(x.rhs) == mask64_weights,
        else => false,
    };
}

fn unmaskWeight(f: *const Function, id: Id) ?Id {
    if (vectorOp(f, id) != .vand128) return null;
    const x = f.insts.get(id);
    if (isWeights(f, x.rhs) and isByteMask(f, x.lhs, 16)) return x.lhs;
    if (isWeights(f, x.lhs) and isByteMask(f, x.rhs, 16)) return x.rhs;
    return null;
}

/// Matches the 4-chunk `vpairs_u8x16` 64-byte bitmask reduction emitted by `loop_search.mask64`.
fn matchMask64(f: *const Function, id: Id) ?[4]Id {
    assert(vectorOp(f, id) == .vword0);
    const words = f.insts.items(.lhs)[id];
    if (vectorOp(f, words) != .vpairs_u8x16) return null;
    const all = f.insts.items(.lhs)[words];
    if (vectorOp(f, all) != .vpairs_u8x16) return null;
    const low = f.insts.items(.lhs)[all];
    const high = f.insts.items(.rhs)[all];
    if (vectorOp(f, low) != .vpairs_u8x16 or vectorOp(f, high) != .vpairs_u8x16) return null;
    const p0 = unmaskWeight(f, f.insts.items(.lhs)[low]) orelse return null;
    const p1 = unmaskWeight(f, f.insts.items(.rhs)[low]) orelse return null;
    const p2 = unmaskWeight(f, f.insts.items(.lhs)[high]) orelse return null;
    const p3 = unmaskWeight(f, f.insts.items(.rhs)[high]) orelse return null;
    return .{ p0, p1, p2, p3 };
}

const LaneCount = struct {
    /// Final `lsr(ctz/clz, 2)` instruction (or folded `lsr(..., 58)`).
    root: Id,
    /// Input nibble mask word fed into `trailing`/`highest`.
    src: Id,
    /// True for `highest` (`clz`), false for `trailing` (`ctz`).
    high: bool,
    /// Direct users of `src` inside the SWAR tree (2 for `trailing`/`highest`).
    direct: [2]Id,
};

const LaneCounts = struct {
    items: []const LaneCount,
    /// Maps any direct-user instruction ID of `src` -> index in `items`, or `NONE`.
    by_direct: []const u32,
};

fn isConst(f: *const Function, id: Id, val: u64) bool {
    return id < f.insts.len and f.insts.items(.op)[id] == .const_u64 and f.constValueAt(id) == val;
}

/// Finds every `ctz(v) >> 2` and `clz(v) >> 2` (unfolded or folded to `>> 58`) whose intermediate SWAR nodes do not
/// escape.
fn findLaneCounts(s: Allocator, f: *const Function, uses: UserGraph) !LaneCounts {
    const ops = f.insts.items(.op);
    const n = ops.len;
    const by_direct = try s.alloc(u32, n);
    @memset(by_direct, NONE);
    var list: ArrayList(LaneCount) = .empty;
    const p = bit_count.init(f);
    var seen = try Bits.init(s, n);
    var queue: ArrayList(Id) = .empty;

    for (ops, 0..) |op, idx| {
        if (op != .lsr) continue;
        const root: Id = @intCast(idx);
        const l = f.insts.items(.lhs)[idx];
        const r = f.insts.items(.rhs)[idx];
        var cnt: bit_count.Count = undefined;
        var swar_top: Id = NONE;
        if (isConst(f, r, 2) and ops[l] == .lsr) {
            if (p.count(l)) |c| {
                if (c.wide and (c.kind == .trailing or c.kind == .leading) and uses.counts[l] == 1) {
                    cnt = c;
                    swar_top = l;
                }
            }
        }
        if (swar_top == NONE) {
            if (p.countShifted(root, 2)) |c| {
                if (c.wide and (c.kind == .trailing or c.kind == .leading)) {
                    cnt = c;
                    swar_top = root;
                }
            }
        }
        if (swar_top == NONE) continue;

        // Walk the SWAR tree backwards from `swar_top` to `cnt.src`, confirming no intermediate leaks out.
        seen.clearAll();
        queue.clearRetainingCapacity();
        try queue.append(s, swar_top);
        seen.set(swar_top);
        var direct: [2]Id = .{ NONE, NONE };
        var direct_n: usize = 0;
        var ok = true;
        var q: usize = 0;
        while (q < queue.items.len and ok) : (q += 1) {
            const cur = queue.items[q];
            const x = f.insts.get(cur);
            for ([_]Id{ x.lhs, x.rhs }) |in_id| {
                if (in_id >= n or ops[in_id] == .const_u64) continue;
                if (in_id == cnt.src) {
                    if (direct_n < 2) {
                        if (direct_n == 0 or direct[0] != cur) {
                            direct[direct_n] = cur;
                            direct_n += 1;
                        }
                    } else ok = false;
                    continue;
                }
                if (!seen.get(in_id)) {
                    if (queue.items.len >= 64) {
                        ok = false;
                        break;
                    }
                    seen.set(in_id);
                    try queue.append(s, in_id);
                }
            }
        }
        if (!ok or direct_n == 0) continue;
        // Every interior node (besides `swar_top`) must be used ONLY inside `seen`.
        for (queue.items) |node| {
            if (node == swar_top) continue;
            for (uses.of(node)) |u| {
                if (!seen.get(u)) {
                    ok = false;
                    break;
                }
            }
            if (!ok) break;
        }
        if (!ok) continue;
        // Also ensure no direct user is already claimed by another LaneCount.
        for (direct[0..direct_n]) |d| {
            if (by_direct[d] != NONE) {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        const lc_idx: u32 = @intCast(list.items.len);
        try list.append(s, .{
            .root = root,
            .src = cnt.src,
            .high = cnt.kind == .leading,
            .direct = direct,
        });
        for (direct[0..direct_n]) |d| by_direct[d] = lc_idx;
    }
    return .{ .items = list.items, .by_direct = by_direct };
}

/// Whether `v` is provably in `0..15` (low 4 bits), so shifting a 16-bit mask by `v` matches `shrn` shifted by `4*v`.
fn isLow4(f: *const Function, id: Id, depth: u8) bool {
    if (depth == 0 or id >= f.insts.len) return false;
    const x = f.insts.get(id);
    return switch (x.op) {
        .const_u64 => x.constVal() <= 15,
        .copy => isLow4(f, x.lhs, depth - 1),
        .bit_and => blk: {
            if (x.rhs < f.insts.len and f.insts.items(.op)[x.rhs] == .const_u64 and f.constValueAt(x.rhs) <= 15) {
                break :blk true;
            }
            if (x.lhs < f.insts.len and f.insts.items(.op)[x.lhs] == .const_u64 and f.constValueAt(x.lhs) <= 15) {
                break :blk true;
            }
            break :blk false;
        },
        .sub => isConst(f, x.lhs, 15) and isLow4(f, x.rhs, depth - 1),
        else => false,
    };
}

/// Matches `shl(amt, 2)` where `amt <= 15`, returning `amt`.
fn matchShiftBy4(f: *const Function, id: Id) ?Id {
    if (id >= f.insts.len) return null;
    const x = f.insts.get(id);
    if (x.op == .shl and isConst(f, x.rhs, 2) and isLow4(f, x.lhs, 4)) return x.lhs;
    return null;
}

fn isZeroCompare(f: *const Function, cond: Id, v: Id) ?bool {
    if (cond >= f.insts.len) return null;
    const x = f.insts.get(cond);
    if (x.op != .cmp_eq and x.op != .cmp_ne) return null;
    const matches = (x.lhs == v and isConst(f, x.rhs, 0)) or (x.rhs == v and isConst(f, x.lhs, 0));
    if (!matches) return null;
    return x.op == .cmp_ne; // true => nonzero when cond is true
}

fn edgeProvesNonZero(f: *const Function, pred: Block, target: Block, v: Id) bool {
    const term = f.terminator(pred);
    if (term.op != .branch or term.rhs == term.aux) return false;
    const taken = term.rhs == target;
    if (!taken and term.aux != target) return false;
    if (term.lhs == v) return taken;
    if (isZeroCompare(f, term.lhs, v)) |ne| return ne == taken;
    return false;
}

/// Whether `v` is provably non-zero at `use_blk` (all incoming edges branch on `v != 0`).
fn provenNonZeroAt(f: *const Function, block_of: []const Block, v: Id, use_blk: Block) bool {
    const x = f.insts.get(v);
    if (x.op == .phi and block_of[v] == use_blk) {
        const args = f.phiArgsOf(v);
        if (args.len == 0) return false;
        for (args) |inc| {
            if (!edgeProvesNonZero(f, inc.block, use_blk, inc.value)) return false;
        }
        return true;
    }
    const preds = f.predsOf(use_blk);
    if (preds.len == 1 and edgeProvesNonZero(f, preds[0], use_blk, v)) return true;
    return false;
}

const ShiftEdit = struct { inst: Id, amt: Id, high: bool };

/// Explores the closed component of `shrn(mask, 4)` values reachable from `seed` and rewrites it to `vmask_u8x16`
/// if every transitive consumer is a zero-test or `ctz/clz >> 2`.
fn rewriteShrnGroup(
    s: Allocator,
    f: *const Function,
    known: *const opt.Facts,
    block_of: []const Block,
    uses: UserGraph,
    lane_counts: LaneCounts,
    visited: *Bits,
    plan: *Plan,
    seed: Id,
) !bool {
    const ops = f.insts.items(.op);
    var members: ArrayList(Id) = .empty;
    var in_group = try Bits.init(s, ops.len);
    var shrns: ArrayList(Id) = .empty;
    var shifts: ArrayList(ShiftEdit) = .empty;
    var counts: ArrayList(u32) = .empty;
    var seen_counts = try Bits.init(s, lane_counts.items.len);

    try members.append(s, seed);
    in_group.set(seed);
    var high_mode: ?bool = null;

    var q: usize = 0;
    while (q < members.items.len) : (q += 1) {
        if (members.items.len > 64) return false;
        const cur = members.items[q];
        visited.set(cur);
        const x = f.insts.get(cur);
        if (isByteMaskShrn4(f, cur)) {
            try shrns.append(s, cur);
        } else if (x.op == .phi) {
            // Every incoming of a group phi must also be in the group.
            for (f.phiArgsOf(cur)) |inc| {
                const iv = inc.value;
                if (in_group.get(iv)) continue;
                const ix = f.insts.get(iv);
                if (isByteMaskShrn4(f, iv) or ix.op == .copy or ix.op == .phi) {
                    in_group.set(iv);
                    try members.append(s, iv);
                } else if ((ix.op == .lsr or ix.op == .shl) and matchShiftBy4(f, ix.rhs) != null) {
                    const is_high = ix.op == .shl;
                    if (high_mode) |hm| {
                        if (hm != is_high) return false;
                    } else high_mode = is_high;
                    in_group.set(iv);
                    try members.append(s, iv);
                    if (!in_group.get(ix.lhs)) {
                        in_group.set(ix.lhs);
                        try members.append(s, ix.lhs);
                    }
                } else return false;
            }
        } else if (x.op == .copy) {
            if (!in_group.get(x.lhs)) {
                in_group.set(x.lhs);
                try members.append(s, x.lhs);
            }
        } else if ((x.op == .lsr or x.op == .shl) and matchShiftBy4(f, x.rhs) != null) {
            const amt = matchShiftBy4(f, x.rhs).?;
            const is_high = x.op == .shl;
            if (high_mode) |hm| {
                if (hm != is_high) return false;
            } else high_mode = is_high;
            try shifts.append(s, .{ .inst = cur, .amt = amt, .high = is_high });
            if (!in_group.get(x.lhs)) {
                in_group.set(x.lhs);
                try members.append(s, x.lhs);
            }
        } else return false;

        // Inspect every user of `cur`.
        for (uses.of(cur)) |u| {
            const ux = f.insts.get(u);
            if (ux.op == .branch and ux.lhs == cur) continue;
            if (isZeroCompare(f, u, cur) != null) continue;
            const lc_idx = lane_counts.by_direct[u];
            if (lc_idx != NONE and lane_counts.items[lc_idx].src == cur) {
                const lc = lane_counts.items[lc_idx];
                if (high_mode) |hm| {
                    if (hm != lc.high) return false;
                } else high_mode = lc.high;
                if (!seen_counts.get(lc_idx)) {
                    seen_counts.set(lc_idx);
                    try counts.append(s, lc_idx);
                }
                continue;
            }
            if (ux.op == .phi or ux.op == .copy) {
                if (!in_group.get(u)) {
                    in_group.set(u);
                    try members.append(s, u);
                }
                continue;
            }
            if ((ux.op == .lsr or ux.op == .shl) and ux.lhs == cur and matchShiftBy4(f, ux.rhs) != null) {
                const is_high = ux.op == .shl;
                if (high_mode) |hm| {
                    if (hm != is_high) return false;
                } else high_mode = is_high;
                if (!in_group.get(u)) {
                    in_group.set(u);
                    try members.append(s, u);
                }
                continue;
            }
            // Any other consumer observes the literal 4-bit-per-byte representation; refuse group.
            return false;
        }
    }

    if (shrns.items.len == 0) return false;
    const is_high = high_mode orelse false;

    for (shrns.items) |sid| {
        const mask_vec = opt.vector_rules.signBitSource(known, f.insts.items(.lhs)[sid]);
        const m16 = try plan.emit(.{
            .op = .v128,
            .ty = .u64,
            .lhs = mask_vec,
            .rhs = mask_vec,
            .aux = ssa.VectorOp.vmask_u8x16.encode(),
        });
        if (is_high) {
            _ = try plan.immediate(.shl, m16, 48);
        }
        try plan.stage(sid, .replace);
    }

    for (shifts.items) |sh| {
        const x = f.insts.get(sh.inst);
        assert(sh.high == is_high);
        _ = try plan.binary(if (is_high) .shl else .lsr, x.lhs, sh.amt);
        try plan.stage(sh.inst, .replace);
    }

    for (counts.items) |lc_idx| {
        const lc = lane_counts.items[lc_idx];
        assert(lc.high == is_high);
        const nonzero = provenNonZeroAt(f, block_of, lc.src, block_of[lc.root]);
        const input = if (nonzero)
            lc.src
        else
            try plan.immediate(.bit_or, lc.src, if (is_high) (@as(u64, 1) << 47) else 0x10000);
        _ = if (is_high) try bit_count.highest(plan, input) else try bit_count.trailing(plan, input);
        try plan.stage(lc.root, .replace);
    }
    return true;
}

/// Drops dead pure/vector instructions left behind by `mask64` and `shrn` rewrites before vector home lowering.
fn deadCodeSweep(s: Allocator, f: *Function) !void {
    const n = f.insts.len;
    const counts = try s.alloc(u32, n);
    @memset(counts, 0);
    for (0..n) |i| {
        var it = f.operands(i);
        while (it.next()) |in| {
            if (in.value < n) counts[in.value] += 1;
        }
    }
    var work: ArrayList(Id) = .empty;
    for (0..n) |i| {
        if (counts[i] == 0 and isRemovableDead(f.insts.items(.op)[i])) {
            try work.append(s, @intCast(i));
        }
    }
    while (work.pop()) |id| {
        if (counts[id] != 0) continue;
        const x = f.insts.get(id);
        if (!isRemovableDead(x.op)) continue;
        var it = f.operands(id);
        while (it.next()) |in| {
            if (in.value < n and counts[in.value] > 0) {
                counts[in.value] -= 1;
                if (counts[in.value] == 0 and isRemovableDead(f.insts.items(.op)[in.value])) {
                    try work.append(s, in.value);
                }
            }
        }
        f.insts.set(id, .{ .op = .nop, .ty = .void });
    }
}

fn isRemovableDead(op: ssa.Op) bool {
    return switch (op) {
        .const_u64,
        .copy,
        .v128,
        .add,
        .sub,
        .mul,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        => true,
        else => false,
    };
}

const testing = std.testing;

fn hasBytes(haystack: []const u8, needle: []const u8) bool {
    return std.mem.indexOf(u8, haystack, needle) != null;
}

fn countPmovmskb(code: []const u8) usize {
    const decode = regalloc_decode;
    const dec = decode.Decoder{ .code = code };
    var pos: u32 = 0;
    var n: usize = 0;
    while (pos < code.len) {
        const s = dec.decode(pos) orelse unreachable;
        const inst = code[pos..s.next];
        if (inst.len >= 3) {
            // VEX 2-byte (`c5 xx d7`), VEX 3-byte (`c4 xx xx d7`), or legacy SSE2 (`66 [4x] 0f d7`).
            if ((inst[0] == 0xc5 and inst[2] == 0xd7) or
                (inst.len >= 4 and inst[0] == 0xc4 and inst[3] == 0xd7) or
                (inst[0] == 0x66 and ((inst[1] == 0x0f and inst[2] == 0xd7) or
                    (inst.len >= 4 and (inst[1] & 0xf0) == 0x40 and inst[2] == 0x0f and inst[3] == 0xd7))))
            {
                n += 1;
            }
        }
        pos = s.next;
    }
    return n;
}

fn countPackuswb(code: []const u8) usize {
    const decode = regalloc_decode;
    const dec = decode.Decoder{ .code = code };
    var pos: u32 = 0;
    var n: usize = 0;
    while (pos < code.len) {
        const s = dec.decode(pos) orelse unreachable;
        const inst = code[pos..s.next];
        if (inst.len >= 3) {
            if ((inst[0] == 0xc5 and inst[2] == 0x67) or
                (inst.len >= 4 and inst[0] == 0xc4 and inst[3] == 0x67) or
                (inst[0] == 0x66 and ((inst[1] == 0x0f and inst[2] == 0x67) or
                    (inst.len >= 4 and (inst[1] & 0xf0) == 0x40 and inst[2] == 0x0f and inst[3] == 0x67))))
            {
                n += 1;
            }
        }
        pos = s.next;
    }
    return n;
}

fn countPcmpgtb(code: []const u8) usize {
    const decode = regalloc_decode;
    const dec = decode.Decoder{ .code = code };
    var pos: u32 = 0;
    var n: usize = 0;
    while (pos < code.len) {
        const s = dec.decode(pos) orelse unreachable;
        const inst = code[pos..s.next];
        if (inst.len >= 3) {
            if ((inst[0] == 0xc5 and inst[2] == 0x64) or
                (inst.len >= 4 and inst[0] == 0xc4 and inst[3] == 0x64) or
                (inst[0] == 0x66 and ((inst[1] == 0x0f and inst[2] == 0x64) or
                    (inst.len >= 4 and (inst[1] & 0xf0) == 0x40 and inst[2] == 0x0f and inst[3] == 0x64))))
            {
                n += 1;
            }
        }
        pos = s.next;
    }
    return n;
}

const BuilderWriter = struct {
    b: *ssa.SsaBuilder,

    pub fn binary(w: @This(), op: ssa.Op, x: Id, y: Id) !Id {
        return w.b.binop(op, .u64, x, y);
    }

    pub fn immediate(w: @This(), op: ssa.Op, x: Id, value: u64) !Id {
        return w.binary(op, x, try w.b.constU64(value));
    }
};

test "x86 vec_masks rewrites byte-mask shrn (forward, backward, branchless) and mask64 to pmovmskb" {
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const host = @import("builtin");

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Forward `loop_search` shape: shrn(veq_u8x16, 4) with offset shift -> phi -> ctz >> 2.
    const fwd_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fwd_mask", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const edge = try b.createBlock();
        const first = try b.createBlock();
        const short = try b.createBlock();
        const miss = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const needle = try b.param(1);
        const off = try b.param(2);
        const splat = try b.v128(.splat, needle, NONE);
        const use_edge = try b.cmp(.cmp_ne, off, try b.constU64(0));
        try b.branch(use_edge, edge, first);

        b.switchToBlock(edge);
        const v_e = try b.load128(.u8x16, ptr, 0);
        const eq_e = try b.v128(.veq_u8x16, v_e, splat);
        const sh_e = try b.v128(.shrn, eq_e, try b.constU64(4));
        const at = try b.bitAnd(off, try b.constU64(15));
        const far = try b.shl(at, try b.constU64(2));
        const m_e = try b.lsr(sh_e, far);
        try b.writeVar(0, edge, m_e);
        try b.branch(m_e, short, miss);

        b.switchToBlock(first);
        const v_f = try b.load128(.u8x16, ptr, 0);
        const eq_f = try b.v128(.veq_u8x16, v_f, splat);
        const m_f = try b.v128(.shrn, eq_f, try b.constU64(4));
        try b.writeVar(0, first, m_f);
        try b.branch(m_f, short, miss);

        b.switchToBlock(short);
        const seen = try b.readVar(0, short);
        const tz = try bit_count.trailing(BuilderWriter{ .b = &b }, seen);
        try b.ret(try b.lsr(tz, try b.constU64(2)));

        b.switchToBlock(miss);
        try b.ret(try b.constU64(99));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Backward (`down`) `loop_search` shape: shrn(veq_u8x16, 4) with left shift -> phi -> clz >> 2.
    const bwd_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "bwd_mask", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const edge = try b.createBlock();
        const first = try b.createBlock();
        const short = try b.createBlock();
        const miss = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const needle = try b.param(1);
        const off = try b.param(2);
        const splat = try b.v128(.splat, needle, NONE);
        const use_edge = try b.cmp(.cmp_ult, off, try b.constU64(15));
        try b.branch(use_edge, edge, first);

        b.switchToBlock(edge);
        const v_e = try b.load128(.u8x16, ptr, 0);
        const eq_e = try b.v128(.veq_u8x16, v_e, splat);
        const sh_e = try b.v128(.shrn, eq_e, try b.constU64(4));
        const at = try b.bitAnd(off, try b.constU64(15));
        const rem = try b.sub(try b.constU64(15), at);
        const far = try b.shl(rem, try b.constU64(2));
        const m_e = try b.shl(sh_e, far);
        try b.writeVar(0, edge, m_e);
        try b.branch(m_e, short, miss);

        b.switchToBlock(first);
        const v_f = try b.load128(.u8x16, ptr, 0);
        const eq_f = try b.v128(.veq_u8x16, v_f, splat);
        const m_f = try b.v128(.shrn, eq_f, try b.constU64(4));
        try b.writeVar(0, first, m_f);
        try b.branch(m_f, short, miss);

        b.switchToBlock(short);
        const seen = try b.readVar(0, short);
        const lz = try bit_count.highest(BuilderWriter{ .b = &b }, seen);
        try b.ret(try b.lsr(lz, try b.constU64(2)));

        b.switchToBlock(miss);
        try b.ret(try b.constU64(99));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Branchless `first_lane` shape: shrn(veq_u8x16, 4) -> ctz >> 2 without nonzero guard (returns 16 on miss).
    const branchless_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "branchless_mask", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const splat = try b.v128(.splat, try b.param(1), NONE);
        const eq = try b.v128(.veq_u8x16, v, splat);
        const word = try b.v128(.shrn, eq, try b.constU64(4));
        const tz = try bit_count.trailing(BuilderWriter{ .b = &b }, word);
        try b.ret(try b.lsr(tz, try b.constU64(2)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. 64-byte `mask64` tree (`vpairs_u8x16` + `0x80402010_08040201` weights) -> 4x `pmovmskb`.
    const mask64_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mask64_fn", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const splat = try b.v128(.splat, try b.param(1), NONE);
        const w_const = try b.constU64(mask64_weights);
        const weights = try b.v128(.vsplat64, w_const, NONE);
        var parts: [4]Id = undefined;
        for (&parts, 0..) |*part, k| {
            const v = try b.load128(.u8x16, ptr, @intCast(16 * k));
            part.* = try b.v128(.vand128, try b.v128(.veq_u8x16, v, splat), weights);
        }
        const lo = try b.v128(.vpairs_u8x16, parts[0], parts[1]);
        const hi = try b.v128(.vpairs_u8x16, parts[2], parts[3]);
        const all = try b.v128(.vpairs_u8x16, lo, hi);
        const words = try b.v128(.vpairs_u8x16, all, all);
        try b.ret(try b.v128(.vword0, words, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 5. Escaping `shrn` negative control: must stay literal `shrn` (not rewritten to `vmask_u8x16`).
    const escape_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "escape_shrn", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const splat = try b.v128(.splat, try b.param(1), NONE);
        const eq = try b.v128(.veq_u8x16, v, splat);
        try b.ret(try b.v128(.shrn, eq, try b.constU64(4)));
        break :blk try m.addFunction(a, try b.finish());
    };

    const swar_33 = [_]u8{ 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33, 0x33 };
    const cpus = [_]CpuFeatures{
        .{},
        .{ .avx = true, .avx2 = true, .bmi1 = true, .bmi2 = true, .lzcnt = true },
    };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var img = try x86.compileModuleFor(a, &m, mode, cpu);
            defer img.deinit(a);

            for ([_]u32{ fwd_id, bwd_id, branchless_id, mask64_id }) |fid| {
                const bytes = img.functionBytes(fid);
                try testing.expectEqual(@as(usize, 0), countPackuswb(bytes));
                try testing.expect(!hasBytes(bytes, &swar_33));
            }
            // `hoistBranchPrefixPass` deduplicates the identical `movdqu + pcmpeqb + pmovmskb` prefix
            // shared by `edge` and `first`, leaving 1 `pmovmskb` in both forward and backward search.
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(fwd_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(bwd_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(branchless_id)));
            try testing.expectEqual(@as(usize, if (cpu.avx2) 2 else 4), countPmovmskb(img.functionBytes(mask64_id)));
            // Escaping `shrn` must keep `packuswb` and not emit `pmovmskb`.
            try testing.expectEqual(@as(usize, 1), countPackuswb(img.functionBytes(escape_id)));
            try testing.expectEqual(@as(usize, 0), countPmovmskb(img.functionBytes(escape_id)));

            if (comptime host.cpu.arch == .x86_64) {
                const host_cpu = CpuFeatures.native();
                const runnable = (!cpu.avx2 or (host_cpu.avx and host_cpu.avx2)) and
                    (!cpu.bmi1 or host_cpu.bmi1) and
                    (!cpu.bmi2 or host_cpu.bmi2) and
                    (!cpu.lzcnt or host_cpu.lzcnt);
                if (!runnable) continue;
                const abi: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const runFwd = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, fwd_id);
                const runBwd = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, bwd_id);
                const runBranchless = try arena.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, branchless_id);
                const runMask64 = try arena.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, mask64_id);
                const runEscape = try arena.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, escape_id);

                // Test all 16 lanes + miss + every offset `0..15`.
                var buf16: [16]u8 = @splat(0x20);
                try testing.expectEqual(@as(u64, 99), runFwd(&buf16, 0x7f, 0));
                try testing.expectEqual(@as(u64, 99), runBwd(&buf16, 0x7f, 15));
                try testing.expectEqual(@as(u64, 16), runBranchless(&buf16, 0x7f));
                try testing.expectEqual(@as(u64, 0), runEscape(&buf16, 0x7f));
                for (0..16) |lane| {
                    buf16[lane] = 0x7f;
                    try testing.expectEqual(@as(u64, lane), runBranchless(&buf16, 0x7f));
                    try testing.expectEqual(@as(u64, 0xf) << @intCast(4 * lane), runEscape(&buf16, 0x7f));
                    for (0..16) |off| {
                        const want_fwd: u64 = if (lane >= off) lane - off else 99;
                        try testing.expectEqual(want_fwd, runFwd(&buf16, 0x7f, off));
                        const want_bwd: u64 = if (lane <= off) off - lane else 99;
                        try testing.expectEqual(want_bwd, runBwd(&buf16, 0x7f, off));
                    }
                    buf16[lane] = 0x20;
                }

                // Test all 64 positions + all-miss + all-hit for `mask64`.
                var buf64: [64]u8 = @splat(0x11);
                try testing.expectEqual(@as(u64, 0), runMask64(&buf64, 0xaa));
                for (0..64) |bit| {
                    buf64[bit] = 0xaa;
                    try testing.expectEqual(@as(u64, 1) << @intCast(bit), runMask64(&buf64, 0xaa));
                    buf64[bit] = 0x11;
                }
                @memset(&buf64, 0xaa);
                try testing.expectEqual(std.math.maxInt(u64), runMask64(&buf64, 0xaa));
            }
        }
    }
}

test "x86 vec_masks folds sign-bit wrappers feeding vmask_u8x16 and mask64 with exact semantics" {
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const host = @import("builtin");

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Raw bytes -> vgt_i8x16(0, x) -> vmask_u8x16: must emit 0 pcmpgtb and 1 pmovmskb.
    const raw_gt0_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "raw_gt0", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        const cmp = try b.v128(.vgt_i8x16, zero, v);
        try b.ret(try b.v128(.vmask_u8x16, cmp, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. veq_u8x16 + vgt_i8x16(0, eq) + vmask_u8x16: must fold directly to veq + pmovmskb (0 pcmpgtb).
    const eq_gt0_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "eq_gt0", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const splat = try b.v128(.splat, try b.param(1), NONE);
        const eq = try b.v128(.veq_u8x16, v, splat);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        const cmp = try b.v128(.vgt_i8x16, zero, eq);
        try b.ret(try b.v128(.vmask_u8x16, cmp, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. 64-byte mask64 tree over vgt_i8x16(0, chunk) (ASCII/UTF-8 scan shape): 4 pmovmskb, 0 pcmpgtb.
    const mask64_gt0_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mask64_gt0", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        const weights = try b.v128(.vsplat64, try b.constU64(mask64_weights), NONE);
        var parts: [4]Id = undefined;
        for (&parts, 0..) |*part, k| {
            const v = try b.load128(.u8x16, ptr, @intCast(16 * k));
            part.* = try b.v128(.vand128, try b.v128(.vgt_i8x16, zero, v), weights);
        }
        const lo = try b.v128(.vpairs_u8x16, parts[0], parts[1]);
        const hi = try b.v128(.vpairs_u8x16, parts[2], parts[3]);
        const all = try b.v128(.vpairs_u8x16, lo, hi);
        const words = try b.v128(.vpairs_u8x16, all, all);
        try b.ret(try b.v128(.vword0, words, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. vand128(x, 0x80..80) and vsari(x, width=8, by=7) feeding vmask_u8x16: fold directly to pmovmskb(x).
    const and80_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "and80_mask", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const hi = try b.v128(.vsplat64, try b.constU64(0x8080_8080_8080_8080), NONE);
        try b.ret(try b.v128(.vmask_u8x16, try b.v128(.vand128, v, hi), NONE));
        break :blk try m.addFunction(a, try b.finish());
    };
    const sari7_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sari7_mask", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const shifted = try b.turned(.vsari, v, .{ .width = 8, .by = 7 });
        try b.ret(try b.v128(.vmask_u8x16, shifted, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 5. Multi-use control: vgt_i8x16(0, x) also stored to memory; store keeps pcmpgtb, vmask_u8x16 reads x.
    const multi_use_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_use_gt0", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        const cmp = try b.v128(.vgt_i8x16, zero, v);
        try b.store128(try b.param(1), cmp, 0);
        try b.ret(try b.v128(.vmask_u8x16, cmp, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 6. Negative controls: vgt_i8x16(splat(1), x) and vgt_i8x16(x, 0) MUST NOT fold.
    const gt1_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_gt1", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const one = try b.v128(.vsplat64, try b.constU64(0x0101_0101_0101_0101), NONE);
        try b.ret(try b.v128(.vmask_u8x16, try b.v128(.vgt_i8x16, one, v), NONE));
        break :blk try m.addFunction(a, try b.finish());
    };
    const rev_gt0_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_rev_gt0", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.ret(try b.v128(.vmask_u8x16, try b.v128(.vgt_i8x16, v, zero), NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    const cpus = [_]CpuFeatures{
        .{},
        .{ .avx = true, .avx2 = true, .bmi1 = true, .bmi2 = true, .lzcnt = true },
    };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var img = try x86.compileModuleFor(a, &m, mode, cpu);
            defer img.deinit(a);

            try testing.expectEqual(@as(usize, 0), countPcmpgtb(img.functionBytes(raw_gt0_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(raw_gt0_id)));
            try testing.expectEqual(@as(usize, 0), countPcmpgtb(img.functionBytes(eq_gt0_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(eq_gt0_id)));
            try testing.expectEqual(@as(usize, 0), countPcmpgtb(img.functionBytes(mask64_gt0_id)));
            try testing.expectEqual(
                @as(usize, if (cpu.avx2) 2 else 4),
                countPmovmskb(img.functionBytes(mask64_gt0_id)),
            );
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(and80_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(sari7_id)));
            try testing.expectEqual(@as(usize, 1), countPcmpgtb(img.functionBytes(multi_use_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(multi_use_id)));
            try testing.expectEqual(@as(usize, 1), countPcmpgtb(img.functionBytes(gt1_id)));
            try testing.expectEqual(@as(usize, 1), countPcmpgtb(img.functionBytes(rev_gt0_id)));

            if (comptime host.cpu.arch == .x86_64) {
                const host_cpu = CpuFeatures.native();
                const runnable = (!cpu.avx2 or (host_cpu.avx and host_cpu.avx2)) and
                    (!cpu.bmi1 or host_cpu.bmi1) and
                    (!cpu.bmi2 or host_cpu.bmi2) and
                    (!cpu.lzcnt or host_cpu.lzcnt);
                if (!runnable) continue;
                const abi: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const runRawGt0 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, raw_gt0_id);
                const runEqGt0 = try arena.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, eq_gt0_id);
                const runMask64Gt0 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, mask64_gt0_id);
                const runAnd80 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, and80_id);
                const runSari7 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, sari7_id);
                const runMulti = try arena.getFn(*const fn ([*]const u8, [*]u8) callconv(abi) u64, multi_use_id);
                const runGt1 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, gt1_id);
                const runRevGt0 = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, rev_gt0_id);

                // Exhaustively test all 256 byte values 0x00..0xFF.
                for (0..16) |chunk| {
                    var buf: [16]u8 = undefined;
                    var out_cmp: [16]u8 = @splat(0x55);
                    var want_sign: u64 = 0;
                    var want_gt1: u64 = 0;
                    var want_rev: u64 = 0;
                    var want_eq: u64 = 0;
                    for (&buf, 0..) |*byte, lane| {
                        const b: u8 = @intCast(chunk * 16 + lane);
                        byte.* = b;
                        const sb: i8 = @bitCast(b);
                        if (b & 0x80 != 0) want_sign |= @as(u64, 1) << @intCast(lane);
                        if (1 > sb) want_gt1 |= @as(u64, 1) << @intCast(lane);
                        if (sb > 0) want_rev |= @as(u64, 1) << @intCast(lane);
                        if (b == 0x80) want_eq |= @as(u64, 1) << @intCast(lane);
                    }
                    try testing.expectEqual(want_sign, runRawGt0(&buf));
                    try testing.expectEqual(want_sign, runAnd80(&buf));
                    try testing.expectEqual(want_sign, runSari7(&buf));
                    try testing.expectEqual(want_eq, runEqGt0(&buf, 0x80));
                    try testing.expectEqual(want_sign, runMulti(&buf, &out_cmp));
                    for (buf, out_cmp) |b, c| {
                        try testing.expectEqual(if (b & 0x80 != 0) @as(u8, 0xff) else 0, c);
                    }
                    try testing.expectEqual(want_gt1, runGt1(&buf));
                    try testing.expectEqual(want_rev, runRevGt0(&buf));
                }

                // Boundary bytes {0x00, 0x7f, 0x80, 0xff} repeated across 64 bytes for mask64_gt0.
                var buf64: [64]u8 = undefined;
                var want64: u64 = 0;
                const edges = [_]u8{ 0x00, 0x7f, 0x80, 0xff };
                for (&buf64, 0..) |*b, idx| {
                    b.* = edges[idx % edges.len];
                    if (b.* & 0x80 != 0) want64 |= @as(u64, 1) << @intCast(idx);
                }
                try testing.expectEqual(want64, runMask64Gt0(&buf64));
            }
        }
    }
}

fn countPmaxub(code: []const u8) usize {
    const dec = regalloc_decode.Decoder{ .code = code };
    var pos: u32 = 0;
    var n: usize = 0;
    while (pos < code.len) {
        const s = dec.decode(pos) orelse unreachable;
        const inst = code[pos..s.next];
        if (inst.len >= 3) {
            if ((inst[0] == 0xc5 and inst[2] == 0xde) or
                (inst.len >= 4 and inst[0] == 0xc4 and inst[3] == 0xde) or
                (inst[0] == 0x66 and ((inst[1] == 0x0f and inst[2] == 0xde) or
                    (inst.len >= 4 and (inst[1] & 0xf0) == 0x40 and inst[2] == 0x0f and inst[3] == 0xde))))
            {
                n += 1;
            }
        }
        pos = s.next;
    }
    return n;
}

test "x86 vec_masks rewrites zero-tested max to pmovmskb and keeps exact max when value escapes" {
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const host = @import("builtin");

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Zero-tested `max(v & 0x80)` -> direct `pmovmskb(v)` with 0 `pmaxub`.
    const sign_nz_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "max_sign_nz", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const mask = try b.v128(.vsplat64, try b.constU64(0x8080_8080_8080_8080), NONE);
        const mx = try b.v128(.max, try b.v128(.vand128, v, mask), NONE);
        try b.branch(mx, yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Zero-tested `max(v)` for arbitrary bytes -> `pcmpeqb(v, 0) + pmovmskb ^ 0xffff`, 0 `pmaxub`.
    const any_nz_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "max_any_nz", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        const mx = try b.v128(.max, v, NONE);
        try b.ret(try b.cmp(.cmp_ne, mx, try b.constU64(0)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Negative control: escaping numeric `max(v)` must keep `pmaxub` and return exact max byte.
    const exact_max_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "max_exact", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        try b.ret(try b.v128(.max, v, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    const cpus = [_]CpuFeatures{
        .{},
        .{ .avx = true, .avx2 = true, .bmi1 = true, .bmi2 = true, .lzcnt = true },
    };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var img = try x86.compileModuleFor(a, &m, mode, cpu);
            defer img.deinit(a);

            try testing.expectEqual(@as(usize, 0), countPmaxub(img.functionBytes(sign_nz_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(sign_nz_id)));
            try testing.expectEqual(@as(usize, 0), countPmaxub(img.functionBytes(any_nz_id)));
            try testing.expectEqual(@as(usize, 1), countPmovmskb(img.functionBytes(any_nz_id)));
            try testing.expectEqual(@as(usize, 4), countPmaxub(img.functionBytes(exact_max_id)));
            try testing.expectEqual(@as(usize, 0), countPmovmskb(img.functionBytes(exact_max_id)));

            if (comptime host.cpu.arch == .x86_64) {
                const host_cpu = CpuFeatures.native();
                if (cpu.avx2 and (!host_cpu.avx or !host_cpu.avx2)) continue;
                const abi: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const runSign = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, sign_nz_id);
                const runAny = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, any_nz_id);
                const runExact = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, exact_max_id);

                var buf: [16]u8 = @splat(0);
                try testing.expectEqual(@as(u64, 0), runSign(&buf));
                try testing.expectEqual(@as(u64, 0), runAny(&buf));
                try testing.expectEqual(@as(u64, 0), runExact(&buf));
                for (0..16) |lane| {
                    for ([_]u8{ 0x01, 0x40, 0x7f, 0x80, 0xff }) |val| {
                        buf[lane] = val;
                        try testing.expectEqual(@as(u64, @intFromBool((val & 0x80) != 0)), runSign(&buf));
                        try testing.expectEqual(@as(u64, 1), runAny(&buf));
                        try testing.expectEqual(@as(u64, val), runExact(&buf));
                        buf[lane] = 0;
                    }
                }
            }
        }
    }
}
