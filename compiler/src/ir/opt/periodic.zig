//! General periodic monoid loop collapsing.
//!
//! For any counted natural loop `iv = 0..N` (stride 1) whose body is
//! observationally read-only (no external memory writes, syscalls, or atomics)
//! and whose only loop-carried state besides `iv` are linear-additive wrapping
//! u64 accumulators, if every non-control use of `iv` passes through periodic
//! projections with combined period `P = lcm(P_k)`:
//!   sum_{i=0}^{N-1} Delta(i) = q * sum_{j=0}^{P-1} Delta(j) + sum_{j=0}^{r-1} Delta(j)
//! where N = q*P + r. Preserves exact bit-for-bit wrapping semantics, exact
//! tail remainders for dynamic N, and exact first-panic iteration for trapping
//! read-only expressions.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const scev = @import("scev.zig");
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const F = ssa.Function;
const A = std.mem.Allocator;
const Inst = ssa.Inst;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

const max_period: u64 = 1 << 24;
const max_dynamic_period: u64 = 65536;

fn literal(f: *const F, v: Id) ?u64 {
    if (v >= f.insts.len) return null;
    const x = f.insts.get(v);
    return if (x.op == .const_u64) x.constVal() else null;
}

fn gcd(a_in: u64, b_in: u64) u64 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn lcmBounded(a: u64, b: u64) ?u64 {
    if (a == 0 or b == 0) return null;
    const g = gcd(a, b);
    const res: u128 = @as(u128, a / g) * @as(u128, b);
    if (res > max_period) return null;
    return @intCast(res);
}

fn pow2MaskPeriod(mask: u64) ?u64 {
    if (mask == 0) return 1;
    if (mask >= (@as(u64, 1) << 63)) return null;
    const bits: u6 = @intCast(64 - @clz(mask));
    if (bits > 24) return null;
    return @as(u64, 1) << bits;
}

const Control = struct { guard: Id, step: Id };

// Only an untransformed induction variable may introduce another level.
// Check every use, including phi edges and operands stored outside the instruction.
fn loopPeriod(f: *const F, members: []const u32, val: Id, control: ?Control, shift: u6) ?u64 {
    var period: u64 = 1;
    for (members) |b| {
        const blk = f.blocks.items[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const uid: Id = @intCast(i);
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (control) |c| {
                    if (use.value == c.step and uid != val) return null;
                    if (uid == c.guard or uid == c.step) continue;
                }
                if (use.value != val) continue;
                const u = f.insts.get(uid);
                const other = if (u.lhs == val) u.rhs else u.lhs;
                const p: u64 = switch (u.op) {
                    .bit_and => (pow2MaskPeriod(literal(f, other) orelse return null) orelse return null) << shift,
                    .urem => blk: {
                        if (u.ty != .u64 or u.lhs != val or shift != 0) return null;
                        const d = literal(f, u.rhs) orelse return null;
                        // Wrapping a product mod 2^64 preserves only divisors of 2^64.
                        if (control == null and !std.math.isPowerOfTwo(d)) return null;
                        break :blk d;
                    },
                    .lsr, .mul => blk: {
                        if (control == null or u.ty != .u64) return null;
                        const k = literal(f, other) orelse return null;
                        if (u.op == .lsr and (u.lhs != val or k >= 24)) return null;
                        break :blk loopPeriod(f, members, uid, null, if (u.op == .lsr) @intCast(k) else 0) orelse return null;
                    },
                    else => return null,
                };
                period = lcmBounded(period, p) orelse return null;
                break;
            }
        }
    }
    return period;
}

/// Returns true iff `cond_id` is used ONLY as the condition of branches inside `members`
/// whose true edge enters a no-return panic subgraph.
fn isPanicOnlyGuard(f: *const F, inside: Bitset, callees: ssa.CalleeFacts, cond_id: Id) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    var saw_branch = false;
    for (blocks, 0..) |blk, bi| {
        const b: u32 = @intCast(bi);
        const in_loop = inside.get(b);
        if (!in_loop and isNoReturnExit(f, b, callees, inside)) continue;
        for (blk.inst_start + 1..blk.inst_end) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value != cond_id) continue;
                if (!in_loop or ops[i] != .branch or use.kind != .lhs) return false;
                const br = f.insts.get(i);
                if (!isNoReturnExit(f, br.rhs, callees, inside)) return false;
                saw_branch = true;
            }
        }
    }
    return saw_branch;
}

/// Checks whether accumulator `acc` is strictly linear-additive inside `members`
/// (never read by branches, comparisons, memory, calls, or nonlinear ops, and never reset).
/// Monotonic unsigned overflow guards (`cmp_ult(acc + delta, acc)` / `adds_c(acc, delta)`)
/// branching solely to cold no-return panic blocks are permitted and flagged in `has_ovf`.
fn isLinearAdditive(f: *const F, members: []const u32, inside: Bitset, callees: ssa.CalleeFacts, acc: Id, acc_next: Id, taint: Bitset, has_ovf: *bool) bool {
    taint.clearAll();
    taint.set(acc);
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);

    var changed = true;
    var fuel: usize = 32;
    while (changed) {
        if (fuel == 0) return false;
        fuel -= 1;
        changed = false;
        for (members) |b| {
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end) |id_usize| {
                const id: u32 = @intCast(id_usize);
                if (id == acc) continue;
                const op = ops[id];
                if (op == .phi) {
                    var any_t = false;
                    for (f.phiArgsOf(id)) |inc| {
                        if (taint.get(inc.value)) any_t = true;
                    }
                    if (!any_t) continue;
                    if (tys[id] != .u64) return false;
                    for (f.phiArgsOf(id)) |inc| {
                        if (!inside.get(inc.block)) return false;
                    }
                    if (!taint.get(id)) {
                        taint.set(id);
                        changed = true;
                    }
                    continue;
                }
                var inputs = f.operands(id);
                while (inputs.next()) |use| {
                    if (taint.get(use.value)) break;
                } else continue;
                switch (op) {
                    .copy => if (tys[id] != .u64) return false,
                    .add => {
                        if (tys[id] != .u64) return false;
                        // Exactly ONE operand may depend on acc (acc + acc is nonlinear!).
                        if (taint.get(lhss[id]) and taint.get(rhss[id])) return false;
                    },
                    .select => {
                        if (tys[id] != .u64 or taint.get(lhss[id])) return false;
                        if (!taint.get(rhss[id]) or !taint.get(auxs[id])) return false;
                    },
                    .cmp_ult => {
                        const l = lhss[id];
                        const r = rhss[id];
                        if (ops[l] != .add or tys[l] != .u64 or !taint.get(l) or !taint.get(r)) return false;
                        if (lhss[l] != r and rhss[l] != r) return false;
                        if (!isPanicOnlyGuard(f, inside, callees, id)) return false;
                        has_ovf.* = true;
                        continue;
                    },
                    .adds_c => {
                        if (tys[lhss[id]] != .u64 or taint.get(lhss[id]) == taint.get(rhss[id])) return false;
                        if (!isPanicOnlyGuard(f, inside, callees, id)) return false;
                        has_ovf.* = true;
                        continue;
                    },
                    else => return false,
                }
                if (!taint.get(id)) {
                    taint.set(id);
                    changed = true;
                }
            }
        }
    }
    // Verify EVERY phi in taint has ALL incomings in taint (no path may reset acc!).
    for (members) |b| {
        const blk = blocks[b];
        var id = blk.inst_start + 1;
        while (id < blk.inst_end and ops[id] == .phi) : (id += 1) {
            if (id == acc or !taint.get(id)) continue;
            for (f.phiArgsOf(id)) |inc| {
                if (!taint.get(inc.value)) return false;
            }
        }
    }
    return taint.get(acc_next);
}

const AccInfo = struct {
    phi: Id,
    init: Id,
    init_incoming_idx: u32,
};

const max_latches = 8;

const Match = struct {
    header: u32,
    pre: u32,
    latches: [max_latches]u32,
    latch_count: usize,
    exit: u32,
    iv: Id,
    guard: Id,
    bound: Id,
    period: u64,
    accs: [4]AccInfo,
    acc_count: usize,
    has_ovf_guard: bool,
};

fn markBytes(bits: *[4]u64, off: u64, width: u64) void {
    var k: u64 = 0;
    while (k < width and off + k < 256) : (k += 1) {
        const b = off + k;
        bits[@intCast(b >> 6)] |= @as(u64, 1) << @intCast(b & 63);
    }
}

fn hasBytes(bits: [4]u64, off: u64, width: u64) bool {
    if (off + width > 256) return false;
    var k: u64 = 0;
    while (k < width) : (k += 1) {
        const b = off + k;
        if ((bits[@intCast(b >> 6)] & (@as(u64, 1) << @intCast(b & 63))) == 0) return false;
    }
    return true;
}

/// Returns true iff every execution path starting at `start` stays outside `inside`
/// and terminates only in `.trap` or a `.noreturn_` call (bounded DAG check).
fn isNoReturnExit(f: *const F, start: u32, callees: ssa.CalleeFacts, inside: Bitset) bool {
    const blocks = f.blocks.items;
    if (start >= blocks.len or inside.get(start)) return false;
    var queue: [16]u32 = undefined;
    var qlen: usize = 0;
    queue[0] = start;
    qlen = 1;
    var idx: usize = 0;
    while (idx < qlen) : (idx += 1) {
        const b = queue[idx];
        if (f.isColdBlock(b, callees)) continue;
        const term = f.terminator(b);
        if (term.op == .trap) continue;
        if (term.op != .jump and term.op != .branch) return false;
        for (term.edges()) |to| {
            if (to == NONE) continue;
            if (to >= blocks.len or inside.get(to)) return false;
            var seen = false;
            for (queue[0..qlen]) |prev| {
                if (prev == to) {
                    seen = true;
                    break;
                }
            }
            if (seen) continue;
            if (qlen == queue.len) return false;
            queue[qlen] = to;
            qlen += 1;
        }
    }
    return true;
}

fn isFullSlotFillLoop(f: *const F, b: u32, slot: Id, slot_size: u64, origin: []const Id) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    if (blocks[b].preds_len != 2) return false;
    const term = f.terminator(b);
    if (term.op != .branch) return false;
    // Must be a 1-block loop whose true edge loops back to `b` on `cmp_ult(j + 1, slot_size)`.
    if (term.rhs != b or term.aux == b) return false;
    const cond = f.insts.get(term.lhs);
    if (cond.op != .cmp_ult or (literal(f, cond.rhs) orelse return false) != slot_size) return false;
    const step = f.insts.get(cond.lhs);
    if (step.op != .add or step.ty != .u64) return false;
    var iv: Id = NONE;
    if ((literal(f, step.rhs) orelse 0) == 1) iv = step.lhs else if ((literal(f, step.lhs) orelse 0) == 1) iv = step.rhs else return false;
    if (iv >= f.insts.len or ops[iv] != .phi or auxs[iv] != b or rhss[iv] != 2) return false;
    var init_zero = false;
    var back_step = false;
    for (f.phiArgsOf(iv)) |inc| {
        if (inc.block == b) {
            if (inc.value == cond.lhs) back_step = true;
        } else {
            if ((literal(f, inc.value) orelse 1) == 0) init_zero = true;
        }
    }
    if (!init_zero or !back_step) return false;
    // Check for an unconditional `store8` at `slot + iv` (offset 0).
    const blk = blocks[b];
    for (blk.inst_start + 1..blk.inst_end) |i| {
        if (ops[i] != .store8 or auxs[i] != 0) continue;
        const ptr = lhss[i];
        if (ptr >= origin.len or origin[ptr] != slot) continue;
        const p = f.insts.get(ptr);
        if (p.op == .add and ((p.lhs == slot and p.rhs == iv) or (p.rhs == slot and p.lhs == iv))) return true;
        if (p.op == .gep and p.lhs == slot and p.rhs == iv and p.aux == 1) return true;
    }
    return false;
}

/// Identifies private `stack_alloc` slots written inside `members` that carry zero
/// state across iterations of `header` and are never observed after `exit`.
fn findLoopLocalSlots(
    f: *const F,
    tree: *const ssa.DomInfo,
    members: []const u32,
    inside: Bitset,
    header: u32,
    entry_body: u32,
    callees: ssa.CalleeFacts,
    scratch: A,
    origin_out: []Id,
    loop_local: Bitset,
) !void {
    const n = f.insts.len;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    const blocks = f.blocks.items;

    @memset(origin_out, NONE);
    const const_off = try scratch.alloc(?u32, n);
    defer scratch.free(const_off);
    @memset(const_off, null);
    const def_blk = try scratch.alloc(u32, n);
    defer scratch.free(def_blk);
    @memset(def_blk, NONE);

    var candidate = try Bitset.init(scratch, n);
    defer candidate.deinit(scratch);
    for (blocks, 0..) |blk, bi| {
        for (blk.inst_start + 1..blk.inst_end) |i| {
            def_blk[i] = @intCast(bi);
            if (ops[i] == .stack_alloc and auxs[i] == NONE and lhss[i] > 0 and lhss[i] <= 256) {
                candidate.set(i);
                origin_out[i] = @intCast(i);
                const_off[i] = 0;
            }
        }
    }

    // Propagate base slot and optional constant byte offset through pointer ops.
    for (0..n) |i| {
        if (origin_out[i] != NONE) continue;
        switch (ops[i]) {
            .copy, .reinterpret => {
                const l = lhss[i];
                if (l < i and origin_out[l] != NONE) {
                    origin_out[i] = origin_out[l];
                    const_off[i] = const_off[l];
                }
            },
            .gep => {
                const l = lhss[i];
                if (l < i and origin_out[l] != NONE) {
                    origin_out[i] = origin_out[l];
                    if (const_off[l]) |base_o| {
                        if (literal(f, rhss[i])) |idx| {
                            const delta = std.math.mul(u64, idx, auxs[i]) catch null;
                            if (delta) |d| {
                                if (base_o + d <= 256) const_off[i] = @intCast(base_o + d);
                            }
                        }
                    }
                }
            },
            .add => {
                const l = lhss[i];
                const r = rhss[i];
                if (l < i and origin_out[l] != NONE) {
                    origin_out[i] = origin_out[l];
                    if (const_off[l]) |base_o| {
                        if (literal(f, r)) |d| {
                            if (base_o + d <= 256) const_off[i] = @intCast(base_o + d);
                        }
                    }
                } else if (r < i and origin_out[r] != NONE) {
                    origin_out[i] = origin_out[r];
                    if (const_off[r]) |base_o| {
                        if (literal(f, l)) |d| {
                            if (base_o + d <= 256) const_off[i] = @intCast(base_o + d);
                        }
                    }
                }
            },
            else => {},
        }
    }

    // Reject any slot that escapes or is observed outside the loop (except strictly before header
    // or in cold no-return panic exits).
    var written_in_loop = try Bitset.init(scratch, n);
    defer written_in_loop.deinit(scratch);
    var arg0_call_written = try Bitset.init(scratch, n);
    defer arg0_call_written.deinit(scratch);
    for (blocks, 0..) |blk, bi| {
        const b: u32 = @intCast(bi);
        const in_loop = inside.get(b);
        if (!in_loop and isNoReturnExit(f, b, callees, inside)) continue;
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const op = ops[i];
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value >= n) continue;
                const root = origin_out[use.value];
                if (root == NONE or !candidate.get(root)) continue;
                if (!in_loop) {
                    // Any use after or outside the loop's pre-dominating path disqualifies scratch reuse.
                    if (tree.rpo_num[b] == NONE or !tree.dominates(b, header) or b == header) {
                        candidate.clear(root);
                        continue;
                    }
                } else if (b == header) {
                    candidate.clear(root);
                    continue;
                }
                if (op == .copy or op == .gep or op == .reinterpret) {
                    if (use.kind == .lhs) continue;
                } else if (op == .add) {
                    continue;
                } else if (op.accessWidth() != 0 and !op.isStore()) {
                    if (use.kind == .lhs) continue;
                } else if (op.isStore()) {
                    if (use.kind == .lhs) {
                        if (in_loop) written_in_loop.set(root);
                        continue;
                    }
                } else if (op == .call and auxs[i] < callees.len) {
                    const ca = callees[auxs[i]];
                    if (ca.noreturn_ or ca.readonly) continue;
                    if (ca.writes_only_arg0) {
                        const cargs = f.callArgsOf(i);
                        if (cargs.len >= 1 and cargs[0] == use.value and use.index == f.insts.items(.lhs)[i]) {
                            if (in_loop) {
                                written_in_loop.set(root);
                                arg0_call_written.set(root);
                            }
                            continue;
                        }
                        // Also allow read-only use in other argument positions of a writes_only_arg0 call.
                        if (cargs.len >= 1 and use.index != f.insts.items(.lhs)[i]) continue;
                    }
                }
                candidate.clear(root);
            }
        }
    }

    // For each candidate:
    // - If allocated inside the loop, it is trivially loop-local (whether written or panic-only).
    // - If allocated outside the loop and written inside the loop, run a forward must-init
    //   byte-bitmask dataflow over `members` (`out[header] = 0`, `in[b] = & out[preds]`) and
    //   verify every load reads only bytes guaranteed written on every path from `header`.
    const member_idx = try scratch.alloc(u32, blocks.len);
    defer scratch.free(member_idx);
    @memset(member_idx, NONE);
    for (members, 0..) |b, mi| member_idx[b] = @intCast(mi);
    const out_bits = try scratch.alloc([4]u64, members.len);
    defer scratch.free(out_bits);

    for (0..n) |slot_usize| {
        if (!candidate.get(slot_usize)) continue;
        const slot: Id = @intCast(slot_usize);
        if (def_blk[slot] < blocks.len and inside.get(def_blk[slot])) {
            loop_local.set(slot);
            continue;
        }
        if (!written_in_loop.get(slot)) continue;
        if (arg0_call_written.get(slot)) continue;
        const size: u64 = lhss[slot];
        out_bits[0] = @splat(0);
        for (1..members.len) |mi| out_bits[mi] = @splat(~@as(u64, 0));

        var converged = false;
        for (0..16) |_| {
            var changed = false;
            for (members[1..], 1..) |b, mi| {
                const preds = f.predsOf(b);
                if (preds.len == 0) {
                    out_bits[mi] = @splat(0);
                    continue;
                }
                var cur: [4]u64 = @splat(~@as(u64, 0));
                for (preds) |p| {
                    const pmi = member_idx[p];
                    if (pmi == NONE) {
                        cur = @splat(0);
                        break;
                    }
                    for (0..4) |w| cur[w] &= out_bits[pmi][w];
                }
                if (isFullSlotFillLoop(f, b, slot, size, origin_out)) {
                    markBytes(&cur, 0, size);
                } else {
                    const blk = blocks[b];
                    for (blk.inst_start + 1..blk.inst_end) |i| {
                        const op = ops[i];
                        const w = op.accessWidth();
                        if (w == 0 or !op.isStore()) continue;
                        const ptr = lhss[i];
                        if (ptr >= n or origin_out[ptr] != slot) continue;
                        if (const_off[ptr]) |bo| markBytes(&cur, @as(u64, bo) + auxs[i], w);
                    }
                }
                if (!std.mem.eql(u64, &cur, &out_bits[mi])) {
                    out_bits[mi] = cur;
                    changed = true;
                }
            }
            if (!changed) {
                converged = true;
                break;
            }
        }
        if (!converged) continue;

        var ok = true;
        for (members[1..]) |b| {
            const preds = f.predsOf(b);
            var cur: [4]u64 = if (preds.len == 0) @splat(0) else @splat(~@as(u64, 0));
            for (preds) |p| {
                const pmi = member_idx[p];
                if (pmi == NONE) {
                    cur = @splat(0);
                    break;
                }
                for (0..4) |w| cur[w] &= out_bits[pmi][w];
            }
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const op = ops[i];
                const w = op.accessWidth();
                if (w == 0) continue;
                const ptr = lhss[i];
                if (ptr >= n or origin_out[ptr] != slot) continue;
                if (op.isStore()) {
                    if (const_off[ptr]) |bo| markBytes(&cur, @as(u64, bo) + auxs[i], w);
                } else {
                    const bo = const_off[ptr] orelse {
                        if (!hasBytes(cur, 0, size)) {
                            ok = false;
                            break;
                        }
                        continue;
                    };
                    if (!hasBytes(cur, @as(u64, bo) + rhss[i], w)) {
                        ok = false;
                        break;
                    }
                }
            }
            if (!ok) break;
        }
        if (ok) loop_local.set(slot);
    }
    _ = entry_body;
}

/// Checks if a loop body `members` is observationally read-only (no external
/// memory mutations, syscalls, atomics, or non-local stores) and has no exits
/// outside `members` except `header -> exit` (and cold no-return panic subgraphs).
fn bodyIsReadOnly(f: *const F, tree: *const ssa.DomInfo, members: []const u32, inside: Bitset, header: u32, entry_body: u32, exit: u32, callees: ssa.CalleeFacts, scratch: A) !bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const auxs = f.insts.items(.aux);

    var needs_slots = false;
    for (members) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const op = ops[i];
            if (op.isStore() or op == .stack_alloc or op == .call) {
                needs_slots = true;
                break;
            }
        }
        if (needs_slots) break;
    }

    var origin: []Id = &.{};
    defer if (origin.len != 0) scratch.free(origin);
    var loop_local = if (needs_slots) try Bitset.init(scratch, f.insts.len) else Bitset{ .words = &.{}, .bit_len = 0 };
    defer if (needs_slots) loop_local.deinit(scratch);
    if (needs_slots) {
        origin = try scratch.alloc(Id, f.insts.len);
        try findLoopLocalSlots(f, tree, members, inside, header, entry_body, callees, scratch, origin, loop_local);
    }

    for (members) |b| {
        const blk = blocks[b];
        const term = f.terminator(b);
        for (term.edges()) |to| {
            if (to == NONE or inside.get(to)) continue;
            if (b == header and to == exit) continue;
            if (!isNoReturnExit(f, to, callees, inside)) return false;
        }
        for (blk.inst_start + 1..blk.inst_end) |i_usize| {
            const i: u32 = @intCast(i_usize);
            const op = ops[i];
            switch (op) {
                .block, .const_u64, .str_ptr, .fn_ptr, .global_addr, .nop, .copy, .phi, .select, .gep, .jump, .branch => {},
                .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => {},
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {},
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt, .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {},
                .load8, .load16, .load32, .load64, .load128, .memchr, .v128, .encoded => {},
                .stack_alloc => {
                    if (!needs_slots or !loop_local.get(i)) return false;
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    if (!needs_slots) return false;
                    const ptr = lhss[i];
                    if (ptr >= origin.len) return false;
                    const root = origin[ptr];
                    if (root == NONE or !loop_local.get(root)) return false;
                },
                .call => {
                    const target = auxs[i];
                    if (target >= callees.len) return false;
                    const ca = callees[target];
                    if (ca.noreturn_) continue;
                    if (ca.readonly and !f.insts.items(.ty)[i].isPair()) continue;
                    if (ca.writes_only_arg0) {
                        const cargs = f.callArgsOf(i);
                        if (needs_slots and cargs.len >= 1 and cargs[0] < origin.len) {
                            const root = origin[cargs[0]];
                            if (root != NONE and loop_local.get(root)) continue;
                        }
                    }
                    return false;
                },
                else => return false,
            }
        }
    }
    return true;
}

fn matchLoop(f: *const F, h: u32, tree: *const ssa.DomInfo, callees: ssa.CalleeFacts, scratch: A) !?Match {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    if (blocks[h].preds_len < 2 or blocks[h].preds_len > max_latches + 1) return null;
    const br = f.terminator(h);
    if (br.op != .branch or br.rhs == br.aux) return null;
    const guard_id = br.lhs;
    if (guard_id <= blocks[h].inst_start or guard_id >= blocks[h].inst_end) return null;
    const guard_inst = f.insts.get(guard_id);
    if (guard_inst.op != .cmp_ult) return null;
    const iv = guard_inst.lhs;
    const bound = guard_inst.rhs;
    const exit = br.aux;
    const p_iv = f.insts.get(iv);
    if (p_iv.op != .phi or p_iv.aux != h or p_iv.rhs != blocks[h].preds_len or p_iv.ty != .u64) return null;

    var pre: u32 = NONE;
    var init_val: Id = NONE;
    var next_val: Id = NONE;
    var latches: [max_latches]u32 = undefined;
    var latch_count: usize = 0;
    for (f.phiArgsOf(iv)) |inc| {
        if (tree.rpo_num[inc.block] == NONE) return null;
        if (!tree.dominates(h, inc.block)) {
            if (pre != NONE) return null;
            pre = inc.block;
            init_val = inc.value;
        } else {
            if (latch_count == max_latches) return null;
            if (next_val == NONE) {
                next_val = inc.value;
            } else if (next_val != inc.value) {
                return null;
            }
            latches[latch_count] = inc.block;
            latch_count += 1;
        }
    }
    if (pre == NONE or latch_count == 0 or next_val == NONE) return null;
    if ((literal(f, init_val) orelse return null) != 0) return null;
    // Verify iv increments by stride 1 (`iv + 1`).
    const step_inst = f.insts.get(next_val);
    if (step_inst.op != .add or step_inst.ty != .u64) return null;
    const step_other = if (step_inst.lhs == iv) step_inst.rhs else if (step_inst.rhs == iv) step_inst.lhs else return null;
    if ((literal(f, step_other) orelse return null) != 1) return null;

    if (f.terminator(pre).op != .jump or f.terminator(pre).aux != h) return null;
    if (blocks[exit].preds_len != 1) return null;
    if (ops[blocks[exit].inst_start + 1] == .phi) return null;

    // Collect natural loop blocks (all blocks dominated by h that can reach any latch).
    var inside = try Bitset.init(scratch, blocks.len);
    defer inside.deinit(scratch);
    const members_buf = try scratch.alloc(u32, blocks.len);
    defer scratch.free(members_buf);
    inside.set(h);
    members_buf[0] = h;
    var count: usize = 1;
    for (latches[0..latch_count]) |lat| {
        if (!inside.testAndSet(lat)) {
            members_buf[count] = lat;
            count += 1;
        }
    }
    var cursor: usize = 1;
    while (cursor < count) : (cursor += 1) {
        const cur = members_buf[cursor];
        for (f.predsOf(cur)) |p| {
            if (tree.rpo_num[p] == NONE or !tree.dominates(h, p)) return null;
            if (!inside.testAndSet(p)) {
                members_buf[count] = p;
                count += 1;
            }
        }
    }
    const members = members_buf[0..count];

    // Check that non-constant bound dominates h (is outside loop).
    if (literal(f, bound) == null) {
        for (members) |b| {
            const blk = blocks[b];
            if (bound >= blk.inst_start and bound < blk.inst_end) return null;
        }
    }

    // Check period of all uses of iv inside the loop.
    const period = loopPeriod(f, members, iv, .{ .guard = guard_id, .step = next_val }, 0) orelse return null;
    if (period == 0) return null;
    if (literal(f, bound)) |n_const| {
        if (n_const < 2 * period) return null;
    } else {
        if (period > max_dynamic_period) return null;
    }

    // Check all other phis in h are linear-additive u64 accumulators across every backedge.
    var taint = try Bitset.init(scratch, f.insts.len);
    defer taint.deinit(scratch);
    var accs: [4]AccInfo = undefined;
    var acc_count: usize = 0;
    var has_ovf_guard = false;
    const hblk = blocks[h];
    var pid = hblk.inst_start + 1;
    while (pid < hblk.inst_end and ops[pid] == .phi) : (pid += 1) {
        if (pid == iv) continue;
        const p = f.insts.get(pid);
        if (p.ty != .u64 or p.rhs != blocks[h].preds_len or acc_count == accs.len) return null;
        const args = f.phiArgsOf(pid);
        var acc_init: Id = NONE;
        var acc_init_idx: u32 = NONE;
        for (args, 0..) |inc, ai| {
            if (inc.block == pre) {
                acc_init = inc.value;
                acc_init_idx = p.lhs + @as(u32, @intCast(ai));
            } else {
                if (!isLinearAdditive(f, members, inside, callees, pid, inc.value, taint, &has_ovf_guard)) return null;
            }
        }
        if (acc_init == NONE) return null;
        accs[acc_count] = .{
            .phi = pid,
            .init = acc_init,
            .init_incoming_idx = acc_init_idx,
        };
        acc_count += 1;
    }
    if (acc_count == 0) return null;
    if (has_ovf_guard) {
        const nc = literal(f, bound) orelse return null;
        if (nc % period != 0) return null;
    }

    // Verify no loop-body instructions have external side effects.
    if (!try bodyIsReadOnly(f, tree, members, inside, h, br.rhs, exit, callees, scratch)) return null;

    // Only completed accumulators may cross the exit. Reuse the taint
    // storage to index loop definitions once rather than rescan each block.
    taint.clearAll();
    for (members) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |i| taint.set(i);
    }
    for (blocks, 0..) |blk, b| {
        if (inside.get(b)) continue;
        if (isNoReturnExit(f, @intCast(b), callees, inside)) continue;
        for (blk.inst_start + 1..blk.inst_end) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (!taint.get(use.value)) continue;
                const site = use.block orelse @as(u32, @intCast(b));
                if (tree.rpo_num[site] == NONE or !tree.dominates(exit, site)) return null;
                for (accs[0..acc_count]) |acc| {
                    if (use.value == acc.phi) break;
                } else return null;
            }
        }
    }

    return .{
        .header = h,
        .pre = pre,
        .latches = latches,
        .latch_count = latch_count,
        .exit = exit,
        .iv = iv,
        .guard = guard_id,
        .bound = bound,
        .period = period,
        .accs = accs,
        .acc_count = acc_count,
        .has_ovf_guard = has_ovf_guard,
    };
}

/// Puts `new` for `old` in what `exit` dominates, from the instruction `first` on: the code before it makes `new` from
/// `old`. A phi uses its input at the end of the predecessor.
fn rewriteOutsideUses(f: *F, tree: *const ssa.DomInfo, exit: u32, old: Id, new: Id, first: u32) void {
    if (old == new) return;
    for (tree.rpo_order) |b| {
        const info = f.blocks.items[b];
        const start = if (b == exit) @max(info.inst_start + 1, first) else info.inst_start + 1;
        const inside = tree.dominates(exit, b);
        for (start..info.inst_end) |i| {
            if (!inside and f.insts.items(.op)[i] != .phi) break;
            if (i == new) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value != old) continue;
                if (use.block) |from| if (tree.rpo_num[from] == NONE or !tree.dominates(exit, from)) continue;
                use.set(f, i, new);
            }
        }
    }
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    return runWithFacts(a, f, scratch, &.{});
}

fn isStrictlyPureOp(op: ssa.Op) bool {
    return switch (op) {
        .block, .const_u64, .str_ptr, .fn_ptr, .global_addr, .nop, .copy, .phi, .select, .gep, .jump, .branch => true,
        .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => true,
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => true,
        .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => true,
        else => false,
    };
}

/// Checks if a single-exit natural loop with header `h`, preheader `pre`, and
/// single latch `lat` is provably terminating via a unit-stride induction variable.
fn loopTerminates(f: *const F, h: u32, pre: u32, exit_blk: u32, exit_edge_is_true: bool, inside: Bitset) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const term = f.terminator(exit_blk);
    if (term.op != .branch) return false;
    const cond = f.insts.get(term.lhs);
    if (!cond.op.isCompare()) return false;

    const hblk = blocks[h];
    var pid = hblk.inst_start + 1;
    while (pid < hblk.inst_end and ops[pid] == .phi) : (pid += 1) {
        const p = f.insts.get(pid);
        if (p.ty != .u64 or p.rhs != 2) continue;
        var init_v: Id = NONE;
        var step_v: Id = NONE;
        for (f.phiArgsOf(pid)) |inc| {
            if (inc.block == pre) init_v = inc.value else step_v = inc.value;
        }
        if (init_v == NONE or step_v == NONE or step_v >= f.insts.len) continue;
        const st = f.insts.get(step_v);
        var dir: i2 = 0; // +1 for iv+1, -1 for iv-1
        if (st.op == .add and st.ty == .u64) {
            const other = if (st.lhs == pid) st.rhs else if (st.rhs == pid) st.lhs else continue;
            const k = literal(f, other) orelse continue;
            if (k == 1) dir = 1 else if (k == ~@as(u64, 0)) dir = -1 else continue;
        } else if (st.op == .sub and st.ty == .u64 and st.lhs == pid) {
            const k = literal(f, st.rhs) orelse continue;
            if (k == 1) dir = -1 else continue;
        } else continue;

        // Guard compares either `iv` (header-tested) or `step_v` (latch-tested) against a loop-invariant value.
        const tested = if (cond.lhs == pid or cond.rhs == pid) pid else if (cond.lhs == step_v or cond.rhs == step_v) step_v else continue;
        const other = if (cond.lhs == tested) cond.rhs else cond.lhs;
        const tested_on_lhs = cond.lhs == tested;
        // Loop-invariant bound check: either a literal or defined outside `inside`.
        if (literal(f, other) == null) {
            var in_loop = false;
            for (blocks, 0..) |blk, bi| {
                if (inside.get(bi) and other >= blk.inst_start and other < blk.inst_end) {
                    in_loop = true;
                    break;
                }
            }
            if (in_loop) continue;
        }

        // Normalize to "continues when predicate holds".
        const cont_on_true = !exit_edge_is_true;
        if (dir == -1) {
            // Decrementing u64 by 1 hits every value down to 0 in finite steps (< 2^64).
            if (literal(f, other)) |c| {
                if (c == 0) {
                    if (cont_on_true and cond.op == .cmp_ne) return true;
                    if (!cont_on_true and cond.op == .cmp_eq) return true;
                    if (cont_on_true and cond.op == .cmp_ult and !tested_on_lhs) return true; // 0 < iv
                    if (!cont_on_true and cond.op == .cmp_ule and tested_on_lhs) return true; // iv <= 0
                }
                if (cont_on_true and cond.op == .cmp_ne) return true;
                if (!cont_on_true and cond.op == .cmp_eq) return true;
            }
        } else if (dir == 1) {
            // Incrementing u64 by 1 hits any value in finite steps (< 2^64).
            if (cont_on_true and cond.op == .cmp_ult and tested_on_lhs) return true; // iv < bound
            if (!cont_on_true and cond.op == .cmp_ule and !tested_on_lhs) return true; // bound <= iv
            if (cont_on_true and cond.op == .cmp_ne) return true;
            if (!cont_on_true and cond.op == .cmp_eq) return true;
            if (cont_on_true and cond.op == .cmp_lt and tested_on_lhs) return true; // signed iv < bound
        }
    }
    return false;
}

/// Eliminates strictly pure, provably terminating natural loops whose values
/// are completely unused outside the loop (e.g., dead software u128 divisions).
fn elimDeadPureLoops(a: A, f: *F, scratch: A) !bool {
    const blocks = f.blocks.items;
    if (blocks.len < 2 or f.insts.len > 4096) return false;
    var tree = try ssa.computeDominators(scratch, f);
    defer tree.deinit(scratch);
    const ops = f.insts.items(.op);

    var inside = try Bitset.init(scratch, blocks.len);
    defer inside.deinit(scratch);
    const members_buf = try scratch.alloc(u32, blocks.len);
    defer scratch.free(members_buf);
    var defs = try Bitset.init(scratch, f.insts.len);
    defer defs.deinit(scratch);

    for (tree.rpo_order[1..]) |h| {
        if (blocks[h].preds_len != 2) continue;
        var pre: u32 = NONE;
        var latch: u32 = NONE;
        for (f.predsOf(h)) |p| {
            if (tree.rpo_num[p] == NONE) {
                pre = NONE;
                break;
            }
            if (tree.dominates(h, p)) {
                latch = p;
            } else {
                pre = p;
            }
        }
        if (pre == NONE or latch == NONE) continue;
        const pre_term = f.terminator(pre);
        if (pre_term.op != .jump and pre_term.op != .branch) continue;
        if (pre_term.op == .branch and pre_term.rhs == h and pre_term.aux == h) continue;

        // Collect natural loop blocks.
        inside.clearAll();
        inside.set(h);
        members_buf[0] = h;
        var count: usize = 1;
        if (!inside.testAndSet(latch)) {
            members_buf[count] = latch;
            count += 1;
        }
        var cursor: usize = 1;
        var natural = true;
        while (cursor < count) : (cursor += 1) {
            const cur = members_buf[cursor];
            for (f.predsOf(cur)) |p| {
                if (tree.rpo_num[p] == NONE or !tree.dominates(h, p)) {
                    natural = false;
                    break;
                }
                if (!inside.testAndSet(p)) {
                    members_buf[count] = p;
                    count += 1;
                }
            }
            if (!natural) break;
        }
        if (!natural) continue;
        const members = members_buf[0..count];

        // Find unique exit edge and verify every instruction in `members` is strictly pure.
        var exit_src: u32 = NONE;
        var exit_dst: u32 = NONE;
        var exit_is_true = false;
        var pure = true;
        for (members) |b| {
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end) |i| {
                if (!isStrictlyPureOp(ops[i])) {
                    pure = false;
                    break;
                }
            }
            if (!pure) break;
            const term = f.terminator(b);
            if (term.op == .branch) {
                const t_in = inside.get(term.rhs);
                const f_in = inside.get(term.aux);
                if (!t_in and !f_in) {
                    pure = false;
                    break;
                }
                if (!t_in or !f_in) {
                    if (exit_src != NONE) {
                        pure = false;
                        break;
                    }
                    exit_src = b;
                    exit_dst = if (!t_in) term.rhs else term.aux;
                    exit_is_true = !t_in;
                }
            } else if (term.op == .jump) {
                if (!inside.get(term.aux)) {
                    pure = false;
                    break;
                }
            } else {
                pure = false;
                break;
            }
        }
        if (!pure or exit_src == NONE or exit_dst == NONE) continue;
        if (exit_dst >= blocks.len or exit_dst == h) continue;

        // Require `exit_dst` to either have no phis or have only `exit_src` as predecessor.
        const exit_has_phi = blocks[exit_dst].inst_start + 1 < blocks[exit_dst].inst_end and ops[blocks[exit_dst].inst_start + 1] == .phi;
        if (exit_has_phi and blocks[exit_dst].preds_len != 1) continue;

        // Verify ZERO values defined inside `members` are used in any reachable block outside `members`.
        defs.clearAll();
        for (members) |b| {
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end) |i| defs.set(i);
        }
        var escaped = false;
        for (blocks, 0..) |blk, bi| {
            if (inside.get(bi) or tree.rpo_num[bi] == NONE) continue;
            for (blk.inst_start + 1..blk.inst_end) |i| {
                var inputs = f.operands(i);
                while (inputs.next()) |use| {
                    if (use.value < f.insts.len and defs.get(use.value)) {
                        escaped = true;
                        break;
                    }
                }
                if (escaped) break;
            }
            if (escaped) break;
        }
        if (escaped) continue;

        if (!loopTerminates(f, h, pre, exit_src, exit_is_true, inside)) continue;

        // Redirect `pre`'s edge from `h` directly to `exit_dst`.
        const pt_idx = blocks[pre].inst_end - 1;
        if (pre_term.op == .jump) {
            f.insts.items(.aux)[pt_idx] = exit_dst;
        } else {
            if (pre_term.rhs == h) f.insts.items(.rhs)[pt_idx] = exit_dst;
            if (pre_term.aux == h) f.insts.items(.aux)[pt_idx] = exit_dst;
        }
        if (exit_has_phi) {
            const eblk = blocks[exit_dst];
            var pid = eblk.inst_start + 1;
            while (pid < eblk.inst_end and ops[pid] == .phi) : (pid += 1) {
                const start = f.insts.items(.lhs)[pid];
                const len = f.insts.items(.rhs)[pid];
                for (f.phi_incomings.items[start..][0..len]) |*inc| {
                    if (inc.block == exit_src) inc.block = pre;
                }
            }
        }
        try cfg.rebuildPreds(a, f);
        _ = try cfg.simplify(a, f, scratch, null);
        return true;
    }
    return false;
}

pub fn runWithFacts(a: A, f: *F, scratch: A, callees: ssa.CalleeFacts) !bool {
    var eliminated = false;
    while (try elimDeadPureLoops(a, f, scratch)) eliminated = true;
    const blocks = f.blocks.items;
    if (blocks.len < 4 or f.insts.len > 4096) return eliminated;
    var tree = try ssa.computeDominators(scratch, f);
    defer tree.deinit(scratch);

    for (tree.rpo_order[1..]) |h| {
        const m = try matchLoop(f, h, &tree, callees, scratch) orelse continue;
        const n_const = literal(f, m.bound);
        const exact_divisible = if (n_const) |nc| (nc % m.period == 0) else false;

        var plan = Plan{ .a = scratch, .base = f.insts.len };
        defer plan.deinit();

        const pre_term = blocks[m.pre].inst_end - 1;
        const exit_first = blocks[m.exit].inst_start + 1;
        const original_exit = try plan.retain(exit_first);
        var acc_phis: [4]Plan.Handle = undefined;
        var final_vals: [4]Plan.Handle = undefined;
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            acc_phis[idx] = try plan.retain(acc.phi);
        }
        const zero = try plan.emit(Inst.makeConst(.u64, 0));

        if (exact_divisible and !m.has_ovf_guard) {
            const q_val = n_const.? / m.period;
            const p_const = try plan.emit(Inst.makeConst(.u64, m.period));
            try plan.stage(pre_term, .insert);

            // Rewrite guard bound to P and reset each acc's preheader init to 0.
            const q_const = try plan.emit(Inst.makeConst(.u64, q_val));
            for (m.accs[0..m.acc_count], 0..) |acc, idx| {
                const scaled = try plan.binary(.mul, acc.phi, q_const);
                final_vals[idx] = try plan.retain(try plan.binary(.add, acc.init, scaled));
            }
            try plan.stage(exit_first, .insert);

            const prepared = try plan.prepare(a, f);
            defer prepared.deinit();
            for (m.accs[0..m.acc_count]) |acc| {
                f.phi_incomings.items[acc.init_incoming_idx].value = zero;
            }
            f.insts.items(.rhs)[m.guard] = p_const;
            const results = prepared.apply();

            const exit_after = results.get(original_exit);
            for (0..m.acc_count) |idx| {
                rewriteOutsideUses(f, &tree, m.exit, results.get(acc_phis[idx]), results.get(final_vals[idx]), exit_after);
            }
            return true;
        }

        if (exact_divisible and m.has_ovf_guard) {
            // Run period 0 (`0..P-1`) from the true initial accumulator values. If `acc_init + q * (acc_P - acc_init)`
            // fits in u64 without overflow, no intermediate iteration in `P..N-1` can overflow either (monotonicity),
            // so jump straight to `exit`; otherwise resume the exact loop up to `N` to trigger the exact overflow panic.
            const q_val = n_const.? / m.period;
            const p_const = try plan.emit(Inst.makeConst(.u64, m.period));
            const q_h = try plan.retain(try plan.emit(Inst.makeConst(.u64, q_val)));
            const zero_h = try plan.retain(zero);
            const bound_h = try plan.retain(m.bound);
            try plan.stage(pre_term, .insert);

            const header_first_phi = blocks[m.header].inst_start + 1;
            const incomings_per_phi = 1 + m.latch_count + 1;
            const lim_start: u32 = @intCast(f.phi_incomings.items.len);
            const lim_phi_raw = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = lim_start, .rhs = @intCast(incomings_per_phi), .aux = m.header });
            const lim_h = try plan.retain(lim_phi_raw);
            try plan.stage(header_first_phi, .insert);

            const iv_h = try plan.retain(m.iv);
            const guard_h = try plan.retain(m.guard);
            var acc_init_h: [4]Plan.Handle = undefined;
            for (m.accs[0..m.acc_count], 0..) |acc, idx| acc_init_h[idx] = try plan.retain(acc.init);

            try f.phi_incomings.ensureUnusedCapacity(a, (2 + m.acc_count) * incomings_per_phi);
            const prepared = try plan.prepare(a, f);
            defer prepared.deinit();

            const check_blk: u32 = @intCast(f.blocks.items.len);
            const resume_blk: u32 = check_blk + 1;

            // Populate limit_phi incomings before apply() so Plan remaps their virtual values.
            f.phi_incomings.appendAssumeCapacity(.{ .block = m.pre, .value = p_const });
            for (m.latches[0..m.latch_count]) |lat| {
                f.phi_incomings.appendAssumeCapacity(.{ .block = lat, .value = lim_phi_raw });
            }
            f.phi_incomings.appendAssumeCapacity(.{ .block = resume_blk, .value = m.bound });
            f.insts.items(.rhs)[m.guard] = lim_phi_raw;
            const results = prepared.apply();

            const iv_id = results.get(iv_h);
            const lim_id = results.get(lim_h);
            const guard_id_new = results.get(guard_h);
            const bound_id = results.get(bound_h);
            const q_id = results.get(q_h);
            const zero_id = results.get(zero_h);

            // Append `resume_blk` incoming to `iv` and every `acc` phi in `header`.
            var acc_ids: [4]Id = undefined;
            var acc_inits: [4]Id = undefined;
            for (0..m.acc_count) |idx| {
                acc_ids[idx] = results.get(acc_phis[idx]);
                acc_inits[idx] = results.get(acc_init_h[idx]);
            }
            const header_phis_n = 1 + m.acc_count;
            var header_phis: [5]Id = undefined;
            header_phis[0] = iv_id;
            for (0..m.acc_count) |idx| header_phis[1 + idx] = acc_ids[idx];
            for (header_phis[0..header_phis_n]) |phi_id| {
                const old_start = f.insts.items(.lhs)[phi_id];
                const old_count = f.insts.items(.rhs)[phi_id];
                const new_start: u32 = @intCast(f.phi_incomings.items.len);
                try f.phi_incomings.ensureUnusedCapacity(a, old_count + 1);
                for (0..old_count) |k| {
                    f.phi_incomings.appendAssumeCapacity(f.phi_incomings.items[old_start + k]);
                }
                f.phi_incomings.appendAssumeCapacity(.{ .block = resume_blk, .value = phi_id });
                f.insts.items(.lhs)[phi_id] = new_start;
                f.insts.items(.rhs)[phi_id] = old_count + 1;
            }
            _ = guard_id_new;

            // Redirect header's exit branch edge to `check_blk`.
            const h_term_idx = f.blocks.items[m.header].inst_end - 1;
            f.insts.items(.aux)[h_term_idx] = check_blk;

            // Append `check_blk` and `resume_blk`.
            const loops = @import("loops.zig");
            var e: loops.Emitter = .{ .a = a, .f = f };
            const check_start = try e.beginBlock(check_blk);
            const done = try e.binop(.cmp_eq, .i1, lim_id, bound_id);
            var all_ok: Id = NONE;
            var exit_vals: [4]Id = undefined;
            for (0..m.acc_count) |idx| {
                const delta_p = try e.binop(.sub, .u64, acc_ids[idx], acc_inits[idx]);
                const prod = try e.binop(.mul, .u64, delta_p, q_id);
                const hi = try e.binop(.umulh, .u64, delta_p, q_id);
                const final_v = try e.binop(.add, .u64, acc_inits[idx], prod);
                const no_mul = try e.binop(.cmp_eq, .i1, hi, zero_id);
                const no_add = try e.binop(.cmp_ule, .i1, acc_inits[idx], final_v);
                const ok_i = try e.binop(.bit_and, .i1, no_mul, no_add);
                all_ok = if (idx == 0) ok_i else try e.binop(.bit_and, .i1, all_ok, ok_i);
                exit_vals[idx] = try e.select(done, acc_ids[idx], final_v);
            }
            const take_exit = try e.binop(.bit_or, .i1, done, all_ok);
            _ = try e.append(.{ .op = .branch, .ty = .void, .lhs = take_exit, .rhs = m.exit, .aux = resume_blk });
            try e.finishBlock(check_start);

            const resume_start = try e.beginBlock(resume_blk);
            _ = try e.append(.{ .op = .jump, .ty = .void, .aux = m.header });
            try e.finishBlock(resume_start);

            try cfg.rebuildPreds(a, f);
            var new_tree = try ssa.computeDominators(scratch, f);
            defer new_tree.deinit(scratch);
            for (0..m.acc_count) |idx| {
                rewriteOutsideUses(f, &new_tree, m.exit, acc_ids[idx], exit_vals[idx], 0);
            }
            return true;
        }

        // General case: dynamic N or non-divisible remainder r = N % P.
        const bound_val = if (n_const) |nc| try plan.emit(Inst.makeConst(.u64, nc)) else m.bound;
        const p_const = try plan.emit(Inst.makeConst(.u64, m.period));
        const lt_p = try plan.emit(.{ .op = .cmp_ult, .ty = .i1, .lhs = bound_val, .rhs = p_const });
        const limit = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = lt_p, .rhs = bound_val, .aux = p_const });
        const q = if (std.math.isPowerOfTwo(m.period))
            try plan.immediate(.lsr, bound_val, @ctz(m.period))
        else
            try plan.binary(.udiv, bound_val, p_const);
        const r = if (std.math.isPowerOfTwo(m.period))
            try plan.immediate(.bit_and, bound_val, m.period - 1)
        else
            try plan.binary(.urem, bound_val, p_const);
        try plan.stage(pre_term, .insert);

        // Insert rem_acc phis at header start and snapshot
        // `rem_next = select(iv == r, acc, rem_acc)` before the guard.
        const header_first_phi = blocks[m.header].inst_start + 1;
        const incomings_per_phi = 1 + m.latch_count;
        var rem_phis: [4]Id = undefined;
        var rem_phi_starts: [4]u32 = undefined;
        const old_phi_len = f.phi_incomings.items.len;
        for (0..m.acc_count) |idx| {
            const start: u32 = @intCast(old_phi_len + idx * incomings_per_phi);
            rem_phi_starts[idx] = start;
            rem_phis[idx] = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = start, .rhs = @intCast(incomings_per_phi), .aux = m.header });
        }
        try plan.stage(header_first_phi, .insert);

        const is_r = try plan.emit(.{ .op = .cmp_eq, .ty = .i1, .lhs = m.iv, .rhs = r });
        var rem_nexts: [4]Id = undefined;
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            rem_nexts[idx] = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = is_r, .rhs = acc.phi, .aux = rem_phis[idx] });
        }
        try plan.stage(m.guard, .insert);

        // At exit: final = acc_init + (q == 0 ? acc : q * acc + rem_acc).
        const q_is_zero = try plan.emit(.{ .op = .cmp_eq, .ty = .i1, .lhs = q, .rhs = zero });
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            const full_part = try plan.binary(.mul, q, acc.phi);
            const combined = try plan.binary(.add, full_part, rem_phis[idx]);
            const delta = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = q_is_zero, .rhs = acc.phi, .aux = combined });
            final_vals[idx] = try plan.retain(try plan.binary(.add, acc.init, delta));
        }
        try plan.stage(exit_first, .insert);

        try f.phi_incomings.ensureUnusedCapacity(a, m.acc_count * incomings_per_phi);
        const prepared = try plan.prepare(a, f);
        defer prepared.deinit();
        for (0..m.acc_count) |idx| {
            f.phi_incomings.appendAssumeCapacity(.{ .block = m.pre, .value = zero });
            for (m.latches[0..m.latch_count]) |lat| {
                f.phi_incomings.appendAssumeCapacity(.{ .block = lat, .value = rem_nexts[idx] });
            }
        }
        for (m.accs[0..m.acc_count]) |acc| {
            f.phi_incomings.items[acc.init_incoming_idx].value = zero;
        }
        f.insts.items(.rhs)[m.guard] = limit;
        const results = prepared.apply();

        const exit_after = results.get(original_exit);
        for (0..m.acc_count) |idx| {
            rewriteOutsideUses(f, &tree, m.exit, results.get(acc_phis[idx]), results.get(final_vals[idx]), exit_after);
        }
        return true;
    }
    return eliminated;
}

test "periodic collapses multi-block conditional sum with constant divisible bound" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "cond_periodic", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const add_blk = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(5));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(1024)), body, exit);
    b.switchToBlock(body);
    const c = try b.bitAnd(i, try b.constU64(7));
    try b.branch(try b.cmp(.cmp_ult, c, try b.constU64(4)), add_blk, latch);
    b.switchToBlock(add_blk);
    try b.writeVar(1, add_blk, try b.add(sum, c));
    try b.jump(latch);
    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    try t.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
    // The exit returns the scaled total, not the sum of a single period.
    try t.expect(f.terminator(exit).lhs > f.blocks.items[exit].inst_start);
    try t.expectEqual(ssa.Op.add, f.insts.get(f.terminator(exit).lhs).op);
    var found_bound: ?u64 = null;
    for (1..f.blocks.items.len) |h| {
        if (scev.analyze(&f, @intCast(h))) |l| found_bound = literal(&f, l.bound);
    }
    try t.expectEqual(@as(?u64, 8), found_bound);
}

test "periodic collapses dynamic bound with remainder snapshot" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "dyn_periodic", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const c = try b.bitAnd(i, try b.constU64(15));
    try b.writeVar(1, body, try b.add(sum, c));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    try t.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
    try t.expect(f.terminator(exit).lhs > f.blocks.items[exit].inst_start);
    const total = f.insts.get(f.terminator(exit).lhs);
    try t.expectEqual(ssa.Op.add, total.op);
    try t.expectEqual(ssa.Op.select, f.insts.get(total.rhs).op);
}

test "periodic derived values require all users to survive wrapping" {
    const a = std.testing.allocator;
    const Case = enum { shifted, product, remainder, extra_use };
    for ([_]Case{ .shifted, .product, .remainder, .extra_use }) |case| {
        var b = try ssa.SsaBuilder.init(a, "derived", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        const i = try b.param(0);
        const x = if (case == .shifted) try b.lsr(i, try b.constU64(3)) else try b.mul(i, try b.constU64(1 << 63));
        // (i * 2^63) % 3 alternates 0 and 2, so three steps cannot repeat.
        const low = if (case == .remainder) try b.urem(x, try b.constU64(3)) else try b.bitAnd(x, try b.constU64(7));
        try b.ret(if (case == .extra_use) try b.add(low, x) else low);
        var f = try b.finish();
        defer f.deinit(a);
        const expected: ?u64 = switch (case) {
            .shifted => 64,
            .product => 8,
            .remainder, .extra_use => null,
        };
        const input = std.mem.findScalar(ssa.Op, f.insts.items(.op), .param) orelse return error.MissingInput;
        try std.testing.expectEqual(expected, loopPeriod(&f, &.{entry}, @intCast(input), .{ .guard = NONE, .step = NONE }, 0));
    }
}

test "periodic rejects non-linear accumulator updates" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "nonlinear", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(1));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(1024)), body, exit);
    b.switchToBlock(body);
    try b.writeVar(1, body, try b.add(acc, acc)); // nonlinear doubling!
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(acc);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(!try run(a, &f, a));
}

test "periodic eliminates a dead pure counted loop and preserves one with an escaping sum" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |dead| {
        var b = try ssa.SsaBuilder.init(a, "dead_loop", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(1024)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.add(acc, try b.bitXor(i, x)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(if (dead) x else acc);
        var f = try b.finish();
        defer f.deinit(a);
        const changed = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(dead, changed);
        if (dead) {
            // The dead pure loop is bypassed, and what is left is one block.
            try t.expectEqual(@as(usize, 1), f.blocks.items.len);
            try t.expectEqual(ssa.Op.ret, f.terminator(0).op);
        }
    }
}
