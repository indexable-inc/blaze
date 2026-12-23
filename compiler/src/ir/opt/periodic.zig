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

/// Checks whether accumulator `acc` is strictly linear-additive inside `members`
/// (never read by branches, comparisons, memory, calls, or nonlinear ops, and never reset).
fn isLinearAdditive(f: *const F, members: []const u32, inside: Bitset, acc: Id, acc_next: Id, taint: Bitset) bool {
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
};

/// Checks if a loop body `members` is observationally read-only (no external
/// memory mutations, syscalls, atomics, or non-local stores) and has no exits
/// outside `members` except `header -> exit` (and `noreturn_` cold panic blocks).
fn bodyIsReadOnly(f: *const F, members: []const u32, inside: Bitset, header: u32, exit: u32, callees: ssa.CalleeFacts) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const auxs = f.insts.items(.aux);

    for (members) |b| {
        const blk = blocks[b];
        const term = f.terminator(b);
        for (term.edges()) |to| {
            if (to == NONE or inside.get(to)) continue;
            if (b == header and to == exit) continue;
            // Allow an edge to a cold noreturn/trap block (never returns to loop).
            if (!f.isColdBlock(to, callees) and f.terminator(to).op != .trap) return false;
        }
        for (blk.inst_start + 1..blk.inst_end) |i_usize| {
            const i: u32 = @intCast(i_usize);
            const op = ops[i];
            switch (op) {
                .block, .const_u64, .str_ptr, .fn_ptr, .global_addr, .nop, .copy, .phi, .select, .gep, .jump, .branch => {},
                .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => {},
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {},
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt, .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {},
                .load8, .load16, .load32, .load64, .memchr, .v128 => {},
                .call => {
                    const target = auxs[i];
                    if (target >= callees.len) return false;
                    const ca = callees[target];
                    if (ca.noreturn_) continue;
                    // Reject calls returning via sret/pair64 (writes caller memory).
                    if (f.insts.items(.ty)[i].isPair()) return false;
                    if (!ca.readonly) return false;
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
                if (!isLinearAdditive(f, members, inside, pid, inc.value, taint)) return null;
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

    // Verify no loop-body instructions have external side effects.
    if (!bodyIsReadOnly(f, members, inside, h, exit, callees)) return null;

    // Only completed accumulators may cross the exit. Reuse the taint
    // storage to index loop definitions once rather than rescan each block.
    taint.clearAll();
    for (members) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |i| taint.set(i);
    }
    for (blocks, 0..) |blk, b| {
        if (inside.get(b)) continue;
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

pub fn runWithFacts(a: A, f: *F, scratch: A, callees: ssa.CalleeFacts) !bool {
    const blocks = f.blocks.items;
    if (blocks.len < 4 or f.insts.len > 4096) return false;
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

        if (exact_divisible) {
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
    return false;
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
