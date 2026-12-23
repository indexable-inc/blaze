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
const dom = @import("dom.zig");
const cfg = @import("cfg.zig");
const scev = @import("scev.zig");
const Plan = @import("rewrite.zig");
const l1 = @import("../../l1_frontier.zig");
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

fn usesVal(f: *const F, i: u32, v: Id) bool {
    const op = f.insts.items(.op)[i];
    return switch (op.operands()) {
        .none => false,
        .lhs => f.insts.items(.lhs)[i] == v,
        .pair => f.insts.items(.lhs)[i] == v or f.insts.items(.rhs)[i] == v,
        .triple => f.insts.items(.lhs)[i] == v or f.insts.items(.rhs)[i] == v or (op == .select and f.insts.items(.aux)[i] == v),
        .arguments, .indirect => (op == .call_indirect and f.insts.items(.aux)[i] == v) or
            std.mem.findScalar(Id, f.callArgsOf(i), v) != null,
    };
}

/// Computes the period of a derived expression `val` of `iv` by checking all its users inside `members`.
fn derivedPeriod(f: *const F, members: []const u32, val: Id, scale_shift: u6) ?u64 {
    var period: u64 = 1;
    var any_use = false;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    for (members) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |uid_usize| {
            const uid: u32 = @intCast(uid_usize);
            if (!usesVal(f, uid, val)) continue;
            any_use = true;
            const u = f.insts.get(uid);
            const p: u64 = switch (u.op) {
                .bit_and => blk: {
                    const other = if (u.lhs == val) u.rhs else u.lhs;
                    const mask = literal(f, other) orelse return null;
                    const base_p = pow2MaskPeriod(mask) orelse return null;
                    const shifted: u128 = @as(u128, base_p) << scale_shift;
                    if (shifted > max_period) return null;
                    break :blk @intCast(shifted);
                },
                .urem => blk: {
                    if (u.lhs != val or scale_shift != 0) return null;
                    const d = literal(f, u.rhs) orelse return null;
                    if (d == 0 or d > max_period) return null;
                    break :blk d;
                },
                else => return null,
            };
            period = lcmBounded(period, p) orelse return null;
        }
        // Also reject if any phi in members directly consumes the unmasked derived value.
        var pid = blk.inst_start + 1;
        while (pid < blk.inst_end and ops[pid] == .phi) : (pid += 1) {
            for (f.phiArgsOf(pid)) |inc| {
                if (inc.value == val) return null;
            }
        }
    }
    return if (any_use) period else 1;
}

/// Verifies that every non-control use of `iv` in `members` is periodic and
/// returns the exact combined period `P = lcm(P_k)`.
fn loopPeriod(f: *const F, members: []const u32, iv: Id, guard: Id, step: Id) ?u64 {
    var period: u64 = 1;
    var any_use = false;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    for (members) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |uid_usize| {
            const uid: u32 = @intCast(uid_usize);
            if (uid == guard or uid == step) continue;
            if (!usesVal(f, uid, iv)) continue;
            any_use = true;
            const u = f.insts.get(uid);
            const p: u64 = switch (u.op) {
                .bit_and => blk: {
                    const other = if (u.lhs == iv) u.rhs else u.lhs;
                    const mask = literal(f, other) orelse return null;
                    break :blk pow2MaskPeriod(mask) orelse return null;
                },
                .urem => blk: {
                    if (u.lhs != iv) return null;
                    const d = literal(f, u.rhs) orelse return null;
                    if (d == 0 or d > max_period) return null;
                    break :blk d;
                },
                .lsr => blk: {
                    if (u.lhs != iv) return null;
                    const s = literal(f, u.rhs) orelse return null;
                    if (s >= 24) return null;
                    break :blk derivedPeriod(f, members, uid, @intCast(s)) orelse return null;
                },
                .mul => blk: {
                    const other = if (u.lhs == iv) u.rhs else u.lhs;
                    if (literal(f, other) == null) return null;
                    break :blk derivedPeriod(f, members, uid, 0) orelse return null;
                },
                else => return null,
            };
            period = lcmBounded(period, p) orelse return null;
        }
        var pid = blk.inst_start + 1;
        while (pid < blk.inst_end and ops[pid] == .phi) : (pid += 1) {
            for (f.phiArgsOf(pid)) |inc| {
                if (inc.value == iv) return null;
            }
        }
    }
    return if (any_use) period else 1;
}

/// Checks whether accumulator `acc` is strictly linear-additive inside `members`
/// (never read by branches, comparisons, memory, calls, or nonlinear ops, and never reset).
fn isLinearAdditive(f: *const F, members: []const u32, inside: l1.DenseBitset, acc: Id, acc_next: Id, taint: l1.DenseBitset) bool {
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
                const uses_t = switch (op.operands()) {
                    .none => false,
                    .lhs => taint.get(lhss[id]),
                    .pair => taint.get(lhss[id]) or taint.get(rhss[id]),
                    .triple => taint.get(lhss[id]) or taint.get(rhss[id]) or (op == .select and taint.get(auxs[id])),
                    .arguments, .indirect => blk: {
                        if (op == .call_indirect and taint.get(auxs[id])) break :blk true;
                        for (f.callArgsOf(id)) |arg| if (taint.get(arg)) break :blk true;
                        break :blk false;
                    },
                };
                if (!uses_t) continue;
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

const Match = struct {
    header: u32,
    pre: u32,
    latch: u32,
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
fn bodyIsReadOnly(f: *const F, members: []const u32, inside: l1.DenseBitset, header: u32, exit: u32, module: ?*const ssa.Module) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const auxs = f.insts.items(.aux);

    for (members) |b| {
        const blk = blocks[b];
        const term = f.terminator(b);
        for (cfg.edges(term)) |to| {
            if (to == NONE or inside.get(to)) continue;
            if (b == header and to == exit) continue;
            // Allow an edge to a cold noreturn/trap block (never returns to loop).
            if (!f.isColdBlock(to, module) and f.terminator(to).op != .trap) return false;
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
                    const mod = module orelse return false;
                    const target = auxs[i];
                    if (target >= mod.callee_attrs.len) return false;
                    const ca = mod.callee_attrs[target];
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

fn matchLoop(f: *const F, h: u32, tree: *const dom.DomInfo, module: ?*const ssa.Module, scratch: A) !?Match {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const l = scev.analyze(f, h) orelse return null;
    if (l.stride != 1 or l.predicate != .cmp_ult) return null;
    if ((literal(f, l.init) orelse return null) != 0) return null;
    if (tree.rpo_num[l.pre] == NONE or tree.dominates(h, l.pre)) return null;
    if (f.terminator(l.pre).op != .jump or f.terminator(l.pre).aux != h) return null;
    if (blocks[l.exit].preds_len != 1) return null;
    if (ops[blocks[l.exit].inst_start + 1] == .phi) return null;
    const guard = f.terminator(h).lhs;
    if (guard <= blocks[h].inst_start or guard >= blocks[h].inst_end) return null;

    // Collect natural loop blocks (all blocks dominated by h that can reach l.latch).
    var inside = try l1.DenseBitset.init(scratch, blocks.len);
    defer inside.deinit(scratch);
    const members_buf = try scratch.alloc(u32, blocks.len);
    defer scratch.free(members_buf);
    inside.set(h);
    members_buf[0] = h;
    var count: usize = 1;
    if (!inside.testAndSet(l.latch)) {
        members_buf[count] = l.latch;
        count += 1;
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
    if (literal(f, l.bound) == null) {
        for (members) |b| {
            const blk = blocks[b];
            if (l.bound >= blk.inst_start and l.bound < blk.inst_end) return null;
        }
    }

    // Check iv is not used outside members.
    for (blocks, 0..) |blk, b| {
        if (inside.get(b)) continue;
        for (blk.inst_start + 1..blk.inst_end) |i| {
            if (usesVal(f, @intCast(i), l.iv)) return null;
        }
        var pid = blk.inst_start + 1;
        while (pid < blk.inst_end and ops[pid] == .phi) : (pid += 1) {
            for (f.phiArgsOf(pid)) |inc| if (inc.value == l.iv) return null;
        }
    }

    // Check period of all uses of iv inside the loop.
    const period = loopPeriod(f, members, l.iv, guard, l.next) orelse return null;
    if (period == 0) return null;
    if (literal(f, l.bound)) |n_const| {
        if (n_const < 2 * period) return null;
    } else {
        if (period > max_dynamic_period) return null;
    }

    // Check all other phis in h are linear-additive u64 accumulators.
    var taint = try l1.DenseBitset.init(scratch, f.insts.len);
    defer taint.deinit(scratch);
    var accs: [4]AccInfo = undefined;
    var acc_count: usize = 0;
    const hblk = blocks[h];
    var pid = hblk.inst_start + 1;
    while (pid < hblk.inst_end and ops[pid] == .phi) : (pid += 1) {
        if (pid == l.iv) continue;
        const p = f.insts.get(pid);
        if (p.ty != .u64 or p.rhs != 2 or acc_count == accs.len) return null;
        const args = f.phiArgsOf(pid);
        const back_i: usize = @intFromBool(args[0].block != l.latch);
        if (args[back_i].block != l.latch or args[1 - back_i].block != l.pre) return null;
        if (!isLinearAdditive(f, members, inside, pid, args[back_i].value, taint)) return null;
        accs[acc_count] = .{
            .phi = pid,
            .init = args[1 - back_i].value,
            .init_incoming_idx = p.lhs + @as(u32, @intCast(1 - back_i)),
        };
        acc_count += 1;
    }
    if (acc_count == 0) return null;

    // Verify no loop-body instructions have external side effects.
    if (!bodyIsReadOnly(f, members, inside, h, l.exit, module)) return null;

    // Verify no loop-defined value is used outside members unless it is an acc.phi
    // used strictly in blocks dominated by l.exit.
    for (blocks, 0..) |blk, b| {
        if (inside.get(b)) continue;
        const dom_by_exit = tree.rpo_num[b] != NONE and tree.dominates(l.exit, @intCast(b));
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const op = ops[i];
            const check_id = struct {
                fn ok(v: Id, f_in: *const F, mems: []const u32, acc_list: []const AccInfo, allow_acc: bool) bool {
                    for (acc_list) |ai| if (v == ai.phi) return allow_acc;
                    for (mems) |mb| {
                        const mblk = f_in.blocks.items[mb];
                        if (v >= mblk.inst_start and v < mblk.inst_end) return false;
                    }
                    return true;
                }
            }.ok;
            switch (op.operands()) {
                .none => {},
                .lhs => if (!check_id(f.insts.items(.lhs)[i], f, members, accs[0..acc_count], dom_by_exit)) return null,
                .pair => if (!check_id(f.insts.items(.lhs)[i], f, members, accs[0..acc_count], dom_by_exit) or
                    !check_id(f.insts.items(.rhs)[i], f, members, accs[0..acc_count], dom_by_exit)) return null,
                .triple => if (!check_id(f.insts.items(.lhs)[i], f, members, accs[0..acc_count], dom_by_exit) or
                    !check_id(f.insts.items(.rhs)[i], f, members, accs[0..acc_count], dom_by_exit) or
                    (op == .select and !check_id(f.insts.items(.aux)[i], f, members, accs[0..acc_count], dom_by_exit))) return null,
                .arguments, .indirect => {
                    if (op == .call_indirect and !check_id(f.insts.items(.aux)[i], f, members, accs[0..acc_count], dom_by_exit)) return null;
                    for (f.callArgsOf(i)) |arg| if (!check_id(arg, f, members, accs[0..acc_count], dom_by_exit)) return null;
                },
            }
        }
        var pid2 = blk.inst_start + 1;
        while (pid2 < blk.inst_end and ops[pid2] == .phi) : (pid2 += 1) {
            for (f.phiArgsOf(pid2)) |inc| {
                const inc_dom = tree.rpo_num[inc.block] != NONE and tree.dominates(l.exit, inc.block);
                var is_acc = false;
                for (accs[0..acc_count]) |ai| if (inc.value == ai.phi) {
                    is_acc = true;
                };
                if (is_acc) {
                    if (!inc_dom) return null;
                } else {
                    for (members) |mb| {
                        const mblk = blocks[mb];
                        if (inc.value >= mblk.inst_start and inc.value < mblk.inst_end) return null;
                    }
                }
            }
        }
    }

    return .{
        .header = h,
        .pre = l.pre,
        .latch = l.latch,
        .exit = l.exit,
        .iv = l.iv,
        .guard = guard,
        .bound = l.bound,
        .period = period,
        .accs = accs,
        .acc_count = acc_count,
    };
}

fn rewriteOutsideUses(f: *F, tree: *const dom.DomInfo, exit: u32, old_v: Id, new_v: Id, skip_until: u32) void {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    for (blocks, 0..) |blk, b| {
        if (tree.rpo_num[b] == NONE or !tree.dominates(exit, @intCast(b))) continue;
        const start = if (b == exit) skip_until else blk.inst_start + 1;
        for (start..blk.inst_end) |i| {
            const op = ops[i];
            switch (op.operands()) {
                .none => {},
                .lhs => if (f.insts.items(.lhs)[i] == old_v) {
                    f.insts.items(.lhs)[i] = new_v;
                },
                .pair => {
                    if (f.insts.items(.lhs)[i] == old_v) f.insts.items(.lhs)[i] = new_v;
                    if (f.insts.items(.rhs)[i] == old_v) f.insts.items(.rhs)[i] = new_v;
                },
                .triple => {
                    if (f.insts.items(.lhs)[i] == old_v) f.insts.items(.lhs)[i] = new_v;
                    if (f.insts.items(.rhs)[i] == old_v) f.insts.items(.rhs)[i] = new_v;
                    if (op == .select and f.insts.items(.aux)[i] == old_v) f.insts.items(.aux)[i] = new_v;
                },
                .arguments, .indirect => {
                    if (op == .call_indirect and f.insts.items(.aux)[i] == old_v) f.insts.items(.aux)[i] = new_v;
                    const s = f.insts.items(.lhs)[i];
                    const c = f.insts.items(.rhs)[i];
                    for (f.call_args.items[s .. s + c]) |*arg| if (arg.* == old_v) {
                        arg.* = new_v;
                    };
                },
            }
        }
    }
    for (f.phi_incomings.items) |*inc| {
        if (inc.value == old_v and tree.rpo_num[inc.block] != NONE and tree.dominates(exit, inc.block)) {
            inc.value = new_v;
        }
    }
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    return runWithModule(a, f, scratch, null);
}

pub fn runWithModule(a: A, f: *F, scratch: A, module: ?*const ssa.Module) !bool {
    const blocks = f.blocks.items;
    if (blocks.len < 4 or f.insts.len > 4096) return false;
    var tree = try dom.computeDominators(scratch, f);
    defer tree.deinit(scratch);

    for (tree.rpo_order[1..]) |h| {
        const m = try matchLoop(f, h, &tree, module, scratch) orelse continue;
        const n_const = literal(f, m.bound);
        const exact_divisible = if (n_const) |nc| (nc % m.period == 0) else false;

        var plan = Plan{ .a = scratch, .base = f.insts.len };
        defer plan.deinit();

        const pre_term = blocks[m.pre].inst_end - 1;
        const exit_first = blocks[m.exit].inst_start + 1;
        var acc_phi_offs: [4]u32 = undefined;
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            acc_phi_offs[idx] = acc.phi - blocks[m.header].inst_start;
        }
        const zero = try plan.emit(Inst.makeConst(.u64, 0));

        if (exact_divisible) {
            const q_val = n_const.? / m.period;
            const p_const = try plan.emit(Inst.makeConst(.u64, m.period));
            try plan.stage(pre_term, .insert);

            // Rewrite guard bound to P and reset each acc's preheader init to 0.
            const exit_code_start = plan.code.items.len;
            var final_vals: [4]Id = undefined;
            const q_const = try plan.emit(Inst.makeConst(.u64, q_val));
            for (m.accs[0..m.acc_count], 0..) |acc, idx| {
                const scaled = try plan.binary(.mul, acc.phi, q_const);
                final_vals[idx] = try plan.binary(.add, acc.init, scaled);
            }
            const exit_added: u32 = @intCast(plan.code.items.len - exit_code_start);
            try plan.stage(exit_first, .insert);

            try plan.prepare(a, f);
            for (m.accs[0..m.acc_count]) |acc| {
                f.phi_incomings.items[acc.init_incoming_idx].value = zero;
            }
            f.insts.items(.rhs)[m.guard] = p_const;
            plan.apply(f);

            const exit_after = f.blocks.items[m.exit].inst_start + 1 + exit_added;
            const h_start = f.blocks.items[m.header].inst_start;
            for (0..m.acc_count) |idx| {
                rewriteOutsideUses(f, &tree, m.exit, h_start + acc_phi_offs[idx], plan.map[final_vals[idx]], exit_after);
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
        var rem_phis: [4]Id = undefined;
        var rem_phi_starts: [4]u32 = undefined;
        const old_phi_len = f.phi_incomings.items.len;
        for (0..m.acc_count) |idx| {
            const start: u32 = @intCast(old_phi_len + idx * 2);
            rem_phi_starts[idx] = start;
            rem_phis[idx] = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = start, .rhs = 2, .aux = m.header });
        }
        try plan.stage(header_first_phi, .insert);

        const is_r = try plan.emit(.{ .op = .cmp_eq, .ty = .i1, .lhs = m.iv, .rhs = r });
        var rem_nexts: [4]Id = undefined;
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            rem_nexts[idx] = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = is_r, .rhs = acc.phi, .aux = rem_phis[idx] });
        }
        try plan.stage(m.guard, .insert);

        // At exit: final = acc_init + (q == 0 ? acc : q * acc + rem_acc).
        const exit_code_start = plan.code.items.len;
        const q_is_zero = try plan.emit(.{ .op = .cmp_eq, .ty = .i1, .lhs = q, .rhs = zero });
        var final_vals: [4]Id = undefined;
        for (m.accs[0..m.acc_count], 0..) |acc, idx| {
            const full_part = try plan.binary(.mul, q, acc.phi);
            const combined = try plan.binary(.add, full_part, rem_phis[idx]);
            const delta = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = q_is_zero, .rhs = acc.phi, .aux = combined });
            final_vals[idx] = try plan.binary(.add, acc.init, delta);
        }
        const exit_added: u32 = @intCast(plan.code.items.len - exit_code_start);
        try plan.stage(exit_first, .insert);

        try f.phi_incomings.ensureUnusedCapacity(a, m.acc_count * 2);
        try plan.prepare(a, f);
        for (0..m.acc_count) |idx| {
            f.phi_incomings.appendAssumeCapacity(.{ .block = m.pre, .value = zero });
            f.phi_incomings.appendAssumeCapacity(.{ .block = m.latch, .value = rem_nexts[idx] });
        }
        for (m.accs[0..m.acc_count]) |acc| {
            f.phi_incomings.items[acc.init_incoming_idx].value = zero;
        }
        f.insts.items(.rhs)[m.guard] = limit;
        plan.apply(f);

        const exit_after = f.blocks.items[m.exit].inst_start + 1 + exit_added;
        const h_start = f.blocks.items[m.header].inst_start;
        for (0..m.acc_count) |idx| {
            rewriteOutsideUses(f, &tree, m.exit, h_start + acc_phi_offs[idx] + @as(u32, @intCast(m.acc_count)), plan.map[final_vals[idx]], exit_after);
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
    try @import("validate.zig").validateFunc(a, &f, null);
    try t.expect(try run(a, &f, a));
    try @import("validate.zig").validateFunc(a, &f, null);
    // Bound must now be 8 (period) instead of 1024!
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
    try @import("validate.zig").validateFunc(a, &f, null);
    try t.expect(try run(a, &f, a));
    try @import("validate.zig").validateFunc(a, &f, null);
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
