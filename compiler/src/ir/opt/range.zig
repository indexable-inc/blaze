//! Dominator-scoped branch-correlated simplification and sound unsigned
//! interval / known-bits analysis. Canonicalizes iterator loops (`Range::next`),
//! proves overflow/bounds/mask checks redundant, and reduces narrow divisions.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const scev = @import("scev.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

pub const Fact = struct {
    umin: u64 = 0,
    umax: u64 = std.math.maxInt(u64),
    /// Bits provably 0.
    zeros: u64 = 0,
    /// Bits provably 1.
    ones: u64 = 0,

    pub const top: Fact = .{};

    pub fn exact(c: u64) Fact {
        return .{ .umin = c, .umax = c, .zeros = ~c, .ones = c };
    }

    pub fn tighten(self: *Fact) void {
        if (self.umax < self.umin) {
            self.* = .top;
            return;
        }
        const high_mask: u64 = if (self.umax == 0) 0 else @as(u64, std.math.maxInt(u64)) >> @intCast(@clz(self.umax));
        self.zeros |= ~high_mask;
        if ((self.zeros & self.ones) != 0) {
            self.* = .top;
            return;
        }
        self.umax = @min(self.umax, ~self.zeros);
        self.umin = @max(self.umin, self.ones);
        if (self.umin == self.umax) {
            self.ones = self.umin;
            self.zeros = ~self.umin;
        }
    }

    pub fn join(a: Fact, b: Fact) Fact {
        var r = Fact{
            .umin = @min(a.umin, b.umin),
            .umax = @max(a.umax, b.umax),
            .zeros = a.zeros & b.zeros,
            .ones = a.ones & b.ones,
        };
        r.tighten();
        return r;
    }

    pub fn eql(a: Fact, b: Fact) bool {
        return a.umin == b.umin and a.umax == b.umax and a.zeros == b.zeros and a.ones == b.ones;
    }
};

fn isBoolVal(f: *const F, id: Id) bool {
    if (id >= f.insts.len) return false;
    const x = f.insts.get(id);
    if (x.ty == .i1) return true;
    return switch (x.op) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .adds_c, .subs_b => true,
        .bit_and => (f.insts.items(.op)[x.rhs] == .const_u64 and f.constValueAt(x.rhs) == 1) or
            (f.insts.items(.op)[x.lhs] == .const_u64 and f.constValueAt(x.lhs) == 1),
        else => false,
    };
}

/// Checks whether a comparison `cmp` is implied (true) or contradicted (false)
/// by knowing `cond == truth`.
fn impliedCmp(f: *const F, cond: Id, truth: bool, cmp: Id) ?u64 {
    if (cmp == cond) return @intFromBool(truth);
    const c = f.insts.get(cond);
    const q = f.insts.get(cmp);
    const same = (c.lhs == q.lhs and c.rhs == q.rhs);
    const swap = (c.lhs == q.rhs and c.rhs == q.lhs);
    if (!same and !swap) return null;
    // Normalize q onto (c.lhs, c.rhs).
    const qop: Op = if (same) q.op else switch (q.op) {
        .cmp_eq => .cmp_eq,
        .cmp_ne => .cmp_ne,
        .cmp_ult => .cmp_ule, // b < a  <=> !(a <= b); handled below via invert
        .cmp_ule => .cmp_ult, // b <= a <=> !(a < b)
        .cmp_lt => .cmp_le,
        .cmp_le => .cmp_lt,
        else => return null,
    };
    const flip = swap and (q.op == .cmp_ult or q.op == .cmp_ule or q.op == .cmp_lt or q.op == .cmp_le);
    const ans: ?bool = switch (c.op) {
        .cmp_ult => if (truth) switch (qop) { // a < b
            .cmp_ult, .cmp_ule, .cmp_ne => true,
            .cmp_eq => false,
            else => null,
        } else switch (qop) { // a >= b
            .cmp_ult => false,
            else => null,
        },
        .cmp_ule => if (truth) switch (qop) { // a <= b
            .cmp_ule => true,
            else => null,
        } else switch (qop) { // a > b
            .cmp_ult, .cmp_ule, .cmp_eq => false,
            .cmp_ne => true,
            else => null,
        },
        .cmp_eq => if (truth) switch (qop) { // a == b
            .cmp_eq, .cmp_ule, .cmp_le => true,
            .cmp_ne, .cmp_ult, .cmp_lt => false,
            else => null,
        } else switch (qop) { // a != b
            .cmp_eq => false,
            .cmp_ne => true,
            else => null,
        },
        .cmp_ne => if (truth) switch (qop) { // a != b
            .cmp_ne => true,
            .cmp_eq => false,
            else => null,
        } else switch (qop) { // a == b
            .cmp_eq, .cmp_ule, .cmp_le => true,
            .cmp_ne, .cmp_ult, .cmp_lt => false,
            else => null,
        },
        .cmp_lt => if (truth) switch (qop) {
            .cmp_lt, .cmp_le, .cmp_ne => true,
            .cmp_eq => false,
            else => null,
        } else switch (qop) {
            .cmp_lt => false,
            else => null,
        },
        .cmp_le => if (truth) switch (qop) {
            .cmp_le => true,
            else => null,
        } else switch (qop) {
            .cmp_lt, .cmp_le, .cmp_eq => false,
            .cmp_ne => true,
            else => null,
        },
        else => null,
    };
    const r = ans orelse return null;
    return @intFromBool(if (flip) !r else r);
}

fn replaceInInst(f: *F, inst_id: u32, old_v: Id, new_v: Id) bool {
    const op = f.insts.items(.op)[inst_id];
    var changed = false;
    switch (op.operands()) {
        .none => {},
        .lhs => if (f.insts.items(.lhs)[inst_id] == old_v) {
            f.insts.items(.lhs)[inst_id] = new_v;
            changed = true;
        },
        .pair => {
            if (f.insts.items(.lhs)[inst_id] == old_v) {
                f.insts.items(.lhs)[inst_id] = new_v;
                changed = true;
            }
            if (f.insts.items(.rhs)[inst_id] == old_v) {
                f.insts.items(.rhs)[inst_id] = new_v;
                changed = true;
            }
        },
        .triple => {
            if (f.insts.items(.lhs)[inst_id] == old_v) {
                f.insts.items(.lhs)[inst_id] = new_v;
                changed = true;
            }
            if (f.insts.items(.rhs)[inst_id] == old_v) {
                f.insts.items(.rhs)[inst_id] = new_v;
                changed = true;
            }
            if (op == .select and f.insts.items(.aux)[inst_id] == old_v) {
                f.insts.items(.aux)[inst_id] = new_v;
                changed = true;
            }
        },
        .arguments, .indirect => {
            if (op == .call_indirect and f.insts.items(.aux)[inst_id] == old_v) {
                f.insts.items(.aux)[inst_id] = new_v;
                changed = true;
            }
            const start = f.insts.items(.lhs)[inst_id];
            const argc = f.insts.items(.rhs)[inst_id];
            for (f.call_args.items[start .. start + argc]) |*arg| {
                if (arg.* == old_v) {
                    arg.* = new_v;
                    changed = true;
                }
            }
        },
    }
    return changed;
}

fn firstNonPhi(f: *const F, block: u32) u32 {
    const blk = f.blocks.items[block];
    var i = blk.inst_start + 1;
    while (i + 1 < blk.inst_end and f.insts.items(.op)[i] == .phi) : (i += 1) {}
    return i;
}

/// Phase 1: Dominated branch-correlated substitution.
/// Eliminates `select(cond, a, b)` and `add(x, cond)` along unique-predecessor
/// branch edges (e.g., `Range::next` loop headers) and folds implied comparisons.
fn correlate(a: A, f: *F, scratch: A) !bool {
    const blocks = f.blocks.items;
    if (blocks.len < 2 or f.insts.len > 16384) return false;
    var tree = try dom.computeDominators(scratch, f);
    defer tree.deinit(scratch);

    var changed = false;
    var plan = Plan{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();

    // Track pending `add(x, cond)` -> `add(x, 1)` specializations staged in T.
    const AddSpec = struct { orig: Id, target_block: u32, new_val: Id };
    var add_specs: std.ArrayList(AddSpec) = .empty;
    defer add_specs.deinit(scratch);

    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    const tys = f.insts.items(.ty);

    // Pre-collect selects and `add(x, cond)` defined in each branch block B.
    for (tree.rpo_order) |b| {
        const blk = blocks[b];
        const term_id = blk.inst_end - 1;
        if (ops[term_id] != .branch) continue;
        const cond = lhss[term_id];
        const t_blk = rhss[term_id];
        const f_blk = auxs[term_id];
        if (t_blk == f_blk or t_blk >= blocks.len or f_blk >= blocks.len) continue;
        if (!isBoolVal(f, cond)) continue;

        const t_dom = blocks[t_blk].preds_len == 1 and tree.rpo_num[t_blk] != NONE;
        const f_dom = blocks[f_blk].preds_len == 1 and tree.rpo_num[f_blk] != NONE;
        if (!t_dom and !f_dom) continue;

        // Scan instructions in B that depend on `cond` (`select(cond, x, y)` or `add(x, cond)`).
        for (blk.inst_start + 1..term_id) |id_usize| {
            const id: u32 = @intCast(id_usize);
            const op = ops[id];
            if (op == .select and lhss[id] == cond) {
                const tv = rhss[id];
                const fv = auxs[id];
                if (t_dom and tys[tv] == tys[id]) {
                    if (rewriteDominatedUses(f, &tree, t_blk, id, tv)) changed = true;
                }
                if (f_dom and tys[fv] == tys[id]) {
                    if (rewriteDominatedUses(f, &tree, f_blk, id, fv)) changed = true;
                }
            } else if (op == .add and tys[id] == .u64 and (lhss[id] == cond or rhss[id] == cond)) {
                const other = if (lhss[id] == cond) rhss[id] else lhss[id];
                if (tys[other] != .u64) continue;
                if (f_dom) {
                    if (rewriteDominatedUses(f, &tree, f_blk, id, other)) changed = true;
                }
                if (t_dom and hasDominatedUse(f, &tree, t_blk, id)) {
                    const insert_at = firstNonPhi(f, t_blk);
                    const one = try plan.emit(ssa.Inst.makeConst(.u64, 1));
                    const inc = try plan.binary(.add, other, one);
                    try plan.stage(insert_at, .insert);
                    try add_specs.append(scratch, .{ .orig = id, .target_block = t_blk, .new_val = inc });
                }
            }
        }

        // Fold comparisons dominated by T or F that are directly implied by `cond`.
        for ([_]struct { edge: u32, ok: bool, truth: bool }{
            .{ .edge = t_blk, .ok = t_dom, .truth = true },
            .{ .edge = f_blk, .ok = f_dom, .truth = false },
        }) |arm| {
            if (!arm.ok) continue;
            for (tree.rpo_order) |ub| {
                if (!tree.dominates(arm.edge, ub)) continue;
                const ublk = blocks[ub];
                for (ublk.inst_start + 1..ublk.inst_end) |uid_usize| {
                    const uid: u32 = @intCast(uid_usize);
                    switch (ops[uid]) {
                        .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le => {
                            if (impliedCmp(f, cond, arm.truth, uid)) |val| {
                                f.insts.set(uid, ssa.Inst.makeConst(tys[uid], val));
                                changed = true;
                            }
                        },
                        else => {},
                    }
                }
            }
        }
    }

    if (add_specs.items.len != 0) {
        try plan.prepare(a, f);
        plan.apply(f);
        // Remap target blocks' dominated uses to the newly materialized `add(x, 1)`.
        for (add_specs.items) |sp| {
            const orig_mapped = plan.map[sp.orig];
            const new_mapped = plan.map[sp.new_val];
            if (rewriteDominatedUses(f, &tree, sp.target_block, orig_mapped, new_mapped)) changed = true;
        }
    }
    return changed;
}

fn hasDominatedUse(f: *const F, tree: *const dom.DomInfo, root: u32, target: Id) bool {
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    for (tree.rpo_order) |b| {
        const blk = blocks[b];
        if (tree.dominates(root, b)) {
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const op = ops[i];
                switch (op.operands()) {
                    .none => {},
                    .lhs => if (lhss[i] == target) return true,
                    .pair => if (lhss[i] == target or rhss[i] == target) return true,
                    .triple => if (lhss[i] == target or rhss[i] == target or (op == .select and auxs[i] == target)) return true,
                    .arguments, .indirect => {
                        if (op == .call_indirect and auxs[i] == target) return true;
                        for (f.callArgsOf(i)) |arg| if (arg == target) return true;
                    },
                }
            }
        }
        // Check phi incomings coming from any block dominated by root.
        var i = blk.inst_start + 1;
        while (i < blk.inst_end and ops[i] == .phi) : (i += 1) {
            for (f.phiArgsOf(i)) |inc| {
                if (inc.value == target and tree.rpo_num[inc.block] != NONE and tree.dominates(root, inc.block)) return true;
            }
        }
    }
    return false;
}

fn rewriteDominatedUses(f: *F, tree: *const dom.DomInfo, root: u32, old_v: Id, new_v: Id) bool {
    if (old_v == new_v) return false;
    var changed = false;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    for (tree.rpo_order) |b| {
        const blk = blocks[b];
        if (tree.dominates(root, b)) {
            for (blk.inst_start + 1..blk.inst_end) |i| {
                if (i == new_v) continue;
                if (replaceInInst(f, @intCast(i), old_v, new_v)) changed = true;
            }
        }
        var i = blk.inst_start + 1;
        while (i < blk.inst_end and ops[i] == .phi) : (i += 1) {
            const pstart = f.insts.items(.lhs)[i];
            const pcount = f.insts.items(.rhs)[i];
            for (f.phi_incomings.items[pstart .. pstart + pcount]) |*inc| {
                if (inc.value == old_v and tree.rpo_num[inc.block] != NONE and tree.dominates(root, inc.block)) {
                    inc.value = new_v;
                    changed = true;
                }
            }
        }
    }
    return changed;
}

/// Computes the maximum unsigned increment added to `acc` in one loop iteration
/// along `val` (tracing through `add(acc, term)`, `select`, and `phi` merges).
/// Returns null if `val` does not represent a monotonic additive update of `acc`.
fn accStepMax(f: *const F, facts: []const Fact, acc: Id, val: Id, depth: u8) ?u64 {
    if (val == acc) return 0;
    if (depth == 0 or val >= f.insts.len) return null;
    const x = f.insts.get(val);
    switch (x.op) {
        .copy => return accStepMax(f, facts, acc, x.lhs, depth - 1),
        .add => {
            if (x.ty != .u64) return null;
            if (x.lhs == acc) return facts[x.rhs].umax;
            if (x.rhs == acc) return facts[x.lhs].umax;
            // Chained additions: (acc + t1) + t2.
            if (accStepMax(f, facts, acc, x.lhs, depth - 1)) |m1| {
                const m2 = facts[x.rhs].umax;
                return std.math.add(u64, m1, m2) catch null;
            }
            if (accStepMax(f, facts, acc, x.rhs, depth - 1)) |m1| {
                const m2 = facts[x.lhs].umax;
                return std.math.add(u64, m1, m2) catch null;
            }
            return null;
        },
        .select => {
            if (x.ty != .u64) return null;
            const m1 = accStepMax(f, facts, acc, x.rhs, depth - 1) orelse return null;
            const m2 = accStepMax(f, facts, acc, x.aux, depth - 1) orelse return null;
            return @max(m1, m2);
        },
        .phi => {
            if (x.ty != .u64 or x.rhs == 0 or x.rhs > 8) return null;
            var best: u64 = 0;
            for (f.phiArgsOf(val)) |inc| {
                const m = accStepMax(f, facts, acc, inc.value, depth - 1) orelse return null;
                best = @max(best, m);
            }
            return best;
        },
        else => return null,
    }
}

fn evalInst(f: *const F, facts: []const Fact, id: u32) Fact {
    const x = f.insts.get(id);
    var r: Fact = .top;
    switch (x.op) {
        .const_u64 => return Fact.exact(x.constVal()),
        .copy => return facts[x.lhs],
        .load8 => {
            r.umax = 0xff;
            r.zeros = ~@as(u64, 0xff);
        },
        .load16 => {
            r.umax = 0xffff;
            r.zeros = ~@as(u64, 0xffff);
        },
        .load32 => {
            r.umax = 0xffffffff;
            r.zeros = ~@as(u64, 0xffffffff);
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
            r.umax = 1;
            r.zeros = ~@as(u64, 1);
            if (x.op == .cmp_ult or x.op == .cmp_ule or x.op == .cmp_eq or x.op == .cmp_ne) {
                const a = facts[x.lhs];
                const b = facts[x.rhs];
                const known: ?u64 = switch (x.op) {
                    .cmp_ult => if (a.umax < b.umin) 1 else if (a.umin >= b.umax) 0 else null,
                    .cmp_ule => if (a.umax <= b.umin) 1 else if (a.umin > b.umax) 0 else null,
                    .cmp_eq => if (a.umax < b.umin or b.umax < a.umin or (a.ones & b.zeros) != 0 or (a.zeros & b.ones) != 0)
                        0
                    else if (a.umin == a.umax and b.umin == b.umax and a.umin == b.umin)
                        1
                    else
                        null,
                    .cmp_ne => if (a.umax < b.umin or b.umax < a.umin or (a.ones & b.zeros) != 0 or (a.zeros & b.ones) != 0)
                        1
                    else if (a.umin == a.umax and b.umin == b.umax and a.umin == b.umin)
                        0
                    else
                        null,
                    else => null,
                };
                if (known) |k| return Fact.exact(k);
            }
        },
        .bit_and => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            r.zeros = a.zeros | b.zeros;
            r.ones = a.ones & b.ones;
            r.umin = r.ones;
            r.umax = @min(a.umax, @min(b.umax, ~r.zeros));
        },
        .bit_or => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            r.ones = a.ones | b.ones;
            r.zeros = a.zeros & b.zeros;
            r.umin = @max(a.umin, @max(b.umin, r.ones));
            r.umax = ~r.zeros;
        },
        .bit_xor => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            r.zeros = (a.zeros & b.zeros) | (a.ones & b.ones);
            r.ones = (a.zeros & b.ones) | (a.ones & b.zeros);
            r.umin = r.ones;
            r.umax = ~r.zeros;
        },
        .lsr => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (b.umin == b.umax) {
                const k: u6 = @truncate(b.umin);
                r.umin = a.umin >> k;
                r.umax = a.umax >> k;
                r.zeros = (a.zeros >> k) | if (k == 0) 0 else ~(@as(u64, std.math.maxInt(u64)) >> k);
                r.ones = a.ones >> k;
            } else if (b.umax < 64) {
                r.umin = a.umin >> @intCast(b.umax);
                r.umax = a.umax >> @intCast(b.umin);
            } else {
                r.umax = a.umax;
            }
        },
        .shl => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (b.umin == b.umax) {
                const k: u6 = @truncate(b.umin);
                r.zeros = (a.zeros << k) | ((@as(u64, 1) << k) - 1);
                r.ones = a.ones << k;
                if ((@as(u128, a.umax) << k) <= std.math.maxInt(u64)) {
                    r.umin = a.umin << k;
                    r.umax = a.umax << k;
                }
            } else if (b.umax < 64 and (@as(u128, a.umax) << @intCast(b.umax)) <= std.math.maxInt(u64)) {
                r.umin = a.umin << @intCast(b.umin);
                r.umax = a.umax << @intCast(b.umax);
            }
        },
        .add => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            const sum_max: u128 = @as(u128, a.umax) + b.umax;
            if (sum_max <= std.math.maxInt(u64)) {
                r.umin = a.umin + b.umin;
                r.umax = @intCast(sum_max);
            }
        },
        .sub => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (a.umin >= b.umax) {
                r.umin = a.umin - b.umax;
                r.umax = a.umax - b.umin;
            }
        },
        .mul => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            const prod_max: u128 = @as(u128, a.umax) * b.umax;
            if (prod_max <= std.math.maxInt(u64)) {
                r.umin = a.umin * b.umin;
                r.umax = @intCast(prod_max);
            }
        },
        .umulh => {
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            r.umin = @intCast((@as(u128, a.umin) * b.umin) >> 64);
            r.umax = @intCast((@as(u128, a.umax) * b.umax) >> 64);
        },
        .adds_c => {
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (@as(u128, a.umax) + b.umax <= std.math.maxInt(u64)) return Fact.exact(0);
            if (@as(u128, a.umin) + b.umin > std.math.maxInt(u64)) return Fact.exact(1);
            r.umax = 1;
            r.zeros = ~@as(u64, 1);
        },
        .subs_b => {
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (a.umin >= b.umax) return Fact.exact(0);
            if (a.umax < b.umin) return Fact.exact(1);
            r.umax = 1;
            r.zeros = ~@as(u64, 1);
        },
        .udiv => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (b.umin > 0) {
                r.umin = a.umin / b.umax;
                r.umax = a.umax / b.umin;
            }
        },
        .urem => {
            if (x.ty != .u64) return .top;
            const a = facts[x.lhs];
            const b = facts[x.rhs];
            if (b.umin > 0) {
                r.umin = 0;
                r.umax = @min(a.umax, b.umax - 1);
            }
        },
        .select => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            return Fact.join(facts[x.rhs], facts[x.aux]);
        },
        .reinterpret => {
            if (x.ty == .u64 and f.insts.items(.ty)[x.lhs] == .f32) {
                r.umax = 0xffffffff;
                r.zeros = ~@as(u64, 0xffffffff);
            }
        },
        else => return .top,
    }
    r.tighten();
    return r;
}

/// Find small `(m, s)` such that `(x * m) >> s == x / d` for every `0 <= x <= max_x`.
pub fn narrowMagicDiv(max_x: u64, d: u64) ?struct { mul: u64, shift: u6 } {
    if (d <= 1 or std.math.isPowerOfTwo(d) or max_x == 0 or max_x > 65535) return null;
    var s: u6 = 1;
    while (s <= 24) : (s += 1) {
        const two_s: u128 = @as(u128, 1) << s;
        const m: u128 = (two_s + d - 1) / d;
        if (m > 65535) return null;
        const err: u128 = m * d - two_s;
        if (err * max_x < two_s and m * max_x <= std.math.maxInt(u64)) {
            return .{ .mul = @intCast(m), .shift = s };
        }
    }
    return null;
}

const BodyBound = struct {
    body: u32,
    val: Id,
    umax: u64,
};

fn factAt(facts: []const Fact, bounds: []const BodyBound, tree: *const dom.DomInfo, block: u32, id: Id) Fact {
    var f = facts[id];
    for (bounds) |bb| {
        if (bb.val == id and tree.dominates(bb.body, block)) {
            if (bb.umax < f.umax) {
                f.umax = bb.umax;
                f.tighten();
            }
        }
    }
    return f;
}

const CountedLoop = struct {
    header: u32,
    iv: Id,
    init: Id,
    bound: Id,
    predicate: Op,
    pre: u32,
    latch: u32,
    body: u32,
};

fn findCountedLoop(f: *const F, h: u32, tree: *const dom.DomInfo) ?CountedLoop {
    const blocks = f.blocks.items;
    if (blocks[h].preds_len != 2) return null;
    const br = f.terminator(h);
    if (br.op != .branch or br.rhs == br.aux) return null;
    const guard = f.insts.get(br.lhs);
    if (guard.op != .cmp_ult and guard.op != .cmp_ule) return null;
    const iv = guard.lhs;
    if (iv >= f.insts.len) return null;
    const p = f.insts.get(iv);
    if (p.op != .phi or p.aux != h or p.rhs != 2 or p.ty != .u64) return null;
    if (blocks[br.rhs].preds_len != 1 or f.predsOf(br.rhs)[0] != h) return null;
    const args = f.phiArgsOf(iv);
    for ([_]usize{ 0, 1 }) |bi| {
        const latch = args[bi].block;
        const pre = args[1 - bi].block;
        if (tree.rpo_num[pre] == NONE or tree.dominates(h, pre)) continue;
        if (tree.rpo_num[latch] == NONE or !tree.dominates(h, latch)) continue;
        const step = f.insts.get(args[bi].value);
        if (step.op != .add or step.ty != .u64) continue;
        const other = if (step.lhs == iv) step.rhs else if (step.rhs == iv) step.lhs else continue;
        if (other >= f.insts.len or f.insts.items(.op)[other] != .const_u64 or f.constValueAt(other) != 1) continue;
        return .{
            .header = h,
            .iv = iv,
            .init = args[1 - bi].value,
            .bound = guard.rhs,
            .predicate = guard.op,
            .pre = pre,
            .latch = latch,
            .body = br.rhs,
        };
    }
    return null;
}

const MaskedIv = struct { phi: Id, masked: Id, init: Id, bound: Id, mask: u64, body: u32 };

fn findMasked(f: *const F, tree: *const dom.DomInfo, scratch: A, masked_ivs: *std.ArrayList(MaskedIv)) !void {
    const n = f.insts.len;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    for (tree.rpo_order[1..]) |h| {
        const hblk = blocks[h];
        if (hblk.preds_len != 2) continue;
        const br = f.terminator(h);
        if (br.op != .branch or br.rhs == br.aux) continue;
        const guard = f.insts.get(br.lhs);
        if (guard.op != .cmp_ult) continue;
        const masked = guard.lhs;
        if (masked >= n or ops[masked] != .bit_and or tys[masked] != .u64) continue;
        const raw_phi = lhss[masked];
        const mask_id = rhss[masked];
        if (raw_phi >= n or ops[raw_phi] != .phi or f.insts.items(.aux)[raw_phi] != h or rhss[raw_phi] != 2 or tys[raw_phi] != .u64) continue;
        if (mask_id >= n or ops[mask_id] != .const_u64) continue;
        const mask_val = f.constValueAt(mask_id);
        if (mask_val == 0 or (mask_val & (mask_val +% 1)) != 0) continue;
        const args = f.phiArgsOf(raw_phi);
        for ([_]usize{ 0, 1 }) |back_i| {
            const back_blk = args[back_i].block;
            const pre_blk = args[1 - back_i].block;
            if (tree.rpo_num[pre_blk] == NONE or tree.dominates(h, pre_blk)) continue;
            if (!tree.dominates(h, back_blk)) continue;
            const step = f.insts.get(args[back_i].value);
            if (step.op != .add or step.ty != .u64) continue;
            const inc_c = if (step.lhs == masked) step.rhs else if (step.rhs == masked) step.lhs else continue;
            if (inc_c >= n or ops[inc_c] != .const_u64 or f.constValueAt(inc_c) != 1) continue;
            try masked_ivs.append(scratch, .{
                .phi = raw_phi,
                .masked = masked,
                .init = args[1 - back_i].value,
                .bound = guard.rhs,
                .mask = mask_val,
                .body = br.rhs,
            });
            break;
        }
    }
}

/// Phase 2 & 3: Global interval + known-bits analysis and simplification.
fn narrow(a: A, f: *F, scratch: A) !bool {
    const n = f.insts.len;
    const blocks = f.blocks.items;
    if (n == 0 or blocks.len == 0 or n > 32768) return false;
    var tree = try dom.computeDominators(scratch, f);
    defer tree.deinit(scratch);

    const facts = try scratch.alloc(Fact, n);
    defer scratch.free(facts);
    @memset(facts, .top);

    // Discover counted natural loops (including loops whose latch has a panic/exit branch).
    var loops: std.ArrayList(CountedLoop) = .empty;
    defer loops.deinit(scratch);
    for (tree.rpo_order[1..]) |h| {
        if (findCountedLoop(f, h, &tree)) |cl| try loops.append(scratch, cl);
    }

    var masked_ivs: std.ArrayList(MaskedIv) = .empty;
    defer masked_ivs.deinit(scratch);
    try findMasked(f, &tree, scratch, &masked_ivs);
    var body_bounds: std.ArrayList(BodyBound) = .empty;
    defer body_bounds.deinit(scratch);
    try propagate(f, scratch, &tree, loops.items, masked_ivs.items, facts, &body_bounds);
    return simplify(a, f, scratch, &tree, facts, body_bounds.items);
}

fn propagate(f: *const F, scratch: A, tree: *const dom.DomInfo, loops: []const CountedLoop, masked_ivs: []const MaskedIv, facts: []Fact, body_bounds: *std.ArrayList(BodyBound)) !void {
    const n = f.insts.len;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    // Seed constants first.
    for (0..n) |i| {
        if (ops[i] == .const_u64) facts[i] = Fact.exact(f.constValueAt(@intCast(i)));
    }

    // Two-stage monotone evaluation:
    // Pass 1 computes acyclic + IV bounds (leaving accumulator phis at TOP so
    // `accStepMax` only reads bounds that do not depend on the accumulator itself).
    // Pass 2 refines bounded loop accumulators and re-propagates.
    for (0..3) |round| {
        body_bounds.clearRetainingCapacity();
        for (loops) |l| {
            const init_f = facts[l.init];
            const bound_f = facts[l.bound];
            if (bound_f.umax < std.math.maxInt(u64) and init_f.umax <= bound_f.umax) {
                var hdr_iv = Fact{ .umin = init_f.umin, .umax = if (l.predicate == .cmp_ule) bound_f.umax +| 1 else bound_f.umax };
                hdr_iv.tighten();
                facts[l.iv] = hdr_iv;
                const body_max = if (l.predicate == .cmp_ult) (if (bound_f.umax > 0) bound_f.umax - 1 else 0) else bound_f.umax;
                try body_bounds.append(scratch, .{ .body = l.body, .val = l.iv, .umax = body_max });
            }
        }
        for (masked_ivs) |miv| {
            const init_f = facts[miv.init];
            const bound_f = facts[miv.bound];
            if (bound_f.umax <= miv.mask and init_f.umax <= bound_f.umax) {
                var hdr_iv = Fact{ .umin = init_f.umin, .umax = bound_f.umax };
                hdr_iv.tighten();
                facts[miv.phi] = hdr_iv;
                const body_max = if (bound_f.umax > 0) bound_f.umax - 1 else 0;
                try body_bounds.append(scratch, .{ .body = miv.body, .val = miv.masked, .umax = body_max });
                try body_bounds.append(scratch, .{ .body = miv.body, .val = miv.phi, .umax = body_max });
            }
        }
        // Propagate facts in RPO (respecting body-scoped bounds).
        for (tree.rpo_order) |b| {
            const blk = blocks[b];
            for (blk.inst_start + 1..blk.inst_end) |id_usize| {
                const id: u32 = @intCast(id_usize);
                const op = ops[id];
                if (op == .phi) {
                    // Check if already tightened as a counted-loop or masked IV.
                    var is_loop_phi = false;
                    for (loops) |lm| {
                        if (lm.header == b) {
                            is_loop_phi = true;
                            break;
                        }
                    }
                    if (!is_loop_phi) for (masked_ivs) |miv| {
                        if (miv.phi == id) {
                            is_loop_phi = true;
                            break;
                        }
                    };
                    if (is_loop_phi) continue;
                    // Acyclic join phi: join incoming facts if all predecessors dominate or precede in RPO.
                    const args = f.phiArgsOf(id);
                    if (args.len == 0) continue;
                    var all_prior = true;
                    for (args) |inc| {
                        if (tree.rpo_num[inc.block] == NONE or tree.rpo_num[inc.block] >= tree.rpo_num[b]) {
                            all_prior = false;
                            break;
                        }
                    }
                    if (!all_prior) continue;
                    var joined = factAt(facts, body_bounds.items, tree, args[0].block, args[0].value);
                    for (args[1..]) |inc| {
                        joined = Fact.join(joined, factAt(facts, body_bounds.items, tree, inc.block, inc.value));
                    }
                    facts[id] = joined;
                    continue;
                }
                // Temporarily use body-scoped facts for operands of `id`.
                const saved_l = if (op.operands() != .none and lhss[id] < n) facts[lhss[id]] else Fact.top;
                const saved_r = if ((op.operands() == .pair or op.operands() == .triple) and rhss[id] < n) facts[rhss[id]] else Fact.top;
                if (op.operands() != .none and lhss[id] < n) facts[lhss[id]] = factAt(facts, body_bounds.items, tree, b, lhss[id]);
                if ((op.operands() == .pair or op.operands() == .triple) and rhss[id] < n) facts[rhss[id]] = factAt(facts, body_bounds.items, tree, b, rhss[id]);
                const computed = evalInst(f, facts, id);
                if (op.operands() != .none and lhss[id] < n) facts[lhss[id]] = saved_l;
                if ((op.operands() == .pair or op.operands() == .triple) and rhss[id] < n) facts[rhss[id]] = saved_r;
                facts[id] = computed;
            }
        }

        // After round 0, tighten monotonic additive accumulator phis in counted loops.
        if (round >= 1) {
            for (loops) |l| {
                const init_iv = facts[l.init];
                const bound_iv = facts[l.bound];
                if (bound_iv.umax == std.math.maxInt(u64) or init_iv.umin > bound_iv.umax) continue;
                const trips: u128 = @as(u128, bound_iv.umax - init_iv.umin) + @as(u128, @intFromBool(l.predicate == .cmp_ule));
                const hblk = blocks[l.header];
                var pid = hblk.inst_start + 1;
                while (pid < hblk.inst_end and ops[pid] == .phi) : (pid += 1) {
                    if (pid == l.iv or tys[pid] != .u64 or rhss[pid] != 2) continue;
                    const args = f.phiArgsOf(pid);
                    const back_idx: usize = @intFromBool(args[0].block != l.latch);
                    if (args[back_idx].block != l.latch or args[1 - back_idx].block != l.pre) continue;
                    const acc_init = facts[args[1 - back_idx].value];
                    const step = accStepMax(f, facts, pid, args[back_idx].value, 4) orelse continue;
                    if (step == std.math.maxInt(u64)) continue;
                    const total: u128 = @as(u128, acc_init.umax) + trips * @as(u128, step);
                    if (total > std.math.maxInt(u64)) continue;
                    var acc_f = Fact{ .umin = acc_init.umin, .umax = @intCast(total) };
                    acc_f.tighten();
                    facts[pid] = acc_f;
                    const before_last: u64 = if (trips == 0) acc_init.umax else @intCast(@as(u128, acc_init.umax) + (trips - 1) * @as(u128, step));
                    try body_bounds.append(scratch, .{ .body = l.body, .val = pid, .umax = before_last });
                }
            }
        }
    }
}

fn simplify(a: A, f: *F, scratch: A, tree: *const dom.DomInfo, facts: []const Fact, body_bounds: []const BodyBound) !bool {
    const n = f.insts.len;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    // Apply proven simplifications.
    var changed = false;
    var plan = Plan{ .a = scratch, .base = n };
    defer plan.deinit();

    for (tree.rpo_order) |b| {
        const blk = blocks[b];
        for (blk.inst_start + 1..blk.inst_end) |id_usize| {
            const id: u32 = @intCast(id_usize);
            const x = f.insts.get(id);
            switch (x.op) {
                .cmp_ult, .cmp_ule, .cmp_eq, .cmp_ne => {
                    const fa = factAt(facts, body_bounds, tree, b, x.lhs);
                    const fb = factAt(facts, body_bounds, tree, b, x.rhs);
                    var folded: ?u64 = switch (x.op) {
                        .cmp_ult => if (fa.umax < fb.umin) 1 else if (fa.umin >= fb.umax) 0 else null,
                        .cmp_ule => if (fa.umax <= fb.umin) 1 else if (fa.umin > fb.umax) 0 else null,
                        .cmp_eq => if (fa.umax < fb.umin or fb.umax < fa.umin or (fa.ones & fb.zeros) != 0 or (fa.zeros & fb.ones) != 0)
                            0
                        else if (fa.umin == fa.umax and fb.umin == fb.umax and fa.umin == fb.umin)
                            1
                        else
                            null,
                        .cmp_ne => if (fa.umax < fb.umin or fb.umax < fa.umin or (fa.ones & fb.zeros) != 0 or (fa.zeros & fb.ones) != 0)
                            1
                        else if (fa.umin == fa.umax and fb.umin == fb.umax and fa.umin == fb.umin)
                            0
                        else
                            null,
                        else => null,
                    };
                    // Unsigned add overflow check: `cmp_ult(add(u, v), u)` or `cmp_ult(add(u, v), v)`
                    if (folded == null and x.op == .cmp_ult and x.lhs < n and ops[x.lhs] == .add and tys[x.lhs] == .u64) {
                        const add_inst = f.insts.get(x.lhs);
                        if (add_inst.lhs == x.rhs or add_inst.rhs == x.rhs) {
                            const fu = factAt(facts, body_bounds, tree, b, add_inst.lhs);
                            const fv = factAt(facts, body_bounds, tree, b, add_inst.rhs);
                            if (@as(u128, fu.umax) + fv.umax <= std.math.maxInt(u64)) folded = 0;
                        }
                    }
                    if (folded) |val| {
                        f.insts.set(id, ssa.Inst.makeConst(x.ty, val));
                        changed = true;
                    }
                },
                .umulh, .adds_c, .subs_b => {
                    const fa = factAt(facts, body_bounds, tree, b, x.lhs);
                    const fb = factAt(facts, body_bounds, tree, b, x.rhs);
                    const folded: ?u64 = switch (x.op) {
                        .umulh => if ((@as(u128, fa.umax) * fb.umax) >> 64 == (@as(u128, fa.umin) * fb.umin) >> 64)
                            @intCast((@as(u128, fa.umax) * fb.umax) >> 64)
                        else
                            null,
                        .adds_c => if (@as(u128, fa.umax) + fb.umax <= std.math.maxInt(u64)) 0 else if (@as(u128, fa.umin) + fb.umin > std.math.maxInt(u64)) 1 else null,
                        .subs_b => if (fa.umin >= fb.umax) 0 else if (fa.umax < fb.umin) 1 else null,
                        else => unreachable,
                    };
                    if (folded) |val| {
                        f.insts.set(id, ssa.Inst.makeConst(x.ty, val));
                        changed = true;
                    }
                },
                .bit_and => {
                    if (x.ty == .u64 and x.rhs < n and ops[x.rhs] == .const_u64) {
                        const mask = f.constValueAt(x.rhs);
                        const fa = factAt(facts, body_bounds, tree, b, x.lhs);
                        if ((fa.zeros | mask) == std.math.maxInt(u64) and tys[x.lhs] == x.ty) {
                            f.insts.set(id, .{ .op = .copy, .ty = x.ty, .lhs = x.lhs });
                            changed = true;
                        }
                    }
                },
                .udiv => {
                    if (x.ty == .u64 and x.rhs < n and ops[x.rhs] == .const_u64) {
                        const d = f.constValueAt(x.rhs);
                        const fa = factAt(facts, body_bounds, tree, b, x.lhs);
                        if (narrowMagicDiv(fa.umax, d)) |magic| {
                            const prod = try plan.immediate(.mul, x.lhs, magic.mul);
                            _ = try plan.immediate(.lsr, prod, magic.shift);
                            try plan.stage(id, .replace);
                            changed = true;
                        }
                    }
                },
                else => {},
            }
        }
    }

    if (plan.edits.items.len != 0) {
        try plan.prepare(a, f);
        plan.apply(f);
    }
    return changed;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    const c1 = try correlate(a, f, scratch);
    const c2 = try narrow(a, f, scratch);
    return c1 or c2;
}

test "range canonicalizes Range::next loop and proves bounded accumulator overflow dead" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "range_loop", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const panic = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const zero = try b.constU64(0);
    const limit = try b.constU64(67108864);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(head);

    b.switchToBlock(head);
    const i_raw = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    const i = try b.bitAnd(i_raw, try b.constU64(0xffffffff));
    const cond = try b.cmp(.cmp_ult, i, limit);
    const payload = try b.select(.u64, cond, i, zero);
    const next_i = try b.add(i, cond);
    try b.branch(cond, body, exit);

    b.switchToBlock(body);
    const term = try b.bitAnd(payload, try b.constU64(0xffff));
    const next_sum = try b.add(sum, term);
    const ovf = try b.cmp(.cmp_ult, next_sum, sum);
    try b.writeVar(0, body, next_i);
    try b.writeVar(1, body, next_sum);
    try b.branch(ovf, panic, head);

    b.switchToBlock(panic);
    try b.trap();

    b.switchToBlock(exit);
    try b.ret(sum);

    var f = try b.finish();
    defer f.deinit(a);
    try @import("validate.zig").validateFunc(a, &f, null);
    // Run full optimizeFunc (which runs range + CFG + DCE).
    _ = try @import("driver.zig").optimizeFunc(a, &f);
    try @import("validate.zig").validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expect(std.mem.findScalar(Op, ops, .select) == null);
    try t.expect(std.mem.findScalar(Op, ops, .trap) == null);
    // Counted loop must now be recognized by SCEV (either stride 1 or unrolled by autovec)!
    var found_loop = false;
    for (1..f.blocks.items.len) |h| {
        if (scev.analyze(&f, @intCast(h))) |l| {
            if (l.stride > 0 and l.trips(&f) != null) found_loop = true;
        }
    }
    try t.expect(found_loop);
}

test "range narrow magic division is exact for every small dividend" {
    const t = std.testing;
    for ([_]u64{ 3, 5, 7, 9, 10, 11, 13, 100 }) |d| {
        const m = narrowMagicDiv(63, d).?;
        for (0..64) |x| {
            try t.expectEqual(x / d, (x * m.mul) >> m.shift);
        }
    }
}
