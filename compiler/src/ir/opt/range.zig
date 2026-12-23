//! Dominator-scoped branch-correlated simplification and sound unsigned
//! interval / known-bits analysis. Canonicalizes iterator loops (`Range::next`),
//! proves overflow/bounds/mask checks redundant, and reduces narrow divisions.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const scev = @import("scev.zig");
const bit_count = @import("bit_count.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

test "range needs the guarded edge to reach a masked induction increment" {
    const a = std.testing.allocator;
    for ([_]bool{ true, false }) |guarded| {
        var b = try ssa.SsaBuilder.init(a, "masked", &.{}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.writeVar(0, entry, try b.constU64(7));
        try b.jump(head);
        b.switchToBlock(head);
        const raw = try b.readVar(0, head);
        const i = try b.bitAnd(raw, try b.constU64(255));
        // With the false edge back to the loop the mask makes 256 wrap to zero.
        const limit = try b.constU64(if (guarded) 8 else 7);
        try b.branch(try b.cmp(.cmp_ult, i, limit), if (guarded) body else exit, if (guarded) exit else body);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(i);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try narrow(a, &f, a);
        try @import("validate.zig").validateFunc(a, &f, null);
        try std.testing.expectEqual(guarded, std.mem.findScalar(Op, f.insts.items(.op), .bit_and) == null);
    }
}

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
        .select => f.insts.items(.op)[x.rhs] == .const_u64 and f.insts.items(.op)[x.aux] == .const_u64 and
            f.constValueAt(x.rhs) <= 1 and f.constValueAt(x.aux) <= 1,
        else => false,
    };
}

const NormBool = struct { base: Id, inverted: bool };

fn constOf(f: *const F, id: Id) ?u64 {
    if (id >= f.insts.len) return null;
    return if (f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}

/// Peels boolean wrappers (`copy`, `cmp_eq(b, 0/1)`, `cmp_ne(b, 0/1)`, `xor(b, 1)`,
/// `select(b, 1, 0)`, `select(b, 0, 1)`) back to the underlying boolean value.
fn normalizeBool(f: *const F, id_in: Id) NormBool {
    var cur = id_in;
    var inv = false;
    var hops: u8 = 0;
    while (hops < 6 and cur < f.insts.len) : (hops += 1) {
        const x = f.insts.get(cur);
        switch (x.op) {
            .copy => cur = x.lhs,
            .select => {
                const tv = constOf(f, x.rhs) orelse break;
                const fv = constOf(f, x.aux) orelse break;
                if (!isBoolVal(f, x.lhs)) break;
                if (tv == 1 and fv == 0) {
                    cur = x.lhs;
                } else if (tv == 0 and fv == 1) {
                    cur = x.lhs;
                    inv = !inv;
                } else break;
            },
            .bit_xor => {
                if (constOf(f, x.rhs) == 1 and isBoolVal(f, x.lhs)) {
                    cur = x.lhs;
                    inv = !inv;
                } else if (constOf(f, x.lhs) == 1 and isBoolVal(f, x.rhs)) {
                    cur = x.rhs;
                    inv = !inv;
                } else break;
            },
            .cmp_eq, .cmp_ne => {
                const is_eq = x.op == .cmp_eq;
                const inner, const c = if (constOf(f, x.rhs)) |cv|
                    .{ x.lhs, cv }
                else if (constOf(f, x.lhs)) |cv|
                    .{ x.rhs, cv }
                else
                    break;
                if (!isBoolVal(f, inner)) break;
                if (c == 0) {
                    cur = inner;
                    if (is_eq) inv = !inv;
                } else if (c == 1) {
                    cur = inner;
                    if (!is_eq) inv = !inv;
                } else break;
            },
            else => break,
        }
    }
    return .{ .base = cur, .inverted = inv };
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
    const AddSpec = struct { orig: Plan.Handle, target_block: u32, new_val: Plan.Handle };
    var add_specs: std.ArrayList(AddSpec) = .empty;
    defer add_specs.deinit(scratch);

    // Track pending constant branch condition rewrites (staged so preds stay valid until simplifyCfg).
    const BranchFold = struct { br_id: u32, val_id: Id };
    var br_folds: std.ArrayList(BranchFold) = .empty;
    defer br_folds.deinit(scratch);

    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    const tys = f.insts.items(.ty);

    // First canonicalize every `branch(cmp_eq(cond, 0), F, T)` / `branch(select(cond, 1, 0), T, F)`
    // directly to `branch(cond, T, F)` BEFORE computing dominated `br_folds`, so no later block
    // visit can ever swap targets after a fold was recorded against it.
    for (tree.rpo_order) |b| {
        const blk = blocks[b];
        const term_id = blk.inst_end - 1;
        if (ops[term_id] != .branch) continue;
        const norm_br = normalizeBool(f, lhss[term_id]);
        const cond = norm_br.base;
        if (cond == lhss[term_id] or !isBoolVal(f, cond)) continue;
        const t_blk = if (norm_br.inverted) auxs[term_id] else rhss[term_id];
        const f_blk = if (norm_br.inverted) rhss[term_id] else auxs[term_id];
        f.insts.items(.lhs)[term_id] = cond;
        f.insts.items(.rhs)[term_id] = t_blk;
        f.insts.items(.aux)[term_id] = f_blk;
        changed = true;
    }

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

        // Scan instructions in B (and the block defining `cond` if distinct) that depend on `cond`.
        var def_b: u32 = b;
        if (cond < blk.inst_start or cond >= blk.inst_end) {
            for (blocks, 0..) |cand, ci| {
                if (cond >= cand.inst_start and cond < cand.inst_end) {
                    def_b = @intCast(ci);
                    break;
                }
            }
        }
        const scan_blocks = if (def_b == b) [_]u32{ b, NONE } else [_]u32{ def_b, b };
        for (scan_blocks) |sb| {
            if (sb == NONE) continue;
            const sblk = blocks[sb];
            for (sblk.inst_start + 1..sblk.inst_end - 1) |id_usize| {
                const id: u32 = @intCast(id_usize);
                const op = ops[id];
                if (op == .select) {
                    const sc = normalizeBool(f, lhss[id]);
                    if (sc.base != cond) continue;
                    const tv = if (sc.inverted) auxs[id] else rhss[id];
                    const fv = if (sc.inverted) rhss[id] else auxs[id];
                    if (t_dom and tys[tv] == tys[id]) {
                        if (rewriteDominatedUses(f, &tree, t_blk, id, tv)) changed = true;
                    }
                    if (f_dom and tys[fv] == tys[id]) {
                        if (rewriteDominatedUses(f, &tree, f_blk, id, fv)) changed = true;
                    }
                } else if (op == .add and tys[id] == .u64) {
                    const nl = normalizeBool(f, lhss[id]);
                    const nr = normalizeBool(f, rhss[id]);
                    const other: Id = if (nl.base == cond and !nl.inverted)
                        rhss[id]
                    else if (nr.base == cond and !nr.inverted)
                        lhss[id]
                    else
                        continue;
                    if (tys[other] != .u64) continue;
                    if (f_dom) {
                        if (rewriteDominatedUses(f, &tree, f_blk, id, other)) changed = true;
                    }
                    if (t_dom and hasDominatedUse(f, &tree, t_blk, id)) {
                        const insert_at = firstNonPhi(f, t_blk);
                        const one = try plan.emit(ssa.Inst.makeConst(.u64, 1));
                        const inc = try plan.binary(.add, other, one);
                        try plan.stage(insert_at, .insert);
                        try add_specs.append(scratch, .{ .orig = try plan.retain(id), .target_block = t_blk, .new_val = try plan.retain(inc) });
                    }
                }
            }
        }

        // Fold comparisons and branches dominated by T or F that are directly implied by `cond`.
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
                            const nq = normalizeBool(f, uid);
                            if (nq.base == cond) {
                                const val: u64 = @intFromBool(if (nq.inverted) !arm.truth else arm.truth);
                                f.insts.set(uid, ssa.Inst.makeConst(tys[uid], val));
                                changed = true;
                            } else if (impliedCmp(f, cond, arm.truth, uid)) |val| {
                                f.insts.set(uid, ssa.Inst.makeConst(tys[uid], val));
                                changed = true;
                            }
                        },
                        .branch => {
                            if (ops[lhss[uid]] == .const_u64) continue;
                            var already = false;
                            for (br_folds.items) |bf| if (bf.br_id == uid) {
                                already = true;
                                break;
                            };
                            if (already) continue;
                            const nb = normalizeBool(f, lhss[uid]);
                            const known: ?u64 = if (nb.base == cond)
                                @intFromBool(if (nb.inverted) !arm.truth else arm.truth)
                            else
                                impliedCmp(f, cond, arm.truth, nb.base);
                            if (known) |val| {
                                const effective: u64 = if (nb.base != cond and nb.inverted) 1 - val else val;
                                const c_id = try plan.emit(ssa.Inst.makeConst(.i1, effective));
                                try plan.stage(uid, .insert);
                                try br_folds.append(scratch, .{ .br_id = uid, .val_id = c_id });
                                changed = true;
                            }
                        },
                        else => {},
                    }
                }
            }
        }
    }

    if (add_specs.items.len != 0 or br_folds.items.len != 0) {
        const prepared = try plan.prepare(a, f);
        defer prepared.deinit();
        for (br_folds.items) |bf| {
            f.insts.items(.lhs)[bf.br_id] = bf.val_id;
        }
        const results = prepared.apply();
        // Remap target blocks' dominated uses to the newly materialized `add(x, 1)`.
        for (add_specs.items) |sp| {
            const orig_mapped = results.get(sp.orig);
            const new_mapped = results.get(sp.new_val);
            if (rewriteDominatedUses(f, &tree, sp.target_block, orig_mapped, new_mapped)) changed = true;
        }
    }
    return changed;
}

fn hasDominatedUse(f: *F, tree: *const dom.DomInfo, root: u32, target: Id) bool {
    return dominatedUses(f, tree, root, target, null, 0);
}

fn rewriteDominatedUses(f: *F, tree: *const dom.DomInfo, root: u32, old_v: Id, new_v: Id) bool {
    return dominatedUses(f, tree, root, old_v, new_v, 0);
}

/// Phi uses belong to their incoming edge. Skip replacement definitions
/// inserted at the start of the root, since they still need the old value.
pub fn dominatedUses(f: *F, tree: *const dom.DomInfo, root: u32, old_v: Id, replacement: ?Id, skip_until: Id) bool {
    if (replacement == old_v) return false;
    var changed = false;
    for (tree.rpo_order) |b| {
        const blk = f.blocks.items[b];
        const start = if (b == root) @max(blk.inst_start + 1, skip_until) else blk.inst_start + 1;
        const dominated = tree.dominates(root, b);
        for (start..blk.inst_end) |i| {
            if (!dominated and f.insts.items(.op)[i] != .phi) break;
            if (replacement == @as(Id, @intCast(i))) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                if (use.value != old_v) continue;
                if (use.block) |pred| {
                    if (tree.rpo_num[pred] == NONE or !tree.dominates(root, pred)) continue;
                }
                use.set(f, i, replacement orelse return true);
                changed = true;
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

fn proveFlag(op: Op, a: Fact, b: Fact) ?bool {
    return switch (op) {
        .cmp_ult, .subs_b => if (a.umax < b.umin) true else if (a.umin >= b.umax) false else null,
        .cmp_ule => if (a.umax <= b.umin) true else if (a.umin > b.umax) false else null,
        .adds_c => if (@as(u128, a.umax) + b.umax <= std.math.maxInt(u64)) false else if (@as(u128, a.umin) + b.umin > std.math.maxInt(u64)) true else null,
        .cmp_eq, .cmp_ne => blk: {
            if (a.umax < b.umin or b.umax < a.umin or (a.ones & b.zeros) != 0 or (a.zeros & b.ones) != 0) return op == .cmp_ne;
            if (a.umin == a.umax and b.umin == b.umax) return op == .cmp_eq;
            break :blk null;
        },
        else => null,
    };
}

fn evalInst(f: *const F, scope: Scope, block: u32, id: u32) Fact {
    const x = f.insts.get(id);
    var r: Fact = .top;
    switch (x.op) {
        .const_u64 => return Fact.exact(x.constVal()),
        .copy => return scope.at(block, x.lhs),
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
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .adds_c, .subs_b => {
            if (proveFlag(x.op, scope.at(block, x.lhs), scope.at(block, x.rhs))) |known| return Fact.exact(@intFromBool(known));
            r.umax = 1;
        },
        .bit_and => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            r.zeros = a.zeros | b.zeros;
            r.ones = a.ones & b.ones;
            r.umin = r.ones;
            r.umax = @min(a.umax, @min(b.umax, ~r.zeros));
        },
        .bit_or => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            r.ones = a.ones | b.ones;
            r.zeros = a.zeros & b.zeros;
            r.umin = @max(a.umin, @max(b.umin, r.ones));
            r.umax = ~r.zeros;
        },
        .bit_xor => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            r.zeros = (a.zeros & b.zeros) | (a.ones & b.ones);
            r.ones = (a.zeros & b.ones) | (a.ones & b.zeros);
            r.umin = r.ones;
            r.umax = ~r.zeros;
        },
        .lsr => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (b.umin == b.umax) {
                const k: u6 = @truncate(b.umin);
                r.umin = a.umin >> k;
                r.umax = a.umax >> k;
                r.zeros = (a.zeros >> k) | if (k == 0) 0 else ~(@as(u64, std.math.maxInt(u64)) >> k);
                r.ones = a.ones >> k;
                if (k == 56) {
                    const pat = bit_count.init(f);
                    if (pat.source(id, u64) != null) r.umax = @min(r.umax, 64);
                } else if (k == 24) {
                    const pat = bit_count.init(f);
                    if (pat.source(id, u32) != null) r.umax = @min(r.umax, 32);
                }
            } else if (b.umax < 64) {
                r.umin = a.umin >> @intCast(b.umax);
                r.umax = a.umax >> @intCast(b.umin);
            } else {
                r.umax = a.umax;
            }
        },
        .shl => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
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
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            const sum_max: u128 = @as(u128, a.umax) + b.umax;
            if (sum_max <= std.math.maxInt(u64)) {
                r.umin = a.umin + b.umin;
                r.umax = @intCast(sum_max);
            }
        },
        .sub => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (a.umin >= b.umax) {
                r.umin = a.umin - b.umax;
                r.umax = a.umax - b.umin;
            }
        },
        .mul => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            const prod_max: u128 = @as(u128, a.umax) * b.umax;
            if (prod_max <= std.math.maxInt(u64)) {
                r.umin = a.umin * b.umin;
                r.umax = @intCast(prod_max);
            }
        },
        .umulh => {
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            r.umin = @intCast((@as(u128, a.umin) * b.umin) >> 64);
            r.umax = @intCast((@as(u128, a.umax) * b.umax) >> 64);
        },
        .udiv => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (b.umin > 0) {
                r.umin = a.umin / b.umax;
                r.umax = a.umax / b.umin;
            }
        },
        .urem => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (b.umin > 0) {
                r.umin = 0;
                r.umax = @min(a.umax, b.umax - 1);
            }
        },
        .select => {
            if (x.ty != .u64 and x.ty != .i1 and x.ty != .u32) return .top;
            const fa = scope.at(block, x.rhs);
            const fb = scope.at(block, x.aux);
            var joined = Fact.join(fa, fb);
            // Unsigned min(a, b): select(a < b, a, b) or select(b < a, b, a) (and <=).
            if (x.lhs < f.insts.len) {
                const c = f.insts.get(x.lhs);
                if ((c.op == .cmp_ult or c.op == .cmp_ule) and
                    ((c.lhs == x.rhs and c.rhs == x.aux) or (c.lhs == x.aux and c.rhs == x.rhs)))
                {
                    if (c.lhs == x.rhs) {
                        joined.umax = @min(fa.umax, fb.umax);
                    } else {
                        joined.umin = @max(fa.umin, fb.umin);
                    }
                    joined.tighten();
                }
            }
            return joined;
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

const Scope = struct {
    facts: []Fact,
    bounds: []const BodyBound,
    tree: *const dom.DomInfo,

    fn at(self: Scope, block: u32, id: Id) Fact {
        var result = self.facts[id];
        for (self.bounds) |bb| {
            if (bb.val != id or bb.umax >= result.umax) continue;
            if (!self.tree.dominates(bb.body, block)) continue;
            result.umax = bb.umax;
            result.tighten();
        }
        return result;
    }

    fn propagate(self: Scope, f: *const F) void {
        for (self.tree.rpo_order) |b| {
            const blk = f.blocks.items[b];
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const id: Id = @intCast(i);
                if (f.insts.items(.op)[i] != .phi) {
                    self.facts[id] = evalInst(f, self, b, id);
                    continue;
                }
                // A back edge preserves the induction or accumulator proof.
                var joined: ?Fact = null;
                for (f.phiArgsOf(id)) |inc| {
                    if (self.tree.rpo_num[inc.block] >= self.tree.rpo_num[b]) break;
                    const value = self.at(inc.block, inc.value);
                    joined = if (joined) |prior| Fact.join(prior, value) else value;
                } else if (joined) |value| {
                    self.facts[id] = value;
                }
            }
        }
    }
};

const CountedLoop = struct {
    header: u32,
    iv: Id,
    tested: Id,
    mask: u64,
    init: Id,
    bound: Id,
    predicate: Op,
    pre: u32,
    body: u32,
};

fn findCountedLoop(f: *const F, h: u32, tree: *const dom.DomInfo) ?CountedLoop {
    const blocks = f.blocks.items;
    if (blocks[h].preds_len < 2) return null;
    const br = f.terminator(h);
    if (br.op != .branch or br.rhs == br.aux) return null;
    const guard = f.insts.get(br.lhs);
    if (guard.op != .cmp_ult and guard.op != .cmp_ule) return null;
    const tested = guard.lhs;
    if (tested >= f.insts.len) return null;
    var iv = tested;
    var mask: u64 = std.math.maxInt(u64);
    const test_value = f.insts.get(tested);
    if (test_value.op == .bit_and) {
        if (guard.op != .cmp_ult or test_value.ty != .u64) return null;
        if (test_value.rhs >= f.insts.len or f.insts.items(.op)[test_value.rhs] != .const_u64) return null;
        mask = f.constValueAt(test_value.rhs);
        if (mask == 0 or mask & (mask +% 1) != 0) return null;
        iv = test_value.lhs;
        if (iv >= f.insts.len) return null;
    }
    const p = f.insts.get(iv);
    if (p.op != .phi or p.aux != h or p.rhs < 2 or p.ty != .u64) return null;
    if (blocks[br.rhs].preds_len != 1 or f.predsOf(br.rhs)[0] != h) return null;
    const args = f.phiArgsOf(iv);
    var pre: u32 = NONE;
    var init_val: Id = NONE;
    var back_count: usize = 0;
    for (args) |inc| {
        if (tree.rpo_num[inc.block] == NONE) return null;
        if (!tree.dominates(h, inc.block)) {
            if (pre != NONE) return null;
            pre = inc.block;
            init_val = inc.value;
        } else {
            if (!tree.dominates(br.rhs, inc.block)) return null;
            const step = f.insts.get(inc.value);
            if (step.op != .add or step.ty != .u64) return null;
            const other = if (step.lhs == tested) step.rhs else if (step.rhs == tested) step.lhs else return null;
            if (other >= f.insts.len or f.insts.items(.op)[other] != .const_u64 or f.constValueAt(other) != 1) return null;
            back_count += 1;
        }
    }
    if (pre == NONE or back_count == 0) return null;
    return .{
        .header = h,
        .iv = iv,
        .tested = tested,
        .mask = mask,
        .init = init_val,
        .bound = guard.rhs,
        .predicate = guard.op,
        .pre = pre,
        .body = br.rhs,
    };
}

fn proveInduction(l: CountedLoop, facts: []Fact, bounds: *std.ArrayList(BodyBound), scratch: A) !void {
    const init = facts[l.init];
    const limit = facts[l.bound].umax;
    if (limit == std.math.maxInt(u64) or init.umax > limit or limit > l.mask) return;
    const inclusive = l.predicate == .cmp_ule;
    var header: Fact = .{ .umin = init.umin, .umax = limit + @as(u64, @intFromBool(inclusive)) };
    header.tighten();
    facts[l.iv] = header;
    const last = if (inclusive) limit else limit -| 1;
    try bounds.append(scratch, .{ .body = l.body, .val = l.iv, .umax = last });
    if (l.tested != l.iv) try bounds.append(scratch, .{ .body = l.body, .val = l.tested, .umax = last });
}

fn proveAccumulators(l: CountedLoop, f: *const F, facts: []Fact, body_bounds: *std.ArrayList(BodyBound), scratch: A) !void {
    if (l.tested != l.iv) return;
    const blocks = f.blocks.items;
    const ops = f.insts.items(.op);
    const rhss = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    const init_iv = facts[l.init];
    const bound_iv = facts[l.bound];
    if (bound_iv.umax == std.math.maxInt(u64) or init_iv.umin > bound_iv.umax) return;
    const trips: u128 = @as(u128, bound_iv.umax - init_iv.umin) + @as(u128, @intFromBool(l.predicate == .cmp_ule));
    const hblk = blocks[l.header];
    var pid = hblk.inst_start + 1;
    while (pid < hblk.inst_end and ops[pid] == .phi) : (pid += 1) {
        if (pid == l.iv or tys[pid] != .u64 or rhss[pid] < 2) continue;
        const args = f.phiArgsOf(pid);
        var acc_init_id: Id = NONE;
        var max_step: u64 = 0;
        var ok = true;
        for (args) |inc| {
            if (inc.block == l.pre) {
                if (acc_init_id != NONE) {
                    ok = false;
                    break;
                }
                acc_init_id = inc.value;
            } else {
                const s = accStepMax(f, facts, pid, inc.value, 4) orelse {
                    ok = false;
                    break;
                };
                max_step = @max(max_step, s);
            }
        }
        if (!ok or acc_init_id == NONE or max_step == std.math.maxInt(u64)) continue;
        const acc_init = facts[acc_init_id];
        const total: u128 = @as(u128, acc_init.umax) + trips * @as(u128, max_step);
        if (total > std.math.maxInt(u64)) continue;
        var acc_f = Fact{ .umin = acc_init.umin, .umax = @intCast(total) };
        acc_f.tighten();
        facts[pid] = acc_f;
        const before_last: u64 = if (trips == 0) acc_init.umax else acc_f.umax - max_step;
        try body_bounds.append(scratch, .{ .body = l.body, .val = pid, .umax = before_last });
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

    var bounds: std.ArrayList(BodyBound) = .empty;
    defer bounds.deinit(scratch);
    for (f.insts.items(.op), 0..) |op, i| {
        if (op == .const_u64) facts[i] = Fact.exact(f.constValueAt(@intCast(i)));
    }
    // Establish independent step bounds before using them on back edges.
    var scope: Scope = .{ .facts = facts, .tree = &tree, .bounds = &.{} };
    for (0..3) |round| {
        bounds.clearRetainingCapacity();
        for (loops.items) |loop| try proveInduction(loop, facts, &bounds, scratch);
        scope.bounds = bounds.items;
        scope.propagate(f);
        if (round != 0) {
            for (loops.items) |loop| try proveAccumulators(loop, f, facts, &bounds, scratch);
        }
    }
    scope.bounds = bounds.items;
    return simplify(a, f, scratch, scope);
}

fn provenResult(f: *const F, scope: Scope, block: u32, id: Id) ?ssa.Inst {
    const x = f.insts.get(id);
    switch (x.op) {
        .bit_and => {
            if (x.ty != .u64 or f.insts.items(.ty)[x.lhs] != x.ty or f.insts.items(.op)[x.rhs] != .const_u64) return null;
            const zeros = scope.at(block, x.lhs).zeros;
            if (zeros | f.constValueAt(x.rhs) != std.math.maxInt(u64)) return null;
            return .{ .op = .copy, .ty = x.ty, .lhs = x.lhs };
        },
        .cmp_ult, .cmp_ule, .cmp_eq, .cmp_ne, .umulh, .adds_c, .subs_b => {
            const result = evalInst(f, scope, block, id);
            if (result.umin == result.umax) return ssa.Inst.makeConst(x.ty, result.umin);
            // Rust emits sum < addend to check unsigned carry.
            if (x.op != .cmp_ult) return null;
            const sum = f.insts.get(x.lhs);
            if (sum.op != .add or sum.ty != .u64 or (sum.lhs != x.rhs and sum.rhs != x.rhs)) return null;
            const carry = proveFlag(.adds_c, scope.at(block, sum.lhs), scope.at(block, sum.rhs)) orelse return null;
            return ssa.Inst.makeConst(x.ty, @intFromBool(carry));
        },
        else => return null,
    }
}

fn rewriteDivision(plan: *Plan, f: *const F, scope: Scope, block: u32, id: Id) !bool {
    const div = f.insts.get(id);
    if (div.ty != .u64 or f.insts.items(.op)[div.rhs] != .const_u64) return false;
    const max = scope.at(block, div.lhs).umax;
    const magic = narrowMagicDiv(max, f.constValueAt(div.rhs)) orelse return false;
    const product = try plan.immediate(.mul, div.lhs, magic.mul);
    _ = try plan.immediate(.lsr, product, magic.shift);
    try plan.stage(id, .replace);
    return true;
}

fn simplify(a: A, f: *F, scratch: A, scope: Scope) !bool {
    var changed = false;
    var plan = Plan{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (scope.tree.rpo_order) |b| {
        const blk = f.blocks.items[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const id: Id = @intCast(i);
            if (f.insts.items(.op)[i] == .udiv) {
                if (try rewriteDivision(&plan, f, scope, b, id)) changed = true;
            } else if (provenResult(f, scope, b, id)) |result| {
                f.insts.set(id, result);
                changed = true;
            }
        }
    }

    if (plan.edits.items.len != 0) {
        _ = try plan.commit(a, f);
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
