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
        _ = try narrow(a, &f, a, true);
        try @import("validate.zig").validateFunc(a, &f, null);
        try std.testing.expectEqual(guarded, std.mem.findScalar(Op, f.insts.items(.op), .bit_and) == null);
    }
}

pub const Fact = struct {
    umin: u64 = 0,
    umax: u64 = std.math.maxInt(u64),
    smin: i64 = std.math.minInt(i64),
    smax: i64 = std.math.maxInt(i64),
    /// Bits provably 0.
    zeros: u64 = 0,
    /// Bits provably 1.
    ones: u64 = 0,

    pub const top: Fact = .{};

    pub fn exact(c: u64) Fact {
        const s: i64 = @bitCast(c);
        return .{ .umin = c, .umax = c, .smin = s, .smax = s, .zeros = ~c, .ones = c };
    }

    pub fn tighten(self: *Fact) void {
        if (self.umax < self.umin or self.smax < self.smin) {
            self.* = .top;
            return;
        }
        const sign_bit: u64 = @as(u64, 1) << 63;
        // Cross-tighten unsigned <-> signed domains when sign does not straddle.
        if (self.umax <= std.math.maxInt(i64)) {
            self.smin = @max(self.smin, @as(i64, @intCast(self.umin)));
            self.smax = @min(self.smax, @as(i64, @intCast(self.umax)));
        } else if (self.umin >= sign_bit) {
            self.smin = @max(self.smin, @as(i64, @bitCast(self.umin)));
            self.smax = @min(self.smax, @as(i64, @bitCast(self.umax)));
        }
        if (self.smin >= 0) {
            self.umin = @max(self.umin, @as(u64, @intCast(self.smin)));
            self.umax = @min(self.umax, @as(u64, @intCast(self.smax)));
            self.zeros |= sign_bit;
        } else if (self.smax < 0) {
            self.umin = @max(self.umin, @as(u64, @bitCast(self.smin)));
            self.umax = @min(self.umax, @as(u64, @bitCast(self.smax)));
            self.ones |= sign_bit;
        }
        if (self.umax < self.umin or self.smax < self.smin) {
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
        if (self.umax < self.umin) {
            self.* = .top;
            return;
        }
        if (self.umax <= std.math.maxInt(i64)) {
            self.smin = @max(self.smin, @as(i64, @intCast(self.umin)));
            self.smax = @min(self.smax, @as(i64, @intCast(self.umax)));
        }
        if (self.umin == self.umax) {
            self.ones = self.umin;
            self.zeros = ~self.umin;
            const s: i64 = @bitCast(self.umin);
            self.smin = s;
            self.smax = s;
        } else if (self.smin == self.smax) {
            const u: u64 = @bitCast(self.smin);
            self.umin = u;
            self.umax = u;
            self.ones = u;
            self.zeros = ~u;
        }
    }

    pub fn join(a: Fact, b: Fact) Fact {
        var r = Fact{
            .umin = @min(a.umin, b.umin),
            .umax = @max(a.umax, b.umax),
            .smin = @min(a.smin, b.smin),
            .smax = @max(a.smax, b.smax),
            .zeros = a.zeros & b.zeros,
            .ones = a.ones & b.ones,
        };
        r.tighten();
        return r;
    }

    pub fn eql(a: Fact, b: Fact) bool {
        return a.umin == b.umin and a.umax == b.umax and a.smin == b.smin and a.smax == b.smax and a.zeros == b.zeros and a.ones == b.ones;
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
        .phi => blk: {
            if (x.rhs == 0) break :blk false;
            for (f.phiArgsOf(id)) |inc| {
                if (inc.value >= f.insts.len or f.insts.items(.op)[inc.value] != .const_u64 or f.constValueAt(inc.value) > 1) break :blk false;
            }
            break :blk true;
        },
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

/// Matches the shared `cmp_ule(MIN_I64, bit_and(bit_xor(...), bit_xor(...)))` header
/// of Rust's signed add/sub overflow checks, returning the two XOR instructions.
fn matchSignedOvfXors(f: *const F, id: Id) ?[2]ssa.Inst {
    const x = f.insts.get(id);
    if (x.op != .cmp_ule) return null;
    if ((constOf(f, x.lhs) orelse return null) != (@as(u64, 1) << 63)) return null;
    if (x.rhs >= f.insts.len) return null;
    const and_i = f.insts.get(x.rhs);
    if (and_i.op != .bit_and or and_i.ty != .u64) return null;
    if (and_i.lhs >= f.insts.len or and_i.rhs >= f.insts.len) return null;
    const xl = f.insts.get(and_i.lhs);
    const xr = f.insts.get(and_i.rhs);
    if (xl.op != .bit_xor or xr.op != .bit_xor) return null;
    return .{ xl, xr };
}

/// Matches Rust's signed-add overflow check `cmp_ule(MIN_I64, (a ^ res) & (b ^ res))`
/// where `res = add(a, b)`, returning `{ a, b }`.
fn matchSignedAddOvf(f: *const F, id: Id) ?struct { a: Id, b: Id } {
    const xl, const xr = matchSignedOvfXors(f, id) orelse return null;
    const pairs = [_][2]Id{
        .{ xl.lhs, xr.lhs }, .{ xl.lhs, xr.rhs },
        .{ xl.rhs, xr.lhs }, .{ xl.rhs, xr.rhs },
    };
    for (pairs) |pair| {
        if (pair[0] != pair[1] or pair[0] >= f.insts.len) continue;
        const res = f.insts.get(pair[0]);
        if (res.op != .add or res.ty != .u64) continue;
        const oa = if (xl.lhs == pair[0]) xl.rhs else xl.lhs;
        const ob = if (xr.lhs == pair[0]) xr.rhs else xr.lhs;
        if ((res.lhs == oa and res.rhs == ob) or (res.lhs == ob and res.rhs == oa)) {
            return .{ .a = oa, .b = ob };
        }
    }
    return null;
}

/// Matches Rust's signed-sub overflow check `cmp_ule(MIN_I64, (a ^ res) & (a ^ b))`
/// where `res = sub(a, b)`, returning `{ a, b }`.
fn matchSignedSubOvf(f: *const F, id: Id) ?struct { a: Id, b: Id } {
    const xl, const xr = matchSignedOvfXors(f, id) orelse return null;
    inline for ([_][2]ssa.Inst{ .{ xl, xr }, .{ xr, xl } }) |ord| {
        const x_res = ord[0];
        const x_ab = ord[1];
        for ([_][2]Id{ .{ x_res.lhs, x_res.rhs }, .{ x_res.rhs, x_res.lhs } }) |cand| {
            const res_id = cand[0];
            const a_id = cand[1];
            if (res_id >= f.insts.len) continue;
            const res = f.insts.get(res_id);
            if (res.op != .sub or res.ty != .u64 or res.lhs != a_id) continue;
            if ((x_ab.lhs == a_id and x_ab.rhs == res.rhs) or (x_ab.rhs == a_id and x_ab.lhs == res.rhs)) {
                return .{ .a = a_id, .b = res.rhs };
            }
        }
    }
    return null;
}

/// Conservative signed interval `[lo, hi]` derived from `Fact`.
fn signedInterval(f: *const F, scope: Scope, block: u32, id: Id) ?struct { lo: i128, hi: i128 } {
    _ = f;
    const sf = scope.at(block, id);
    if (sf.smin == std.math.minInt(i64) and sf.smax == std.math.maxInt(i64)) return null;
    return .{ .lo = sf.smin, .hi = sf.smax };
}

/// Returns true iff `cond == truth` proves signed-add overflow check `q` is false (`0`).
fn impliedNoSignedAddOvf(f: *const F, cond: Id, truth: bool, q: Id) bool {
    const ovf = matchSignedAddOvf(f, q) orelse return false;
    const c_val = constOf(f, ovf.b) orelse constOf(f, ovf.a) orelse return false;
    const x_id = if (constOf(f, ovf.b) != null) ovf.a else ovf.b;
    const c_s: i64 = @bitCast(c_val);
    if (c_s <= 0) return false;
    if (cond >= f.insts.len) return false;
    const g = f.insts.get(cond);
    if (truth and g.op == .cmp_lt and g.lhs == x_id) {
        const b_val = constOf(f, g.rhs) orelse return false;
        const b_s: i64 = @bitCast(b_val);
        return @as(i128, b_s) - 1 + @as(i128, c_s) <= std.math.maxInt(i64);
    }
    if (truth and g.op == .cmp_le and g.lhs == x_id) {
        const b_val = constOf(f, g.rhs) orelse return false;
        const b_s: i64 = @bitCast(b_val);
        return @as(i128, b_s) + @as(i128, c_s) <= std.math.maxInt(i64);
    }
    return false;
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
                            } else if (impliedNoSignedAddOvf(f, cond, arm.truth, uid)) {
                                f.insts.set(uid, ssa.Inst.makeConst(tys[uid], 0));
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

const AccStep = struct {
    /// Maximum value of any non-`acc` reset branch (0 if `acc` is only incremented).
    base_max: u64 = 0,
    /// Maximum additive increment per iteration.
    step_max: u64 = 0,
};

/// Computes `{ base_max, step_max }` for a loop-carried unsigned state `acc`
/// where each iteration yields `<= max(acc, base_max) + step_max`.
fn accStepMax(f: *const F, facts: []const Fact, acc: Id, val: Id, depth: u8) ?AccStep {
    if (val == acc) return .{};
    if (depth == 0 or val >= f.insts.len) return null;
    const x = f.insts.get(val);
    switch (x.op) {
        .copy => return accStepMax(f, facts, acc, x.lhs, depth - 1),
        .add => {
            if (x.ty != .u64) return null;
            if (x.lhs == acc) return .{ .step_max = facts[x.rhs].umax };
            if (x.rhs == acc) return .{ .step_max = facts[x.lhs].umax };
            if (accStepMax(f, facts, acc, x.lhs, depth - 1)) |m1| {
                const s = std.math.add(u64, m1.step_max, facts[x.rhs].umax) catch return null;
                return .{ .base_max = m1.base_max, .step_max = s };
            }
            if (accStepMax(f, facts, acc, x.rhs, depth - 1)) |m1| {
                const s = std.math.add(u64, m1.step_max, facts[x.lhs].umax) catch return null;
                return .{ .base_max = m1.base_max, .step_max = s };
            }
            if (facts[val].umax < std.math.maxInt(u64)) return .{ .base_max = facts[val].umax };
            return null;
        },
        .select => {
            if (x.ty != .u64) return null;
            const m1 = accStepMax(f, facts, acc, x.rhs, depth - 1) orelse return null;
            const m2 = accStepMax(f, facts, acc, x.aux, depth - 1) orelse return null;
            return .{ .base_max = @max(m1.base_max, m2.base_max), .step_max = @max(m1.step_max, m2.step_max) };
        },
        .phi => {
            if (x.ty != .u64 or x.rhs == 0 or x.rhs > 8) return null;
            var best: AccStep = .{};
            for (f.phiArgsOf(val)) |inc| {
                const m = accStepMax(f, facts, acc, inc.value, depth - 1) orelse return null;
                best.base_max = @max(best.base_max, m.base_max);
                best.step_max = @max(best.step_max, m.step_max);
            }
            return best;
        },
        else => {
            if (facts[val].umax < std.math.maxInt(u64)) return .{ .base_max = facts[val].umax };
            return null;
        },
    }
}

const SignedDelta = struct { lo: i128 = 0, hi: i128 = 0 };

/// Computes `[lo, hi]` signed per-iteration delta added to `acc` along `val`.
fn accSignedStep(f: *const F, facts: []const Fact, acc: Id, val: Id, depth: u8) ?SignedDelta {
    if (val == acc) return .{};
    if (depth == 0 or val >= f.insts.len) return null;
    const x = f.insts.get(val);
    switch (x.op) {
        .copy => return accSignedStep(f, facts, acc, x.lhs, depth - 1),
        .add => {
            if (x.ty != .u64) return null;
            if (x.lhs == acc) {
                const fb = facts[x.rhs];
                if (fb.smin == std.math.minInt(i64) and fb.smax == std.math.maxInt(i64)) return null;
                return .{ .lo = fb.smin, .hi = fb.smax };
            }
            if (x.rhs == acc) {
                const fa = facts[x.lhs];
                if (fa.smin == std.math.minInt(i64) and fa.smax == std.math.maxInt(i64)) return null;
                return .{ .lo = fa.smin, .hi = fa.smax };
            }
            if (accSignedStep(f, facts, acc, x.lhs, depth - 1)) |d1| {
                const fb = facts[x.rhs];
                if (fb.smin == std.math.minInt(i64) and fb.smax == std.math.maxInt(i64)) return null;
                return .{ .lo = d1.lo + fb.smin, .hi = d1.hi + fb.smax };
            }
            if (accSignedStep(f, facts, acc, x.rhs, depth - 1)) |d1| {
                const fa = facts[x.lhs];
                if (fa.smin == std.math.minInt(i64) and fa.smax == std.math.maxInt(i64)) return null;
                return .{ .lo = d1.lo + fa.smin, .hi = d1.hi + fa.smax };
            }
            return null;
        },
        .select => {
            if (x.ty != .u64) return null;
            const d1 = accSignedStep(f, facts, acc, x.rhs, depth - 1) orelse return null;
            const d2 = accSignedStep(f, facts, acc, x.aux, depth - 1) orelse return null;
            return .{ .lo = @min(d1.lo, d2.lo), .hi = @max(d1.hi, d2.hi) };
        },
        .phi => {
            if (x.ty != .u64 or x.rhs == 0 or x.rhs > 8) return null;
            var best: ?SignedDelta = null;
            for (f.phiArgsOf(val)) |inc| {
                const d = accSignedStep(f, facts, acc, inc.value, depth - 1) orelse return null;
                best = if (best) |b| .{ .lo = @min(b.lo, d.lo), .hi = @max(b.hi, d.hi) } else d;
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
        .cmp_lt => if (a.smax < b.smin) true else if (a.smin >= b.smax) false else null,
        .cmp_le => if (a.smax <= b.smin) true else if (a.smin > b.smax) false else null,
        .adds_c => if (@as(u128, a.umax) + b.umax <= std.math.maxInt(u64)) false else if (@as(u128, a.umin) + b.umin > std.math.maxInt(u64)) true else null,
        .cmp_eq, .cmp_ne => blk: {
            if (a.umax < b.umin or b.umax < a.umin or a.smax < b.smin or b.smax < a.smin or (a.ones & b.zeros) != 0 or (a.zeros & b.ones) != 0) return op == .cmp_ne;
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
                    if (pat.source(id, u64)) |src| {
                        const sf = scope.at(block, src);
                        r.umin = @max(r.umin, @popCount(sf.ones));
                        r.umax = @min(r.umax, 64 - @popCount(sf.zeros));
                    }
                } else if (k == 24) {
                    const pat = bit_count.init(f);
                    if (pat.source(id, u32)) |src| {
                        const sf = scope.at(block, src);
                        r.umin = @max(r.umin, @popCount(@as(u32, @truncate(sf.ones))));
                        r.umax = @min(r.umax, 32 - @popCount(@as(u32, @truncate(sf.zeros))));
                    }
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
                const slo = @as(i128, a.smin) << k;
                const shi = @as(i128, a.smax) << k;
                if (slo >= std.math.minInt(i64) and shi <= std.math.maxInt(i64)) {
                    r.smin = @intCast(slo);
                    r.smax = @intCast(shi);
                }
            } else if (b.umax < 64 and (@as(u128, a.umax) << @intCast(b.umax)) <= std.math.maxInt(u64)) {
                r.umin = a.umin << @intCast(b.umin);
                r.umax = a.umax << @intCast(b.umax);
            }
        },
        .asr => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (b.umin == b.umax) {
                const k: u6 = @truncate(b.umin);
                r.smin = a.smin >> k;
                r.smax = a.smax >> k;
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
            const slo = @as(i128, a.smin) + b.smin;
            const shi = @as(i128, a.smax) + b.smax;
            if (slo >= std.math.minInt(i64) and shi <= std.math.maxInt(i64)) {
                r.smin = @intCast(slo);
                r.smax = @intCast(shi);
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
            const slo = @as(i128, a.smin) - b.smax;
            const shi = @as(i128, a.smax) - b.smin;
            if (slo >= std.math.minInt(i64) and shi <= std.math.maxInt(i64)) {
                r.smin = @intCast(slo);
                r.smax = @intCast(shi);
            }
            // Signed remainder `x - (x / D) * D` for positive constant D.
            if (x.rhs < f.insts.len and f.insts.items(.op)[x.rhs] == .mul) {
                const m = f.insts.get(x.rhs);
                const d_u = constOf(f, m.rhs) orelse constOf(f, m.lhs);
                if (d_u) |du| {
                    const q_id = if (constOf(f, m.rhs) != null) m.lhs else m.rhs;
                    if (du > 0 and du <= std.math.maxInt(i64) and q_id < f.insts.len and (f.insts.items(.op)[q_id] == .sdiv or f.insts.items(.op)[q_id] == .udiv)) {
                        const q = f.insts.get(q_id);
                        if (q.lhs == x.lhs and (constOf(f, q.rhs) orelse 0) == du) {
                            const d: i64 = @intCast(du);
                            const rlo: i64 = if (q.op == .udiv or a.smin >= 0) 0 else -(d - 1);
                            const rhi: i64 = if (q.op != .udiv and a.smax <= 0) 0 else d - 1;
                            r.smin = @max(r.smin, rlo);
                            r.smax = @min(r.smax, rhi);
                        }
                    }
                }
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
            if (!(a.smin == std.math.minInt(i64) and a.smax == std.math.maxInt(i64)) and
                !(b.smin == std.math.minInt(i64) and b.smax == std.math.maxInt(i64)))
            {
                const p1 = @as(i128, a.smin) * b.smin;
                const p2 = @as(i128, a.smin) * b.smax;
                const p3 = @as(i128, a.smax) * b.smin;
                const p4 = @as(i128, a.smax) * b.smax;
                const slo = @min(@min(p1, p2), @min(p3, p4));
                const shi = @max(@max(p1, p2), @max(p3, p4));
                if (slo >= std.math.minInt(i64) and shi <= std.math.maxInt(i64)) {
                    r.smin = @intCast(slo);
                    r.smax = @intCast(shi);
                }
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
        .sdiv => {
            if (x.ty != .u64) return .top;
            const a = scope.at(block, x.lhs);
            const b = scope.at(block, x.rhs);
            if (b.smin == b.smax and b.smin > 0) {
                r.smin = @divTrunc(a.smin, b.smin);
                r.smax = @divTrunc(a.smax, b.smin);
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
            if (x.lhs < f.insts.len) {
                const c = f.insts.get(x.lhs);
                // Unsigned min/max: select(a < b, a, b) or select(b < a, b, a).
                if ((c.op == .cmp_ult or c.op == .cmp_ule) and
                    ((c.lhs == x.rhs and c.rhs == x.aux) or (c.lhs == x.aux and c.rhs == x.rhs)))
                {
                    if (c.lhs == x.rhs) {
                        joined.umax = @min(fa.umax, fb.umax);
                    } else {
                        joined.umin = @max(fa.umin, fb.umin);
                    }
                    joined.tighten();
                } else if (c.op == .cmp_lt and c.lhs == x.aux and (constOf(f, c.rhs) orelse 1) == 0 and x.rhs < f.insts.len) {
                    // Euclidean remainder: select(rem < 0, rem + D, rem) -> [0, max(D - 1, rem.smax)].
                    const t_inst = f.insts.get(x.rhs);
                    if (t_inst.op == .add and t_inst.ty == .u64) {
                        const d_u = if (t_inst.lhs == x.aux) constOf(f, t_inst.rhs) else if (t_inst.rhs == x.aux) constOf(f, t_inst.lhs) else null;
                        if (d_u) |du| {
                            if (du > 0 and du <= std.math.maxInt(i64)) {
                                const d: i64 = @intCast(du);
                                if (@as(i128, fb.smin) + @as(i128, d) >= 0) {
                                    joined.smin = 0;
                                    joined.smax = @max(d - 1, fb.smax);
                                    joined.umin = 0;
                                    joined.umax = @intCast(joined.smax);
                                    joined.tighten();
                                }
                            }
                        }
                    }
                } else if ((c.op == .cmp_ult or c.op == .cmp_ule) and c.lhs < f.insts.len) {
                    // Range-conditioned select: refine `v < C` (true arm) and `v >= C` (false arm)
                    // through simple constant-offset arms `v + K` or `v - K`.
                    if (constOf(f, c.rhs)) |bound| {
                        const v = c.lhs;
                        const vf = scope.at(block, v);
                        const t_max = if (c.op == .cmp_ult) bound -| 1 else bound;
                        const f_min = if (c.op == .cmp_ult) bound else bound +| 1;
                        if (t_max < vf.umax or f_min > vf.umin) {
                            var vt = vf;
                            vt.umax = @min(vt.umax, t_max);
                            var vf_arm = vf;
                            vf_arm.umin = @max(vf_arm.umin, f_min);
                            const refineArm = struct {
                                fn eval(func: *const F, arm_id: Id, target: Id, tf: Fact, fallback: Fact) Fact {
                                    if (arm_id == target) {
                                        var res = tf;
                                        res.tighten();
                                        return res;
                                    }
                                    if (arm_id >= func.insts.len) return fallback;
                                    const ai = func.insts.get(arm_id);
                                    if (ai.ty != .u64) return fallback;
                                    if (ai.op == .add) {
                                        const k = if (ai.lhs == target) constOf(func, ai.rhs) else if (ai.rhs == target) constOf(func, ai.lhs) else null;
                                        if (k) |kv| if (@as(u128, tf.umax) + kv <= std.math.maxInt(u64) and tf.umin <= tf.umax) {
                                            var res = Fact{ .umin = tf.umin + kv, .umax = tf.umax + kv };
                                            res.tighten();
                                            return res;
                                        };
                                    } else if (ai.op == .sub and ai.lhs == target) {
                                        if (constOf(func, ai.rhs)) |kv| if (tf.umin >= kv and tf.umin <= tf.umax) {
                                            var res = Fact{ .umin = tf.umin - kv, .umax = tf.umax - kv };
                                            res.tighten();
                                            return res;
                                        };
                                    }
                                    return fallback;
                                }
                            }.eval;
                            const ra = if (vt.umin <= vt.umax) refineArm(f, x.rhs, v, vt, fa) else fa;
                            const rb = if (vf_arm.umin <= vf_arm.umax) refineArm(f, x.aux, v, vf_arm, fb) else fb;
                            joined = Fact.join(ra, rb);
                            joined.tighten();
                        }
                    }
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

/// Find `(m, s)` with `m <= u32::MAX` and `m * max_x <= u64::MAX` such that
/// `(x * m) >> s == x / d` for every `0 <= x <= max_x`, replacing a slow
/// 64x64 high multiply (`umulh`) with a single `mul` + `lsr`.
pub fn narrowMagicDiv(max_x: u64, d: u64) ?struct { mul: u64, shift: u6 } {
    if (d <= 1 or std.math.isPowerOfTwo(d) or max_x == 0 or max_x > std.math.maxInt(u32)) return null;
    var s: u7 = 1;
    while (s <= 63) : (s += 1) {
        const two_s: u128 = @as(u128, 1) << @intCast(s);
        const m: u128 = (two_s + d - 1) / d;
        if (m > std.math.maxInt(u32)) return null;
        const err: u128 = m * d - two_s;
        if (err * max_x < two_s and m * max_x <= std.math.maxInt(u64)) {
            return .{ .mul = @intCast(m), .shift = @intCast(s) };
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
    stride: u64,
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
    if (guard.op != .cmp_ult and guard.op != .cmp_ule and guard.op != .cmp_lt and guard.op != .cmp_le) return null;
    const signed = guard.op == .cmp_lt or guard.op == .cmp_le;
    const tested = guard.lhs;
    if (tested >= f.insts.len) return null;
    var iv = tested;
    var mask: u64 = if (signed) std.math.maxInt(i64) else std.math.maxInt(u64);
    const test_value = f.insts.get(tested);
    if (!signed and test_value.op == .bit_and) {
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
    var stride: u64 = 0;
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
            if (other >= f.insts.len or f.insts.items(.op)[other] != .const_u64) return null;
            const k = f.constValueAt(other);
            if (k == 0 or k > 16) return null;
            if (stride == 0) stride = k else if (stride != k) return null;
            back_count += 1;
        }
    }
    if (pre == NONE or back_count == 0 or stride == 0) return null;
    return .{
        .header = h,
        .iv = iv,
        .tested = tested,
        .mask = mask,
        .stride = stride,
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
    if (limit == std.math.maxInt(u64) or init.umax > limit or limit > l.mask -| (l.stride - 1)) return;
    const inclusive = l.predicate == .cmp_ule or l.predicate == .cmp_le;
    const last = if (inclusive) limit else limit -| 1;
    const header_max = std.math.add(u64, last, l.stride) catch return;
    if (header_max > l.mask) return;
    var header: Fact = .{ .umin = init.umin, .umax = header_max };
    header.tighten();
    facts[l.iv] = header;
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
        var base_max: u64 = 0;
        var max_step: u64 = 0;
        var ok_u = true;
        var s_delta: ?SignedDelta = null;
        var ok_s = true;
        for (args) |inc| {
            if (inc.block == l.pre) {
                if (acc_init_id != NONE) {
                    ok_u = false;
                    ok_s = false;
                    break;
                }
                acc_init_id = inc.value;
            } else {
                if (ok_u) {
                    if (accStepMax(f, facts, pid, inc.value, 4)) |st| {
                        base_max = @max(base_max, st.base_max);
                        max_step = @max(max_step, st.step_max);
                    } else ok_u = false;
                }
                if (ok_s) {
                    if (accSignedStep(f, facts, pid, inc.value, 4)) |sd| {
                        s_delta = if (s_delta) |prev| .{ .lo = @min(prev.lo, sd.lo), .hi = @max(prev.hi, sd.hi) } else sd;
                    } else ok_s = false;
                }
            }
        }
        if (acc_init_id == NONE) continue;
        const acc_init = facts[acc_init_id];
        if (ok_u and max_step != std.math.maxInt(u64) and base_max != std.math.maxInt(u64)) {
            const seed: u64 = @max(acc_init.umax, base_max);
            const total: u128 = @as(u128, seed) + trips * @as(u128, max_step);
            if (total <= std.math.maxInt(u64)) {
                var acc_f = Fact{ .umin = if (base_max == 0) acc_init.umin else 0, .umax = @intCast(total) };
                acc_f.tighten();
                facts[pid] = acc_f;
                const before_last: u64 = if (trips == 0) seed else acc_f.umax - max_step;
                try body_bounds.append(scratch, .{ .body = l.body, .val = pid, .umax = before_last });
                continue;
            }
        }
        if (ok_s) if (s_delta) |sd| {
            const trips_s: i128 = @intCast(@min(trips, @as(u128, std.math.maxInt(i64))));
            const slo = @as(i128, acc_init.smin) + trips_s * @min(@as(i128, 0), sd.lo);
            const shi = @as(i128, acc_init.smax) + trips_s * @max(@as(i128, 0), sd.hi);
            if (slo >= std.math.minInt(i64) and shi <= std.math.maxInt(i64)) {
                var acc_f = Fact{ .smin = @intCast(slo), .smax = @intCast(shi) };
                acc_f.tighten();
                facts[pid] = acc_f;
            }
        };
    }
}

/// Phase 2 & 3: Global interval + known-bits analysis and simplification.
fn narrow(a: A, f: *F, scratch: A, lower_div: bool) !bool {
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
    for (0..4) |round| {
        bounds.clearRetainingCapacity();
        for (loops.items) |loop| try proveInduction(loop, facts, &bounds, scratch);
        scope.bounds = bounds.items;
        scope.propagate(f);
        if (round != 0) {
            for (loops.items) |loop| try proveAccumulators(loop, f, facts, &bounds, scratch);
        }
    }
    scope.bounds = bounds.items;
    return simplify(a, f, scratch, scope, lower_div);
}

fn provenResult(f: *const F, scope: Scope, block: u32, id: Id) ?ssa.Inst {
    const x = f.insts.get(id);
    switch (x.op) {
        .bit_and => {
            if (x.ty != .u64 or f.insts.items(.ty)[x.lhs] != x.ty or f.insts.items(.op)[x.rhs] != .const_u64) return null;
            const mask = f.constValueAt(x.rhs);
            const zeros = scope.at(block, x.lhs).zeros;
            if (zeros | mask == std.math.maxInt(u64)) {
                return .{ .op = .copy, .ty = x.ty, .lhs = x.lhs };
            }
            if ((zeros | ~mask) == std.math.maxInt(u64)) {
                return ssa.Inst.makeConst(x.ty, 0);
            }
            const inner = f.insts.get(x.lhs);
            if (inner.op == .bit_or and inner.ty == .u64) {
                if ((scope.at(block, inner.lhs).zeros | ~mask) == std.math.maxInt(u64)) {
                    return .{ .op = .bit_and, .ty = x.ty, .lhs = inner.rhs, .rhs = x.rhs };
                }
                if ((scope.at(block, inner.rhs).zeros | ~mask) == std.math.maxInt(u64)) {
                    return .{ .op = .bit_and, .ty = x.ty, .lhs = inner.lhs, .rhs = x.rhs };
                }
            }
            // bit_and(lsr(bit_or(a, b), K), mask): drop arm whose shifted bits are 0 under mask.
            if (inner.op == .lsr and inner.ty == .u64 and f.insts.items(.op)[inner.rhs] == .const_u64) {
                const k_u = f.constValueAt(inner.rhs);
                if (k_u < 64 and inner.lhs < f.insts.len and f.insts.items(.op)[inner.lhs] == .bit_or) {
                    const k: u6 = @intCast(k_u);
                    const bo = f.insts.get(inner.lhs);
                    const shift_zeros_a = (scope.at(block, bo.lhs).zeros >> k) | (if (k == 0) 0 else ~(@as(u64, std.math.maxInt(u64)) >> k));
                    const shift_zeros_b = (scope.at(block, bo.rhs).zeros >> k) | (if (k == 0) 0 else ~(@as(u64, std.math.maxInt(u64)) >> k));
                    if ((shift_zeros_a | ~mask) == std.math.maxInt(u64)) {
                        if (bo.rhs < f.insts.len and f.insts.items(.op)[bo.rhs] == .shl and (constOf(f, f.insts.get(bo.rhs).rhs) orelse 64) == k_u) {
                            return .{ .op = .bit_and, .ty = x.ty, .lhs = f.insts.get(bo.rhs).lhs, .rhs = x.rhs };
                        }
                    } else if ((shift_zeros_b | ~mask) == std.math.maxInt(u64)) {
                        if (bo.lhs < f.insts.len and f.insts.items(.op)[bo.lhs] == .shl and (constOf(f, f.insts.get(bo.lhs).rhs) orelse 64) == k_u) {
                            return .{ .op = .bit_and, .ty = x.ty, .lhs = f.insts.get(bo.lhs).lhs, .rhs = x.rhs };
                        }
                    }
                }
            }
            return null;
        },
        .lsr => {
            if (x.ty != .u64 or f.insts.items(.op)[x.rhs] != .const_u64) return null;
            const k_u = f.constValueAt(x.rhs);
            if (k_u == 0 or k_u >= 64) return null;
            const k: u6 = @intCast(k_u);
            const inner = f.insts.get(x.lhs);
            if (inner.op == .bit_or and inner.ty == .u64) {
                const hi_mask: u64 = ~@as(u64, 0) << k;
                if ((scope.at(block, inner.lhs).zeros & hi_mask) == hi_mask) {
                    return .{ .op = .lsr, .ty = x.ty, .lhs = inner.rhs, .rhs = x.rhs };
                }
                if ((scope.at(block, inner.rhs).zeros & hi_mask) == hi_mask) {
                    return .{ .op = .lsr, .ty = x.ty, .lhs = inner.lhs, .rhs = x.rhs };
                }
            }
            if (inner.op == .shl and inner.ty == .u64 and (constOf(f, inner.rhs) orelse 64) == k_u) {
                const keep_mask: u64 = (@as(u64, 1) << @intCast(64 - k_u)) - 1;
                if ((scope.at(block, inner.lhs).zeros | keep_mask) == std.math.maxInt(u64)) {
                    return .{ .op = .copy, .ty = x.ty, .lhs = inner.lhs };
                }
            }
            return null;
        },
        .shl => {
            if (x.ty != .u64 or f.insts.items(.op)[x.rhs] != .const_u64) return null;
            const k_u = f.constValueAt(x.rhs);
            if (k_u == 0 or k_u >= 64) return null;
            const inner = f.insts.get(x.lhs);
            if (inner.op == .bit_or and inner.ty == .u64) {
                const lo_mask: u64 = (@as(u64, 1) << @intCast(64 - k_u)) - 1;
                if ((scope.at(block, inner.lhs).zeros & lo_mask) == lo_mask) {
                    return .{ .op = .shl, .ty = x.ty, .lhs = inner.rhs, .rhs = x.rhs };
                }
                if ((scope.at(block, inner.rhs).zeros & lo_mask) == lo_mask) {
                    return .{ .op = .shl, .ty = x.ty, .lhs = inner.lhs, .rhs = x.rhs };
                }
            }
            return null;
        },
        .asr => {
            if (x.ty != .u64 or (constOf(f, x.rhs) orelse 0) != 32) return null;
            const inner = f.insts.get(x.lhs);
            if (inner.op == .shl and inner.ty == .u64 and (constOf(f, inner.rhs) orelse 0) == 32) {
                const yf = scope.at(block, inner.lhs);
                if (yf.smin >= std.math.minInt(i32) and yf.smax <= std.math.maxInt(i32)) {
                    return .{ .op = .copy, .ty = x.ty, .lhs = inner.lhs };
                }
            }
            return null;
        },
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le, .cmp_eq, .cmp_ne, .umulh, .adds_c, .subs_b => {
            const result = evalInst(f, scope, block, id);
            if (result.umin == result.umax) return ssa.Inst.makeConst(x.ty, result.umin);
            // Rust emits `cmp_ne(smulh(a, b), asr(mul(a, b), 63))` for signed mul overflow.
            if (x.op == .cmp_ne) {
                const l = f.insts.get(x.lhs);
                const r = f.insts.get(x.rhs);
                const pair = if (l.op == .smulh and r.op == .asr) .{ l, r } else if (r.op == .smulh and l.op == .asr) .{ r, l } else null;
                if (pair) |p| {
                    const sm = p[0];
                    const sh = p[1];
                    if ((constOf(f, sh.rhs) orelse 0) == 63 and sh.lhs < f.insts.len) {
                        const m = f.insts.get(sh.lhs);
                        if (m.op == .mul and ((m.lhs == sm.lhs and m.rhs == sm.rhs) or (m.lhs == sm.rhs and m.rhs == sm.lhs))) {
                            if (signedInterval(f, scope, block, sm.lhs)) |ia| {
                                if (signedInterval(f, scope, block, sm.rhs)) |ib| {
                                    const p1 = ia.lo * ib.lo;
                                    const p2 = ia.lo * ib.hi;
                                    const p3 = ia.hi * ib.lo;
                                    const p4 = ia.hi * ib.hi;
                                    const lo = @min(@min(p1, p2), @min(p3, p4));
                                    const hi = @max(@max(p1, p2), @max(p3, p4));
                                    if (lo >= std.math.minInt(i64) and hi <= std.math.maxInt(i64)) {
                                        return ssa.Inst.makeConst(x.ty, 0);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Rust emits `cmp_ule(MIN_I64, (a ^ r) & (b ^ r))` for signed add overflow
            // and `cmp_ule(MIN_I64, (a ^ r) & (a ^ b))` for signed sub overflow.
            if (x.op == .cmp_ule) {
                if (matchSignedAddOvf(f, id)) |ovf| {
                    if (signedInterval(f, scope, block, ovf.a)) |ia| {
                        if (signedInterval(f, scope, block, ovf.b)) |ib| {
                            if (ia.lo + ib.lo >= std.math.minInt(i64) and ia.hi + ib.hi <= std.math.maxInt(i64)) {
                                return ssa.Inst.makeConst(x.ty, 0);
                            }
                        }
                    }
                }
                if (matchSignedSubOvf(f, id)) |ovf| {
                    if (signedInterval(f, scope, block, ovf.a)) |ia| {
                        if (signedInterval(f, scope, block, ovf.b)) |ib| {
                            if (ia.lo - ib.hi >= std.math.minInt(i64) and ia.hi - ib.lo <= std.math.maxInt(i64)) {
                                return ssa.Inst.makeConst(x.ty, 0);
                            }
                        }
                    }
                }
            }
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
    if ((div.ty != .u64 and div.ty != .u32) or f.insts.items(.op)[div.rhs] != .const_u64) return false;
    const d = f.constValueAt(div.rhs);
    if (d <= 1 or std.math.isPowerOfTwo(d)) return false;
    const max = scope.at(block, div.lhs).umax;
    if (narrowMagicDiv(max, d)) |magic| {
        const mul_c = try plan.emit(ssa.Inst.makeConst(div.ty, magic.mul));
        const product = try plan.emit(.{ .op = .mul, .ty = div.ty, .lhs = div.lhs, .rhs = mul_c });
        const shift_c = try plan.emit(ssa.Inst.makeConst(div.ty, magic.shift));
        _ = try plan.emit(.{ .op = .lsr, .ty = div.ty, .lhs = product, .rhs = shift_c });
        try plan.stage(id, .replace);
        return true;
    }
    // Even divisors: x / (odd * 2^tz) == (x >> tz) / odd, which shrinks both the
    // dividend range and divisor so a single `mul` + `lsr` suffices.
    const tz: u6 = @intCast(@ctz(d));
    if (tz != 0) {
        const odd = d >> tz;
        if (narrowMagicDiv(max >> tz, odd)) |magic| {
            const tz_c = try plan.emit(ssa.Inst.makeConst(div.ty, tz));
            const pre = try plan.emit(.{ .op = .lsr, .ty = div.ty, .lhs = div.lhs, .rhs = tz_c });
            const mul_c = try plan.emit(ssa.Inst.makeConst(div.ty, magic.mul));
            const product = try plan.emit(.{ .op = .mul, .ty = div.ty, .lhs = pre, .rhs = mul_c });
            const shift_c = try plan.emit(ssa.Inst.makeConst(div.ty, magic.shift));
            _ = try plan.emit(.{ .op = .lsr, .ty = div.ty, .lhs = product, .rhs = shift_c });
            try plan.stage(id, .replace);
            return true;
        }
    }
    return false;
}

/// Exact division cancellation: `(x * A) /_u B => x * (A / B)` when `B > 0`,
/// `A % B == 0`, and `x * A` is proven not to wrap in 64-bit unsigned arithmetic.
fn rewriteExactMulDiv(plan: *Plan, f: *const F, scope: Scope, block: u32, id: Id) !bool {
    const div = f.insts.get(id);
    if (div.op != .udiv or div.ty != .u64 or f.insts.items(.op)[div.rhs] != .const_u64) return false;
    const d = f.constValueAt(div.rhs);
    if (d <= 1 or div.lhs >= f.insts.len) return false;
    const m = f.insts.get(div.lhs);
    if (m.op != .mul or m.ty != .u64) return false;
    const x, const a = if (constOf(f, m.rhs)) |kv|
        .{ m.lhs, kv }
    else if (constOf(f, m.lhs)) |kv|
        .{ m.rhs, kv }
    else
        return false;
    if (a == 0 or a % d != 0) return false;
    const xf = scope.at(block, x);
    if (@as(u128, xf.umax) * a > std.math.maxInt(u64)) return false;
    const k = a / d;
    if (k == 1) {
        _ = try plan.emit(.{ .op = .copy, .ty = .u64, .lhs = x });
    } else {
        const kc = try plan.emit(ssa.Inst.makeConst(.u64, k));
        _ = try plan.emit(.{ .op = .mul, .ty = .u64, .lhs = x, .rhs = kc });
    }
    try plan.stage(id, .replace);
    return true;
}

/// Bounded signed Euclidean division / remainder:
/// Given `q = sdiv(x, D)`, `rem = sub(x, mul(q, D))`, `neg = cmp_lt(rem, 0)`:
/// - `select(neg, sub(q, 1), q)` == `udiv(x + k*D, D) - k`
/// - `select(neg, add(rem, D), rem)` == `(x + k*D) - udiv(x + k*D, D) * D`
/// where `k = ceil(-smin(x) / D)` and `x + k*D` is proven non-negative and <= u64::MAX.
fn rewriteBoundedEuclid(plan: *Plan, f: *const F, scope: Scope, block: u32, id: Id) !bool {
    const sel = f.insts.get(id);
    if (sel.op != .select or sel.ty != .u64) return false;
    if (sel.lhs >= f.insts.len or sel.rhs >= f.insts.len or sel.aux >= f.insts.len) return false;
    const cmp = f.insts.get(sel.lhs);
    if (cmp.op != .cmp_lt or (constOf(f, cmp.rhs) orelse 1) != 0) return false;
    const rem_id = cmp.lhs;
    if (rem_id >= f.insts.len) return false;
    const rem = f.insts.get(rem_id);
    if (rem.op != .sub or rem.ty != .u64 or rem.rhs >= f.insts.len) return false;
    const prod = f.insts.get(rem.rhs);
    if (prod.op != .mul or prod.ty != .u64) return false;
    const q_id, const d = if (constOf(f, prod.rhs)) |dv|
        .{ prod.lhs, dv }
    else if (constOf(f, prod.lhs)) |dv|
        .{ prod.rhs, dv }
    else
        return false;
    if (d <= 1 or d > std.math.maxInt(i64) or q_id >= f.insts.len) return false;
    const q = f.insts.get(q_id);
    if (q.op != .sdiv or q.ty != .u64 or q.lhs != rem.lhs or (constOf(f, q.rhs) orelse 0) != d) return false;

    const x_id = rem.lhs;
    const xf = scope.at(block, x_id);
    if (xf.smin >= 0 or xf.smin == std.math.minInt(i64)) return false;
    const neg_min: u64 = @intCast(-xf.smin);
    const k: u64 = (neg_min - 1) / d + 1;
    const shift_u128: u128 = @as(u128, k) * d;
    if (shift_u128 > std.math.maxInt(u64)) return false;
    const max_shifted: i128 = @as(i128, xf.smax) + @as(i128, @intCast(shift_u128));
    if (max_shifted < 0 or max_shifted > std.math.maxInt(u64)) return false;

    const t_inst = f.insts.get(sel.rhs);
    const is_quot = sel.aux == q_id and t_inst.op == .sub and t_inst.ty == .u64 and t_inst.lhs == q_id and (constOf(f, t_inst.rhs) orelse 0) == 1;
    const is_rem = sel.aux == rem_id and t_inst.op == .add and t_inst.ty == .u64 and
        ((t_inst.lhs == rem_id and (constOf(f, t_inst.rhs) orelse 0) == d) or
            (t_inst.rhs == rem_id and (constOf(f, t_inst.lhs) orelse 0) == d));
    if (!is_quot and !is_rem) return false;

    const shift_c = try plan.emit(ssa.Inst.makeConst(.u64, @intCast(shift_u128)));
    const shifted = try plan.emit(.{ .op = .add, .ty = .u64, .lhs = x_id, .rhs = shift_c });
    const d_c = try plan.emit(ssa.Inst.makeConst(.u64, d));
    const q_u = try plan.emit(.{ .op = .udiv, .ty = .u64, .lhs = shifted, .rhs = d_c });
    if (is_quot) {
        const k_c = try plan.emit(ssa.Inst.makeConst(.u64, k));
        _ = try plan.emit(.{ .op = .sub, .ty = .u64, .lhs = q_u, .rhs = k_c });
    } else {
        const back = try plan.emit(.{ .op = .mul, .ty = .u64, .lhs = q_u, .rhs = d_c });
        _ = try plan.emit(.{ .op = .sub, .ty = .u64, .lhs = shifted, .rhs = back });
    }
    try plan.stage(id, .replace);
    return true;
}

/// For any single-use `phi` consumed solely by `bit_and(phi, mask)`, simplify
/// incoming edges whose bits under `mask` are provably zero (e.g., packed enum
/// payloads in upper bytes when only the low-byte discriminant is inspected).
fn simplifyMaskedPhis(f: *F, scope: Scope, scratch: A) !bool {
    const n = f.insts.len;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);

    var zero_id: Id = NONE;
    const entry = f.blocks.items[0];
    for (entry.inst_start + 1..entry.inst_end) |i| {
        if (ops[i] == .const_u64 and tys[i] == .u64 and f.constValueAt(@intCast(i)) == 0) {
            zero_id = @intCast(i);
            break;
        }
    }

    const uses = try scratch.alloc(u32, n);
    defer scratch.free(uses);
    @memset(uses, 0);
    for (scope.tree.rpo_order) |b| {
        const blk = f.blocks.items[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |u| {
                if (u.value < n) uses[u.value] +|= 1;
            }
        }
    }

    var changed = false;
    for (scope.tree.rpo_order) |b| {
        const blk = f.blocks.items[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            if (ops[i] != .bit_and or tys[i] != .u64) continue;
            const l = lhss[i];
            const r = rhss[i];
            if (l >= n or r >= n or ops[l] != .phi or ops[r] != .const_u64 or uses[l] != 1) continue;
            const mask = f.constValueAt(r);
            const start = lhss[l];
            const len = rhss[l];
            for (f.phi_incomings.items[start..][0..len]) |*inc| {
                const v = inc.value;
                if (v >= n) continue;
                if ((scope.facts[v].zeros | ~mask) == std.math.maxInt(u64)) {
                    if (zero_id != NONE and v != zero_id) {
                        inc.value = zero_id;
                        changed = true;
                    }
                } else if (ops[v] == .bit_or and tys[v] == .u64) {
                    const a = lhss[v];
                    const c = rhss[v];
                    if (c < n and (scope.facts[c].zeros | ~mask) == std.math.maxInt(u64)) {
                        inc.value = a;
                        changed = true;
                    } else if (a < n and (scope.facts[a].zeros | ~mask) == std.math.maxInt(u64)) {
                        inc.value = c;
                        changed = true;
                    }
                }
            }
        }
    }
    return changed;
}

fn rewriteMaskedShift(plan: *Plan, f: *const F, scope: Scope, block: u32, id: Id) !bool {
    const x = f.insts.get(id);
    if (x.op != .bit_and or x.ty != .u64 or f.insts.items(.op)[x.rhs] != .const_u64) return false;
    const mask = f.constValueAt(x.rhs);
    if (x.lhs >= f.insts.len) return false;
    const inner = f.insts.get(x.lhs);
    if (inner.op != .lsr or inner.ty != .u64 or f.insts.items(.op)[inner.rhs] != .const_u64) return false;
    const k_u = f.constValueAt(inner.rhs);
    if (k_u == 0 or k_u >= 64 or inner.lhs >= f.insts.len or f.insts.items(.op)[inner.lhs] != .bit_or) return false;
    const k: u6 = @intCast(k_u);
    const bo = f.insts.get(inner.lhs);
    const shift_zeros_a = (scope.at(block, bo.lhs).zeros >> k) | ~(@as(u64, std.math.maxInt(u64)) >> k);
    const shift_zeros_b = (scope.at(block, bo.rhs).zeros >> k) | ~(@as(u64, std.math.maxInt(u64)) >> k);
    const kept: Id = if ((shift_zeros_a | ~mask) == std.math.maxInt(u64))
        bo.rhs
    else if ((shift_zeros_b | ~mask) == std.math.maxInt(u64))
        bo.lhs
    else
        return false;
    const shifted = try plan.emit(.{ .op = .lsr, .ty = .u64, .lhs = kept, .rhs = inner.rhs });
    _ = try plan.emit(.{ .op = .bit_and, .ty = .u64, .lhs = shifted, .rhs = x.rhs });
    try plan.stage(id, .replace);
    return true;
}

fn simplify(a: A, f: *F, scratch: A, scope: Scope, lower_div: bool) !bool {
    var changed = try simplifyMaskedPhis(f, scope, scratch);
    var plan = Plan{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (scope.tree.rpo_order) |b| {
        const blk = f.blocks.items[b];
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const id: Id = @intCast(i);
            if (f.insts.items(.op)[i] == .sdiv) {
                const div = f.insts.get(id);
                if (div.ty == .u64 and scope.at(b, div.lhs).smin >= 0 and scope.at(b, div.rhs).smin > 0) {
                    f.insts.items(.op)[i] = .udiv;
                    changed = true;
                }
            } else if (f.insts.items(.op)[i] == .cmp_lt or f.insts.items(.op)[i] == .cmp_le) {
                const cmp = f.insts.get(id);
                if (scope.at(b, cmp.lhs).smin >= 0 and scope.at(b, cmp.rhs).smin >= 0) {
                    f.insts.items(.op)[i] = if (cmp.op == .cmp_lt) .cmp_ult else .cmp_ule;
                    changed = true;
                }
            }
            if (f.insts.items(.op)[i] == .udiv) {
                if (try rewriteExactMulDiv(&plan, f, scope, b, id)) {
                    changed = true;
                } else if (lower_div and try rewriteDivision(&plan, f, scope, b, id)) {
                    changed = true;
                }
            } else if (provenResult(f, scope, b, id)) |result| {
                f.insts.set(id, result);
                changed = true;
            } else if (try rewriteBoundedEuclid(&plan, f, scope, b, id)) {
                changed = true;
            } else if (try rewriteMaskedShift(&plan, f, scope, b, id)) {
                changed = true;
            }
        }
    }

    if (plan.edits.items.len != 0) {
        _ = try plan.commit(a, f);
    }
    return changed;
}

pub fn runWithDiv(a: A, f: *F, scratch: A, lower_div: bool) !bool {
    const c1 = try correlate(a, f, scratch);
    const c2 = try narrow(a, f, scratch, lower_div);
    return c1 or c2;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    return runWithDiv(a, f, scratch, true);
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
    // 32-bit range divisors (calendar / time scale) fit in one mul + lsr.
    for ([_]struct { max: u64, d: u64 }{
        .{ .max = 146099, .d = 1461 },
        .{ .max = 86399, .d = 3600 },
        .{ .max = 56_250_168, .d = 675 },
    }) |case| {
        const m = narrowMagicDiv(case.max, case.d).?;
        for ([_]u64{ 0, 1, case.d - 1, case.d, case.d + 1, case.max / 2, case.max - 1, case.max }) |x| {
            try t.expectEqual(x / case.d, (x * m.mul) >> m.shift);
        }
    }
}

test "range lowers bounded signed Euclidean division, exact mul-div cancellation, and select arm bounds" {
    const t = std.testing;
    const a = t.allocator;
    // 1. Bounded signed Euclidean division + exact mul/div cancellation.
    {
        var b = try ssa.SsaBuilder.init(a, "euclid", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const raw = try b.param(0);
        // x in [0, 1000] -> y = x * 120 - 6000 in [-6000, 114000]
        const x = try b.bitAnd(raw, try b.constU64(1023));
        const y = try b.sub(try b.mul(x, try b.constU64(120)), try b.constU64(6000));
        const d = try b.constU64(60);
        const q = try b.sdiv(y, d);
        const rem = try b.sub(y, try b.mul(q, d));
        const neg = try b.cmp(.cmp_lt, rem, try b.constU64(0));
        const q_euc = try b.select(.u64, neg, try b.sub(q, try b.constU64(1)), q);
        try b.ret(q_euc);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try @import("validate.zig").validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        // Both sdiv and select must be eliminated (y + 6000 = x * 120, / 60 = x * 2, - 100).
        try t.expect(std.mem.findScalar(Op, ops, .sdiv) == null);
        try t.expect(std.mem.findScalar(Op, ops, .udiv) == null);
        try t.expect(std.mem.findScalar(Op, ops, .select) == null);
    }
    // 2. Range-conditioned select arm refinement eliminates redundant low-byte mask.
    {
        var b = try ssa.SsaBuilder.init(a, "sel_bound", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mp = try b.bitAnd(try b.param(0), try b.constU64(15));
        const lt = try b.cmp(.cmp_ult, mp, try b.constU64(10));
        const month = try b.select(.u64, lt, try b.add(mp, try b.constU64(3)), try b.sub(mp, try b.constU64(9)));
        try b.ret(try b.bitAnd(month, try b.constU64(255)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try run(a, &f, a);
        try @import("validate.zig").validateFunc(a, &f, null);
        // Only the input mask `& 15` should remain; `& 255` is proven redundant.
        try t.expectEqual(@as(usize, 1), std.mem.countScalar(Op, f.insts.items(.op), .bit_and));
    }
}
