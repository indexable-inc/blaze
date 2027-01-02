//! Uses what is known at each place. One walk over the dominator tree asks `facts.zig` for every value, and puts
//! what is decided in place of what computes it: comparisons, masks, arms of a `select`, inputs of a phi, branches.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const cost = @import("cost.zig");
const Address = @import("address.zig");
const facts = @import("facts.zig");
const induction = @import("induction.zig");
const Plan = @import("rewrite.zig");
const divide = @import("divide.zig");
const sink = @import("sink.zig");
const thread = @import("thread.zig");
const runs = @import("../passes.zig").runs;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const math = std.math;
const full = math.maxInt(u64);

/// Whether anything changed. The function has no dead edge afterwards. The `last` round also takes divisions apart.
pub fn run(a: A, f: *F, scratch: A, last: bool) !bool {
    if (f.blocks.items.len == 0 or f.insts.len > cost.flow_insts or keepsBounds()) return false;
    var tree = try ssa.computeDominators(scratch, f);
    defer tree.deinit(scratch);
    const sunk = runs(.sinking) and try sink.run(a, f, &tree, scratch);
    var w: Walk = .{
        .f = f,
        .s = try facts.init(scratch, f, &tree),
        .plan = .{ .a = scratch, .base = f.insts.len },
        .last = last,
    };
    w.s.scoped = true;
    defer w.deinit(scratch);
    const order = try scratch.alloc(Block, tree.rpo_order.len);
    defer scratch.free(order);
    for (tree.rpo_order) |b| order[tree.tin[b]] = b;
    var open: std.ArrayList(struct { last: u32, before: facts.Mark }) = .empty;
    defer open.deinit(scratch);
    for (order, 0..) |b, at| {
        while (open.items.len != 0 and open.getLast().last < at) w.s.leave(open.pop().?.before);
        try open.append(scratch, .{ .last = tree.tout[b], .before = w.s.mark() });
        try w.block(b);
    }
    try w.publish(a);
    // Copies are only made in a graph without dead edges.
    const threaded = runs(.threading) and
        !w.edges and
        w.ways.items.len != 0 and
        try thread.run(a, f, &tree, w.ways.items, last, scratch);
    if (w.edges or threaded) _ = try cfg.simplify(a, f, scratch, null);
    if (sunk or w.changed or w.edges or threaded) return true;
    // Nothing moved, so what the walk settled is about the function as it is.
    return runs(.wanted_bits) and try @import("wanted.zig").run(a, f, w.s.settled, order, scratch);
}

/// A build that shows which checks cost what leaves them all in.
fn keepsBounds() bool {
    const root = @import("root");
    return @hasDecl(root, "keep_bounds") and root.keep_bounds;
}

const Walk = struct {
    f: *F,
    s: facts.Store,
    plan: Plan,
    last: bool,
    /// Constants that this pass puts at the start of the function.
    constants: std.AutoHashMapUnmanaged(u64, Id) = .empty,
    /// Uses that get a constant. The walk goes on with the values, whose definitions say more.
    decided: std.ArrayList(struct { user: Id, input: ssa.Operand, constant: Id }) = .empty,
    /// Where the way into a block decides its branch.
    ways: std.ArrayList(thread.Way) = .empty,
    changed: bool = false,
    /// A branch has one target left.
    edges: bool = false,

    fn deinit(w: *Walk, scratch: A) void {
        w.constants.deinit(scratch);
        w.decided.deinit(scratch);
        w.ways.deinit(scratch);
        w.plan.deinit();
        w.s.deinit();
    }

    fn block(w: *Walk, b: Block) !void {
        const f = w.f;
        const s = &w.s;
        s.setBlock(b);
        const preds = f.predsOf(b);
        if (b != 0 and preds.len == 1) try w.passed(preds[0], b);
        try induction.prove(s, b);
        try w.lockstepPhis(b);
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const id: Id = @intCast(i);
            if (f.insts.items(.op)[i] != .phi) try w.operands(id);
            try s.define(id);
            try w.result(id);
        }
        try w.operands(info.inst_end - 1);
        w.end(b);
        for (f.terminator(b).edges()) |to| {
            if (to != NONE) try w.enter(b, to);
        }
    }

    /// What the branch at the end of `from` says when it goes to `to`.
    fn passed(w: *Walk, from: Block, to: Block) !void {
        const x = w.f.terminator(from);
        if (x.op != .branch or x.rhs == x.aux) return;
        const taken = x.rhs == to;
        try w.s.assume(x.lhs, taken, .{ .edge = .{ .branch = w.f.blocks.items[from].inst_end - 1, .taken = taken } });
    }

    /// The inputs of the phis of `to`, as they are on this edge.
    fn enter(w: *Walk, from: Block, to: Block) !void {
        const f = w.f;
        const first = f.blocks.items[to].inst_start + 1;
        // A block with one way in learns the same when the walk gets there. One where several meet may lack a phi and
        // still branch on what each way knows, as the second arm of a match does after the first has tested the length.
        const threads = f.predsOf(to).len > 1 and thread.fits(f, w.s.tree, to, w.last);
        if (!threads and f.insts.items(.op)[first] != .phi) return;
        const case = w.s.suppose();
        defer w.s.forget(case);
        try w.passed(from, to);
        var phi = first;
        while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
            const x = f.insts.get(phi);
            var inputs = f.operands(phi);
            while (inputs.next()) |input| if (input.block == from) try w.simplify(phi, input);
            for (f.phiArgsOf(phi), w.s.incoming[x.lhs..][0..x.rhs]) |arg, *range| {
                if (arg.block == from) range.* = w.s.of(arg.value);
            }
        }
        if (threads) try w.over(from, to);
    }

    /// Whether the branch of `block` is decided for whoever comes from `from`. Reads the block as this way runs it.
    fn over(w: *Walk, from: Block, to: Block) !void {
        const f = w.f;
        const s = &w.s;
        const start = f.terminator(from);
        if (start.op != .jump and (start.op != .branch or start.rhs == start.aux)) return;
        const left = try w.through(from, to);
        if (left > @import("choices.zig").limits.thread) return;
        const end_ = f.terminator(to);
        const r: facts.Range = if (s.knownCached(end_.lhs)) |c| .exact(c) else s.of(end_.lhs);
        if (!r.has(0) or r.umax == 0) {
            try w.ways.append(w.plan.a, .{ .from = from, .over = to, .to = if (r.umax == 0) end_.aux else end_.rhs });
            return;
        }
        // The answer may be asked for one block later, with a check in between. This way gets a copy of the check, so
        // that the block behind it has two ways in, each of which decides its branch.
        for ([_]Block{ end_.rhs, end_.aux }) |next| {
            if (next == from or f.predsOf(next).len != 1 or !thread.fits(f, s.tree, next, w.last)) continue;
            const case = s.suppose();
            defer s.forget(case);
            try w.passed(to, next);
            if (left + try w.through(to, next) > @import("choices.zig").limits.thread) continue;
            const next_cond = f.terminator(next).lhs;
            const answer: facts.Range = if (s.knownCached(next_cond)) |c| .exact(c) else s.of(next_cond);
            if (answer.has(0) and answer.umax != 0) continue;
            try w.ways.append(w.plan.a, .{ .from = from, .over = to, .to = ssa.NONE });
            return;
        }
    }

    /// Learns what the values of `to` are for whoever comes from `from`, and says how many are still to be computed.
    fn through(w: *Walk, from: Block, to: Block) !usize {
        const f = w.f;
        const s = &w.s;
        const info = f.blocks.items[to];
        // What this way knows is no work in its copy: a match that packs the value again has the tag in every step.
        var left: usize = 0;
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const id: Id = @intCast(i);
            const x = f.insts.get(i);
            if (x.op == .phi) {
                for (f.phiArgsOf(i)) |arg| if (arg.block == from) try s.equal(id, arg.value, .operation);
                continue;
            }
            // What is left of the room was asked before the ways met, and here again of the phis.
            if (x.op == .sub) {
                if (s.difference(on(f, to, from, x.lhs), on(f, to, from, x.rhs))) |same| {
                    try s.equal(id, same, .operation);
                }
            }
            if (x.op.isCompare()) try s.learn(id, .upTo(1), .operation);
            const eval_epoch = s.state_epoch;
            try s.learn(id, s.transfer(id), .operation);
            if (x.op.isCompare() and s.of(id).single() == null and s.state_epoch == eval_epoch) {
                s.undecided_epoch[id] = eval_epoch;
            }
            left += @intFromBool(s.of(id).single() == null and !(x.op == .select and s.knownCached(x.lhs) != null));
        }
        return left;
    }

    /// What `v` is for whoever comes to `to` from `from`.
    fn on(f: *const F, to: Block, from: Block, v: Id) Id {
        const info = f.blocks.items[to];
        if (v <= info.inst_start or v >= info.inst_end or f.insts.items(.op)[v] != .phi) return v;
        for (f.phiArgsOf(v)) |arg| if (arg.block == from) return arg.value;
        unreachable;
    }

    fn operands(w: *Walk, id: Id) !void {
        var inputs = w.f.operands(id);
        while (inputs.next()) |input| try w.simplify(id, input);
    }

    fn constWord(w: *Walk, c: u64) !Id {
        const slot = try w.constants.getOrPut(w.plan.a, c);
        if (!slot.found_existing) {
            slot.value_ptr.* = try w.plan.emit(ssa.Inst.makeConst(.u64, c));
            try w.plan.stage(w.f.bodyOf(0), .insert);
        }
        return slot.value_ptr.*;
    }

    fn constOffset(f: *const F, a: Id, b: Id) ?u64 {
        const pa = Address.known(f, a);
        const pb = Address.known(f, b);
        if (pa.from != pb.from) return null;
        return pa.at -% pb.at;
    }

    const LoopPhi = struct { id: Id, entry_val: Id, latch_val: Id };

    fn collectLoopPhis(f: *const F, b: Block, entry: Block, latch: Block, out: *[16]LoopPhi) struct {
        count: usize,
        first_non_phi: Id,
    } {
        const info = f.blocks.items[b];
        const ops = f.insts.items(.op);
        const tys = f.insts.items(.ty);
        var count: usize = 0;
        var first_non_phi = info.inst_start + 1;
        while (first_non_phi < info.inst_end and ops[first_non_phi] == .phi) : (first_non_phi += 1) {
            const id: Id = @intCast(first_non_phi);
            if ((tys[id] != .u64 and tys[id] != .ptr) or f.insts.items(.rhs)[id] != 2) continue;
            var ev: Id = NONE;
            var lv: Id = NONE;
            for (f.phiArgsOf(id)) |arg| {
                if (arg.block == entry) ev = arg.value else if (arg.block == latch) lv = arg.value;
            }
            if (ev == NONE or lv == NONE or count == out.len) continue;
            out[count] = .{ .id = id, .entry_val = ev, .latch_val = lv };
            count += 1;
        }
        return .{ .count = count, .first_non_phi = first_non_phi };
    }

    fn lockstepDelta(f: *const F, p: LoopPhi, q: LoopPhi) ?u64 {
        const d = constOffset(f, p.entry_val, q.entry_val) orelse return null;
        if (math.cast(i32, @as(i64, @bitCast(d))) == null) return null;
        const direct_lag = if (constOffset(f, p.latch_val, q.latch_val)) |dl| dl == d else false;
        const parallel = blk: {
            const sp = constOffset(f, p.latch_val, p.id) orelse break :blk false;
            const sq = constOffset(f, q.latch_val, q.id) orelse break :blk false;
            break :blk sp == sq;
        };
        if (!direct_lag and !parallel) return null;
        if (direct_lag) {
            const p_self = Address.known(f, p.latch_val).from == p.id;
            const q_self = Address.known(f, q.latch_val).from == q.id;
            if (p_self and !q_self) return null;
            if (p_self == q_self and q.id > p.id) return null;
        } else if (q.id > p.id) {
            return null;
        }
        return d;
    }

    /// Eliminates a loop-header phi `p` that stays at a constant i32-encodable wrapping offset `d`
    /// from another header phi `q` on both loop entry and the single backedge (`p == q +% d`),
    /// freeing an induction register and exposing same-base disjoint offsets to load forwarding.
    fn lockstepPhis(w: *Walk, b: Block) !void {
        const f = w.f;
        const preds = f.predsOf(b);
        if (preds.len != 2) return;
        const back0 = w.s.tree.dominates(b, preds[0]);
        const back1 = w.s.tree.dominates(b, preds[1]);
        if (back0 == back1) return;
        const entry = preds[@intFromBool(back0)];
        const latch = preds[@intFromBool(!back0)];
        if (w.s.tree.rpo_num[entry] == NONE) return;

        var phis: [16]LoopPhi = undefined;
        const collected = collectLoopPhis(f, b, entry, latch, &phis);
        if (collected.count < 2) return;

        const tys = f.insts.items(.ty);
        var replaced: [16]bool = @splat(false);
        var anchored: [16]bool = @splat(false);
        for (0..collected.count) |ip| {
            if (replaced[ip] or anchored[ip]) continue;
            const p = phis[ip];
            for (0..collected.count) |iq| {
                if (ip == iq or replaced[iq] or tys[p.id] != tys[phis[iq].id]) continue;
                const q = phis[iq];
                const d = lockstepDelta(f, p, q) orelse continue;
                replaced[ip] = true;
                anchored[iq] = true;
                if (d == 0) {
                    try w.plan.replace(p.id, q.id);
                } else {
                    const c = try w.constWord(d);
                    const sum = try w.plan.emit(.{ .op = .add, .ty = tys[p.id], .lhs = q.id, .rhs = c });
                    try w.plan.stage(collected.first_non_phi, .insert);
                    try w.plan.replace(p.id, sum);
                }
                w.changed = true;
                break;
            }
        }
    }

    /// The simplest value that is the same here.
    fn simplify(w: *Walk, user: Id, input: ssa.Operand) !void {
        const f = w.f;
        const v = w.arm(input.value);
        if (v != input.value) {
            input.set(f, user, v);
            w.s.bumpEpoch();
            w.changed = true;
        }
        if (v >= f.insts.len or f.insts.items(.op)[v] == .const_u64) return;
        const ty = f.insts.items(.ty)[v];
        if (ty != .u64 and ty != .i1) return;
        const c = w.s.knownCached(v) orelse return;
        if (!cost.immediate(c)) return;
        const const_id = try w.constWord(c);
        try w.decided.append(w.plan.a, .{ .user = user, .input = input, .constant = const_id });
    }

    fn publish(w: *Walk, a: A) !void {
        if (w.plan.edits.items.len == 0) return;
        w.changed = true;
        const ready = try w.plan.prepare(a, w.f);
        defer ready.deinit();
        for (w.decided.items) |d| d.input.set(w.f, d.user, d.constant);
        _ = ready.apply();
    }

    /// What `id` copies, and the arm that a `select` has taken, wherever its condition is decided.
    fn arm(w: *const Walk, id: Id) Id {
        var v = id;
        for (0..4) |_| {
            if (v >= w.f.insts.len) break;
            const x = w.f.insts.get(v);
            // A copy with a second word is a proof about this name of the value.
            const to = if (x.op == .copy and x.rhs == NONE and x.aux == NONE) x.lhs else if (x.op == .select)
                if ((w.s.known(x.lhs) orelse break) != 0) x.rhs else x.aux
            else
                break;
            if (to >= w.f.insts.len or w.f.insts.items(.ty)[to] != x.ty) break;
            v = to;
        }
        return v;
    }

    /// Another instruction in the place of `id`. What was decided about the inputs of the old one goes with it.
    fn set(w: *Walk, id: Id, new: ssa.Inst) void {
        while (w.decided.getLastOrNull()) |d| {
            if (d.user != id) break;
            w.decided.items.len -= 1;
        }
        w.f.insts.set(id, new);
        w.s.bumpEpoch();
        w.changed = true;
    }

    /// Something simpler for the value that `id` defines.
    fn result(w: *Walk, id: Id) !void {
        const f = w.f;
        const x = f.insts.get(id);
        if (x.op == .select) {
            if (try w.kept(x)) |v| return w.set(id, .{ .op = .copy, .ty = x.ty, .lhs = v });
            if (try w.maskedSelect(x)) |v| return w.set(id, .{ .op = .copy, .ty = x.ty, .lhs = v });
            if (try w.nested(id, x)) return;
        }
        if (x.op == .const_u64 or x.op == .phi or !x.op.isPureValue() or x.ty != .u64 and x.ty != .i1) return;
        const new: ssa.Inst = if (w.s.of(id).single()) |c| .makeConst(x.ty, c) else switch (x.op) {
            .select => if (w.arm(id) != id) .{ .op = .copy, .ty = x.ty, .lhs = w.arm(id) } else return w.divided(id),
            .udiv => return w.divided(id),
            .urem => if (w.s.of(x.lhs).umax < w.s.of(x.rhs).umin)
                .{ .op = .copy, .ty = x.ty, .lhs = x.lhs }
            else
                return w.divided(id),
            .bit_and => for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
                if (pair[0] >= f.insts.len or f.insts.items(.ty)[pair[0]] != x.ty) continue;
                // Every bit that the mask can clear is clear.
                if (w.s.of(pair[0]).zeros | w.s.of(pair[1]).ones == full) {
                    break .{ .op = .copy, .ty = x.ty, .lhs = pair[0] };
                }
            } else return w.elideTrailingSentinel(id, x),
            .cmp_eq, .cmp_ne => return w.asked(id, x),
            // Without a negative operand the sign says nothing.
            .sdiv, .cmp_lt, .cmp_le => if (w.s.of(x.lhs).smin < 0 or w.s.of(x.rhs).smin < 0) return else signless: {
                var plain = x;
                plain.op = switch (x.op) {
                    .sdiv => .udiv,
                    .cmp_lt => .cmp_ult,
                    else => .cmp_ule,
                };
                break :signless plain;
            },
            .asr, .lsr => .{ .op = .copy, .ty = x.ty, .lhs = w.returned(x) orelse return },
            else => return,
        };
        w.set(id, new);
    }

    const DecKind = enum { sub1, add_u64_max, add_u32_max };
    const TrailingSentinel = struct { v: Id, inv_mask: u64, dec_kind: DecKind, masked32: bool };

    fn rangeThroughCopies(w: *const Walk, raw: Id, resolved: Id) facts.Range {
        const f = w.f;
        var r = w.s.of(raw).meet(w.s.of(resolved));
        var cur = resolved;
        for (0..8) |_| {
            if (cur >= f.insts.len or f.insts.items(.op)[cur] != .copy) break;
            const next = f.insts.items(.lhs)[cur];
            if (next >= f.insts.len or f.insts.items(.ty)[next] != .u64) break;
            r = r.meet(w.s.of(next));
            cur = next;
        }
        return r;
    }

    fn matchDecOf(w: *const Walk, diff_id: Id, target: Id) ?struct { kind: DecKind, masked32: bool } {
        const f = w.f;
        const u32_max = math.maxInt(u32);
        if (diff_id >= f.insts.len) return null;
        var dec_id = diff_id;
        var masked32 = false;
        const diff = f.insts.get(diff_id);
        if (diff.op == .bit_and and diff.ty == .u64) {
            if (w.s.of(diff.rhs).single() == u32_max) {
                dec_id = diff.lhs;
                masked32 = true;
            } else if (w.s.of(diff.lhs).single() == u32_max) {
                dec_id = diff.rhs;
                masked32 = true;
            }
        }
        if (dec_id >= f.insts.len) return null;
        const dec = f.insts.get(dec_id);
        if (dec.ty != .u64) return null;
        if (dec.op == .sub and w.arm(dec.lhs) == target and w.s.of(dec.rhs).single() == 1) {
            return .{ .kind = .sub1, .masked32 = masked32 };
        }
        if (dec.op == .add) {
            for ([_][2]Id{ .{ dec.lhs, dec.rhs }, .{ dec.rhs, dec.lhs } }) |p| {
                if (w.arm(p[0]) != target) continue;
                const c = w.s.of(p[1]).single() orelse continue;
                if (c == full) return .{ .kind = .add_u64_max, .masked32 = masked32 };
                if (c == u32_max) return .{ .kind = .add_u32_max, .masked32 = masked32 };
            }
        }
        return null;
    }

    fn matchTrailingSentinel(w: *const Walk, x: ssa.Inst) ?TrailingSentinel {
        const f = w.f;
        const u32_max = math.maxInt(u32);
        if (x.ty != .u64) return null;
        for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
            if (pair[0] >= f.insts.len or pair[1] >= f.insts.len) continue;
            const inv = f.insts.get(pair[0]);
            if (inv.op != .bit_xor or inv.ty != .u64) continue;
            const stopped_raw, const inv_mask = blk: {
                if (w.s.of(inv.rhs).single()) |m| {
                    if (m == full or m == u32_max) break :blk .{ inv.lhs, m };
                }
                if (w.s.of(inv.lhs).single()) |m| {
                    if (m == full or m == u32_max) break :blk .{ inv.rhs, m };
                }
                continue;
            };
            const stopped_id = w.arm(stopped_raw);
            if (stopped_id >= f.insts.len) continue;
            const stopped = f.insts.get(stopped_id);
            if (stopped.op != .bit_or or stopped.ty != .u64) continue;
            const dec = w.matchDecOf(pair[1], stopped_id) orelse continue;
            const is_32 = inv_mask == u32_max or dec.masked32 or dec.kind == .add_u32_max;
            for ([_][2]Id{ .{ stopped.lhs, stopped.rhs }, .{ stopped.rhs, stopped.lhs } }) |or_pair| {
                const sentinel = w.s.of(or_pair[1]).single() orelse continue;
                if (sentinel == 0 or (is_32 and sentinel > u32_max)) continue;
                const low_bit = sentinel & (0 -% sentinel);
                if (low_bit <= 1) continue;
                const v_id = w.arm(or_pair[0]);
                if (v_id >= f.insts.len or f.insts.items(.ty)[v_id] != .u64) continue;
                const vr = w.rangeThroughCopies(or_pair[0], v_id);
                if (vr.umin == 0 or vr.umax >= low_bit) continue;
                std.debug.assert(vr.umin >= 1);
                std.debug.assert(vr.umax < low_bit);
                return .{ .v = v_id, .inv_mask = inv_mask, .dec_kind = dec.kind, .masked32 = dec.masked32 };
            }
        }
        return null;
    }

    /// Rewrites `~(v | S) & ((v | S) - 1)` to `~v & (v - 1)` when `1 <= v < low_bit(S)`,
    /// eliding the narrow-width `trailing_zeros` sentinel (`| 0x100` / `| 0x10000`) when `v` is
    /// proven nonzero and strictly below the sentinel bit.
    fn elideTrailingSentinel(w: *Walk, id: Id, x: ssa.Inst) !void {
        const m = w.matchTrailingSentinel(x) orelse return;
        const u32_max = math.maxInt(u32);
        const inv_c = try w.constWord(m.inv_mask);
        const dec_c = try w.constWord(switch (m.dec_kind) {
            .sub1 => 1,
            .add_u64_max => full,
            .add_u32_max => u32_max,
        });
        const mask32_c = if (m.masked32) try w.constWord(u32_max) else NONE;

        const new_inv = try w.plan.binary(.bit_xor, m.v, inv_c);
        const dec_op: ssa.Op = if (m.dec_kind == .sub1) .sub else .add;
        var new_diff = try w.plan.binary(dec_op, m.v, dec_c);
        if (m.masked32) new_diff = try w.plan.binary(.bit_and, new_diff, mask32_c);
        _ = try w.plan.binary(.bit_and, new_inv, new_diff);
        try w.plan.stage(id, .replace);
        w.changed = true;
    }

    /// One arm, if it is the constant of the other one wherever that one is taken: `p != 0 ? p : 0` is `p`.
    fn kept(w: *Walk, x: ssa.Inst) !?Id {
        for ([_]bool{ true, false }) |truth| {
            const c = w.s.of(if (truth) x.rhs else x.aux).single() orelse continue;
            const v = if (truth) x.aux else x.rhs;
            if (v >= w.f.insts.len or w.f.insts.items(.ty)[v] != x.ty or !w.s.of(v).has(c)) continue;
            const case = w.s.suppose();
            defer w.s.forget(case);
            try w.s.assume(x.lhs, truth, .operation);
            if (w.s.estimate(v, 3).single() == c) return v;
        }
        return null;
    }

    /// `cond ? v : (v & mask)` (and swapped) is `v & mask` whenever `cond` taking the `v` arm
    /// implies every bit cleared by `mask` is already zero in `v`.
    fn maskedSelect(w: *Walk, x: ssa.Inst) !?Id {
        if (x.ty != .u64) return null;
        const f = w.f;
        for ([_]bool{ true, false }) |truth| {
            const unmasked_raw = if (truth) x.rhs else x.aux;
            const masked_raw = if (truth) x.aux else x.rhs;
            if (unmasked_raw >= f.insts.len or masked_raw >= f.insts.len) continue;
            const m_inst = f.insts.get(masked_raw);
            if (m_inst.op != .bit_and or m_inst.ty != .u64) continue;
            const v = w.arm(unmasked_raw);
            if (v >= f.insts.len or f.insts.items(.ty)[v] != .u64) continue;
            const ml = w.arm(m_inst.lhs);
            const mr = w.arm(m_inst.rhs);
            const mask_id = if (ml == v) mr else if (mr == v) ml else continue;
            if (mask_id >= f.insts.len or f.insts.items(.ty)[mask_id] != .u64) continue;
            const case = w.s.suppose();
            defer w.s.forget(case);
            try w.s.assume(x.lhs, truth, .operation);
            if (w.s.of(v).zeros | w.s.of(mask_id).ones == full) return masked_raw;
        }
        return null;
    }

    /// An arm counts only where its condition says so, and that may decide a `select` inside it: in `c ? 0 : f(c ? 9 :
    /// p)` the second arm is `f(p)`. `f` is up to three operations with constants, which are written again without it.
    fn nested(w: *Walk, id: Id, x: ssa.Inst) !bool {
        const f = w.f;
        const ops = f.insts.items(.op);
        for ([_]bool{ true, false }) |truth| {
            var steps: [3]ssa.Inst = undefined;
            var count: usize = 0;
            var v = if (truth) x.rhs else x.aux;
            while (v < ops.len and ops[v] != .select and count < steps.len) : (count += 1) {
                const step = f.insts.get(v);
                if (step.op.operands() != .pair or
                    !step.op.isPureValue() or
                    step.op == .v128 or
                    step.op == .udiv or
                    step.op == .sdiv or
                    step.op == .urem or
                    step.rhs >= ops.len or
                    ops[step.rhs] != .const_u64)
                {
                    break;
                }
                steps[count] = step;
                v = step.lhs;
            }
            if (v >= ops.len or ops[v] != .select) continue;
            const inner = f.insts.get(v);
            const decided = decided: {
                const case = w.s.suppose();
                defer w.s.forget(case);
                try w.s.assume(x.lhs, truth, .operation);
                break :decided w.s.estimate(inner.lhs, 2).single() orelse continue;
            };
            var arm_ = if (decided != 0) inner.rhs else inner.aux;
            if (arm_ >= ops.len or f.insts.items(.ty)[arm_] != inner.ty) continue;
            while (count > 0) {
                count -= 1;
                var step = steps[count];
                step.lhs = arm_;
                arm_ = try w.plan.emit(step);
            }
            var outer = x;
            if (truth) outer.rhs = arm_ else outer.aux = arm_;
            _ = try w.plan.emit(outer);
            try w.plan.stage(id, .replace);
            w.changed = true;
            return true;
        }
        return false;
    }

    /// A test for which arm a `select` took is its condition: `(c ? p : 0) == 0` for a `p` that is not zero.
    fn asked(w: *Walk, id: Id, x: ssa.Inst) !void {
        const f = w.f;
        for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
            const c = w.s.of(pair[1]).single() orelse continue;
            if (pair[0] >= f.insts.len or f.insts.items(.op)[pair[0]] != .select) continue;
            const v = f.insts.get(pair[0]);
            const taken = w.s.arm(pair[0], .exact(c)) orelse continue;
            if (w.s.armOf(pair[0], taken).single() != c) continue;
            const same = taken == (x.op == .cmp_eq);
            if (same and w.s.of(v.lhs).umax <= 1 and f.insts.items(.ty)[v.lhs] == x.ty) {
                return w.set(id, .{ .op = .copy, .ty = x.ty, .lhs = v.lhs });
            }
            const zero = try w.plan.emit(ssa.Inst.makeConst(.u64, 0));
            _ = try w.plan.emit(.{ .op = if (same) .cmp_ne else .cmp_eq, .ty = x.ty, .lhs = v.lhs, .rhs = zero });
            try w.plan.stage(id, .replace);
            w.changed = true;
            return;
        }
    }

    fn divided(w: *Walk, id: Id) !void {
        if (try divide.rewrite(&w.plan, w.f, &w.s, id, w.last)) w.changed = true;
    }

    /// What `x` shifts back down after a shift up by as much, if the bits that fell out were all what comes in again:
    /// the sign for `asr`, and zero for `lsr`.
    fn returned(w: *const Walk, x: ssa.Inst) ?Id {
        const f = w.f;
        const by = w.s.of(x.rhs).single() orelse return null;
        if (by > 63 or x.lhs >= f.insts.len) return null;
        const up = f.insts.get(x.lhs);
        if (up.op != .shl or up.ty != .u64 or w.s.of(up.rhs).single() != by) return null;
        if (up.lhs >= f.insts.len or f.insts.items(.ty)[up.lhs] != x.ty) return null;
        const r = w.s.of(up.lhs);
        if (x.op == .lsr) return if (r.zeros | @as(u64, full) >> @intCast(by) == full) up.lhs else null;
        const most = @as(i64, math.maxInt(i64)) >> @intCast(by);
        return if (r.smin >= -most - 1 and r.smax <= most) up.lhs else null;
    }

    /// Decides the branch at the end of `b`, or asks its condition directly.
    fn end(w: *Walk, b: Block) void {
        const f = w.f;
        const id = f.blocks.items[b].inst_end - 1;
        var x = f.insts.get(id);
        if (x.op != .branch or x.rhs == x.aux) return;
        for (0..4) |_| {
            if (x.lhs >= f.insts.len) break;
            const v = f.insts.get(x.lhs);
            const truth = if (w.s.flag(v)) |test_| flag: {
                x.lhs = test_.id;
                break :flag test_.truth;
            } else if (v.op == .select) select: {
                // Only one arm is zero, and it always is.
                const zero = w.s.arm(x.lhs, .exact(0)) orelse break;
                if (w.s.armOf(x.lhs, zero).umax != 0) break;
                x.lhs = v.lhs;
                break :select !zero;
            } else break;
            if (!truth) std.mem.swap(Block, &x.rhs, &x.aux);
            w.set(id, x);
        }
        const r: facts.Range = if (w.s.knownCached(x.lhs)) |c| .exact(c) else w.s.of(x.lhs);
        if (r.has(0) and r.umax != 0) return;
        const to = if (r.umax == 0) x.aux else x.rhs;
        w.set(id, .{ .op = .branch, .ty = .void, .lhs = x.lhs, .rhs = to, .aux = to });
        w.edges = true;
    }
};

test "flow maskedSelect folds byte-width high-bit test and rejects incomplete mask" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { test_mask: u64, expect_fold: bool }{
        .{ .test_mask = 0x80, .expect_fold = true },
        .{ .test_mask = 0x40, .expect_fold = false },
    }) |tc| {
        var b = try ssa.SsaBuilder.init(a, "byte_mask_sel", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const byte = try b.load8(try b.param(0), 0);
        const zero = try b.constU64(0);
        const cond = try b.cmp(.cmp_eq, try b.bitAnd(byte, try b.constU64(tc.test_mask)), zero);
        const masked = try b.bitAnd(byte, try b.constU64(0x7f));
        try b.ret(try b.select(.u64, cond, byte, masked));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try run(a, f, a, false);
        _ = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(tc.expect_fold, std.mem.countScalar(ssa.Op, f.insts.items(.op), .select) == 0);
        for ([_]u8{ 0, 1, 0x3f, 0x40, 0x7f, 0x80, 0xc0, 0xff }) |bv| {
            var vm = ssa.Interp.init(a, &m, .{});
            const ptr_val: ssa.Interp.Value = .{ .slot = try vm.allocate(1, 8) };
            try vm.store(ptr_val, 0, 1, .{ .word = bv });
            try t.expectEqual(
                try (try vm.call(orig_id, &.{ptr_val})).bits(),
                try (try vm.call(opt_id, &.{ptr_val})).bits(),
            );
        }
    }
}

test "flow nested does not speculatively replay trapping sdiv after select factoring" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "guarded_sdiv", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const base = try b.param(1);
    const alt = try b.param(2);
    const int_min: u64 = @as(u64, 1) << 63;
    const safe = try b.cmp(.cmp_ne, x, try b.constU64(int_min));
    const safe_x = try b.select(.u64, safe, x, try b.constU64(0));
    const q = try b.sdiv(safe_x, try b.constU64(full));
    try b.ret(try b.select(.u64, safe, try b.add(base, q), try b.add(base, alt)));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const orig_id = try m.addFunction(a, try b.finish());
    const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
    const f = &m.functions.items[opt_id];
    _ = try @import("pipeline.zig").optimizeFunc(a, f);
    try ssa.validateFunc(a, f, null);
    for ([_]u64{ int_min, 0, 1, 42, full }) |vx| {
        var vm = ssa.Interp.init(a, &m, .{});
        const args = [_]ssa.Interp.Value{ .{ .word = vx }, .{ .word = 10 }, .{ .word = 7 } };
        try t.expectEqual(
            try (try vm.call(orig_id, &args)).bits(),
            try (try vm.call(opt_id, &args)).bits(),
        );
    }
}
