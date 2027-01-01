//! Loop rotation. A loop that asks at its top whether to go on takes a branch and a jump each turn. Here the way back
//! gets a copy of the question, so a turn takes one branch, and the top asks once, before the first turn.
//!
//! The copy is all that stands between the end of a turn and the next one, as the top was, so the same questions are
//! asked in the same order. Passes that look for counted loops want the question at the top: this comes after them.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const cost = @import("cost.zig");
const thread = @import("thread.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;
const F = ssa.Function;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const mem = std.mem;

/// Loops inside each other need one round each, from the inside.
const rounds = 4;

/// Whether a look at the graph may pay. A loop without a phi is of no interest.
pub fn candidate(f: F) bool {
    if (f.blocks.items.len < 3 or f.insts.len > cost.flow_insts) return false;
    return mem.findScalar(ssa.Op, f.insts.items(.op), .jump) != null and
        mem.findScalar(ssa.Op, f.insts.items(.op), .phi) != null;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (!candidate(f.*)) return false;
    var changed = false;
    for (0..rounds) |_| {
        var arena = std.heap.ArenaAllocator.init(scratch);
        defer arena.deinit();
        if (!try round(a, f, arena.allocator())) break;
        _ = try cfg.simplify(a, f, arena.allocator(), null);
        // Rotating a constant-trip loop turns its pre-loop header phis into single-predecessor
        // copies (e.g. `0 < 64`). Fold those constants so `cfg.simplify` drops the dead guard
        // edge and collapses exit phis before register allocation.
        for (0..4) |_| {
            if (!foldConstants(f)) break;
            if (!try cfg.simplify(a, f, arena.allocator(), null)) break;
        }
        changed = true;
    }
    return changed;
}

fn isWordOrPtr(ty: ssa.IrType) bool {
    return ty == .u64 or ty == .ptr or ty == .i1;
}

/// Peels up to 8 same-type word/pointer `.copy` hops so narrow copies (e.g. `u16`) are never bypassed
/// and long copy chains stay bounded.
fn peelWordCopy(f: *const F, start: ssa.ValueId) ssa.ValueId {
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    var v = start;
    for (0..8) |_| {
        if (v >= ops.len or ops[v] != .copy or !isWordOrPtr(tys[v])) break;
        const next = f.insts.items(.lhs)[v];
        if (next >= ops.len or tys[next] != tys[v]) break;
        v = next;
    }
    return v;
}

fn foldConstants(f: *F) bool {
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    var folded_branch = false;
    for (0..4) |_| {
        var any = false;
        for (f.blocks.items) |blk| {
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const x = f.insts.get(i);
                if (x.op == .branch) {
                    if (x.lhs < ops.len and isWordOrPtr(tys[x.lhs])) {
                        const orig = peelWordCopy(f, x.lhs);
                        if (ops[orig] == .const_u64 and isWordOrPtr(tys[orig])) {
                            if (orig != x.lhs) f.insts.items(.lhs)[i] = orig;
                            folded_branch = true;
                        }
                    }
                    continue;
                }
                if (x.op == .select) {
                    if (isWordOrPtr(x.ty) and x.lhs < ops.len and isWordOrPtr(tys[x.lhs])) {
                        const orig = peelWordCopy(f, x.lhs);
                        if (ops[orig] == .const_u64 and isWordOrPtr(tys[orig])) {
                            const chosen = if (f.insts.get(orig).constVal() != 0) x.rhs else x.aux;
                            if (chosen < ops.len and tys[chosen] == x.ty) {
                                f.insts.set(i, .{ .op = .copy, .ty = x.ty, .lhs = chosen });
                                any = true;
                            }
                        }
                    }
                    continue;
                }
                if (x.op.isBinary() and isWordOrPtr(x.ty) and
                    x.lhs < ops.len and x.rhs < ops.len and
                    isWordOrPtr(tys[x.lhs]) and isWordOrPtr(tys[x.rhs]))
                {
                    const l = peelWordCopy(f, x.lhs);
                    const r = peelWordCopy(f, x.rhs);
                    if (ops[l] == .const_u64 and ops[r] == .const_u64 and
                        isWordOrPtr(tys[l]) and isWordOrPtr(tys[r]))
                    {
                        if (ssa.meaning.binary(x.op, f.insts.get(l).constVal(), f.insts.get(r).constVal())) |val| {
                            f.insts.set(i, ssa.Inst.makeConst(x.ty, val));
                            any = true;
                        }
                    } else if (l == r and x.op.isCompare()) {
                        const eq_val: u64 = switch (x.op) {
                            .cmp_eq, .cmp_le, .cmp_ule => 1,
                            .cmp_ne, .cmp_lt, .cmp_ult => 0,
                            else => continue,
                        };
                        f.insts.set(i, ssa.Inst.makeConst(x.ty, eq_val));
                        any = true;
                    }
                }
            }
        }
        if (!any) break;
    }
    return folded_branch;
}

fn round(a: A, f: *F, s: A) !bool {
    const tree = try ssa.computeDominators(s, f);
    var ways: std.ArrayList(thread.Way) = .empty;
    const inside = try Bitset.init(s, f.blocks.items.len);
    var i = tree.rpo_order.len;
    while (i > 1) {
        i -= 1;
        const top = tree.rpo_order[i];
        const back = wayBack(f, &tree, top) orelse continue;
        if (!movable(f, top) or fills(f, top) or !try leaves(f, s, inside, top, back)) continue;
        // A loop that begins right behind the question keeps its one way in. Who takes 16 bytes a turn looks for that.
        const inner = f.terminator(top);
        const in = if (inside.get(inner.rhs)) inner.rhs else inner.aux;
        if (in != top and thread.header(f, &tree, in)) continue;
        // Two copies in one round must not touch: each changes the edges of its neighbours.
        const end = f.terminator(top);
        for (ways.items) |w| {
            const other = f.terminator(w.over);
            const near = [_]Block{ w.over, w.from, other.rhs, other.aux };
            if (mem.findAny(Block, &near, &.{ top, back, end.rhs, end.aux }) != null) break;
        } else try ways.append(s, .{ .from = back, .over = top, .to = NONE });
        if (ways.items.len == cost.rotated_loops) break;
    }
    if (ways.items.len == 0) return false;
    try thread.whole(a, f, ways.items, s);
    return true;
}

/// The one block that goes back to `top`, if it does nothing else at its end.
fn wayBack(f: *const F, tree: *const ssa.DomInfo, top: Block) ?Block {
    var back: ?Block = null;
    for (f.predsOf(top)) |from| {
        if (tree.idom[from] == NONE or !tree.dominates(top, from)) continue;
        if (back != null) return null;
        back = from;
    }
    const from = back orelse return null;
    return if (from != top and f.terminator(from).op == .jump) from else null;
}

/// Whether the top is a short question.
fn movable(f: *const F, top: Block) bool {
    const info = f.blocks.items[top];
    const end = f.terminator(top);
    if (end.op != .branch or end.rhs == end.aux) return false;
    var body: usize = 0;
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        const op = f.insts.items(.op)[i];
        if (ssa.repeats(f.insts.get(i))) continue;
        if (!op.isPureValue() and !op.isLoad()) return false;
        body += 1;
    }
    return body <= cost.rotated_insts;
}

/// The code generator writes eight bytes at a time for a loop that fills with a byte, which it knows by its shape.
fn fills(f: *const F, top: Block) bool {
    const body = f.blocks.items[f.terminator(top).rhs];
    return body.inst_end - body.inst_start == 5 and f.insts.items(.op)[body.inst_start + 3] == .store8;
}

/// Whether one way out of `top` stays in the loop and the other leaves it. Else the copy would save no jump.
fn leaves(f: *const F, s: A, inside: Bitset, top: Block, back: Block) !bool {
    inside.clearAll();
    inside.set(top);
    var todo: std.ArrayList(Block) = .empty;
    defer todo.deinit(s);
    if (!inside.get(back)) try todo.append(s, back);
    inside.set(back);
    // Each block goes in once.
    while (todo.pop()) |b| {
        for (f.predsOf(b)) |from| {
            if (inside.get(from)) continue;
            inside.set(from);
            try todo.append(s, from);
        }
    }
    const end = f.terminator(top);
    return inside.get(end.rhs) != inside.get(end.aux);
}

test "a turn of a loop that asks at its top takes one branch" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const top = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    const zero = try b.constU64(0);
    for (0..2) |v| try b.writeVar(@intCast(v), entry, zero);
    try b.jump(top);
    b.switchToBlock(top);
    const i = try b.readVar(0, top);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    try b.writeVar(1, body, try b.add(try b.readVar(1, body), try b.load8(try b.gep(p, i, 1), 0)));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(top);
    b.switchToBlock(exit);
    try b.ret(try b.readVar(1, exit));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
    // The question before the first turn, the turns, and the end.
    try t.expectEqual(3, f.blocks.items.len);
    try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op), .jump));
    const turn = f.terminator(1);
    try t.expect(turn.op == .branch and turn.rhs == 1 and turn.aux == 2);
    try t.expect(!try run(a, &f, a));
}

test "a loop right behind the question of another keeps its one way in" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "inner", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const top = try b.createBlock();
    const inner = try b.createBlock();
    const back = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const m = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(top);
    b.switchToBlock(top);
    const i = try b.readVar(0, top);
    try b.writeVar(1, top, i);
    try b.branch(try b.cmp(.cmp_ult, i, n), inner, exit);
    b.switchToBlock(inner);
    const j = try b.add(try b.readVar(1, inner), try b.constU64(1));
    try b.writeVar(1, inner, j);
    try b.branch(try b.cmp(.cmp_ult, j, m), inner, back);
    b.switchToBlock(back);
    try b.writeVar(0, back, try b.add(j, i));
    try b.jump(top);
    b.switchToBlock(exit);
    try b.ret(i);
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(!try run(a, &f, a));
}

test "rotating a constant-trip loop folds its pre-loop guard and drops dead exit phis" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]struct { start: u64, limit: u64, expect_loop: bool }{
        .{ .start = 0, .limit = 64, .expect_loop = true },
        .{ .start = 64, .limit = 64, .expect_loop = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "const_trip", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const top = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const seed = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(case.start));
        try b.writeVar(1, entry, seed);
        try b.jump(top);
        b.switchToBlock(top);
        const i = try b.readVar(0, top);
        const acc = try b.readVar(1, top);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(case.limit)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.add(acc, i));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(top);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const rot_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[rot_id];
        try t.expect(try run(a, f, a));
        try ssa.validateFunc(a, f, null);
        if (case.expect_loop) {
            // Pre-loop guard folded to an unconditional jump, leaving one branch (the back-edge) and no exit phi.
            try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
            try t.expectEqual(ssa.Op.jump, f.terminator(0).op);
            const exit_blk = f.blocks.items[f.blocks.items.len - 1];
            try t.expect(f.insts.items(.op)[exit_blk.inst_start + 1] != .phi);
        } else {
            // Zero-trip guard folded directly to `exit`, eliminating the entire loop.
            try t.expectEqual(@as(usize, 1), f.blocks.items.len);
            try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
        }
        var vm = ssa.Interp.init(a, &m, .{ .fuel = 10_000 });
        const want = try (try vm.call(orig_id, &.{.{ .word = 7 }})).bits();
        const got = try (try vm.call(rot_id, &.{.{ .word = 7 }})).bits();
        try t.expectEqual(want, got);
    }
    // Narrow `.u16` select and trapping `udiv(1, 0)` must not be folded across widths or past division by zero.
    {
        var b = try ssa.SsaBuilder.init(a, "narrow_and_div0", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const top = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(top);
        b.switchToBlock(top);
        const i = try b.readVar(0, top);
        const narrow = try b.select(
            .u16,
            try b.cmp(.cmp_eq, i, try b.constU64(0)),
            try b.constU64(65536),
            try b.constU64(1),
        );
        try b.branch(narrow, body, exit);
        b.switchToBlock(body);
        _ = try b.udiv(try b.constU64(1), i);
        try b.writeVar(0, body, try b.add(i, n));
        try b.jump(top);
        b.switchToBlock(exit);
        try b.ret(i);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .select) != null);
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .udiv) != null);
    }
}
