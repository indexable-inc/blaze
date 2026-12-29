//! Makes a value with more than one definition SSA again: each use reads the definition that control came past last.
//! As in Braun et al., "Simple and Efficient Construction of Static Single Assignment Form" (2013), over a graph
//! that is complete.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const ArrayList = std.ArrayList;
const heap = std.heap;

/// `copy`, at the end of `block`, stands for `value`. The value itself does at the end of its own block.
pub const Copy = struct { value: Id, block: Block, copy: Id };

const Use = struct { value: Id, user: Id, input: ssa.Operand, block: Block };
const CopyUse = struct { dep: u32, block: Block, slot: u32 };
const Var = struct {
    value: Id,
    home: Block = NONE,
    copy_start: u32,
    copy_end: u32,
    use_start: u32 = 0,
    use_end: u32 = 0,
    live: bool = false,
};

/// The copies are in the order of their values. Uses in the block of a definition read that definition already.
/// A `Copy.copy` may itself be another repaired variable: it resolves at `Copy.block` (entering the block, so
/// parallel copies in one block do not alias each other), regardless of value-ID order, chains, or cycles.
pub fn run(a: A, f: *F, copies: []const Copy, scratch: A) !void {
    if (copies.len == 0) return;
    var arena = heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();

    const group_of = try s.alloc(u32, f.insts.len);
    const vars = try groupVars(s, f, copies, group_of);
    const uses = try find(s, f, group_of, vars);
    if (!try markLive(s, copies, group_of, vars, uses)) return;

    var w: Walk = .{ .f = f, .a = s, .here = try s.alloc(Id, f.blocks.items.len), .base = @intCast(f.insts.len) };
    const resolved = try s.alloc(Copy, copies.len);
    const copy_uses = try buildSlots(s, f, copies, group_of, vars, &w, resolved);
    const slot_count = w.phis.items.len;

    var cu_idx: usize = 0;
    for (vars, 0..) |v, gi| {
        const cu_from = cu_idx;
        while (cu_idx < copy_uses.len and copy_uses[cu_idx].dep == gi) cu_idx += 1;
        if (!v.live) {
            assert(cu_from == cu_idx);
            continue;
        }
        try w.variable(
            v.value,
            v.home,
            resolved[v.copy_start..v.copy_end],
            uses[v.use_start..v.use_end],
            copy_uses[cu_from..cu_idx],
            copy_uses.len == 0,
        );
    }
    assert(cu_idx == copy_uses.len);
    if (copy_uses.len != 0) {
        for (w.phis.items[0..slot_count]) |slot| assert(slot.same != NONE);
        w.simplify(slot_count);
    }
    try w.publish(a, s, uses);
}

fn groupVars(s: A, f: *const F, copies: []const Copy, group_of: []u32) ![]Var {
    @memset(group_of, NONE);
    var vars: ArrayList(Var) = .empty;
    var first: usize = 0;
    while (first < copies.len) {
        const value = copies[first].value;
        assert(value < f.insts.len);
        assert(group_of[value] == NONE);
        var last = first + 1;
        while (last < copies.len and copies[last].value == value) last += 1;
        if (last < copies.len) assert(value < copies[last].value);
        for (copies[first..last]) |c| {
            assert(c.block < f.blocks.items.len);
            assert(c.copy < f.insts.len);
            assert(f.insts.items(.ty)[c.value].sameRegister(f.insts.items(.ty)[c.copy]));
        }
        group_of[value] = @intCast(vars.items.len);
        try vars.append(s, .{ .value = value, .copy_start = @intCast(first), .copy_end = @intCast(last) });
        first = last;
    }
    for (f.blocks.items, 0..) |b, i| {
        for (group_of[b.inst_start..b.inst_end]) |g| {
            if (g != NONE) vars.items[g].home = @intCast(i);
        }
    }
    for (vars.items) |v| assert(v.home != NONE);
    return vars.items;
}

fn markLive(s: A, copies: []const Copy, group_of: []const u32, vars: []Var, uses: []const Use) !bool {
    var work: ArrayList(u32) = .empty;
    var u_idx: usize = 0;
    for (vars, 0..) |*v, gi| {
        const from = u_idx;
        while (u_idx < uses.len and uses[u_idx].value == v.value) u_idx += 1;
        v.use_start = @intCast(from);
        v.use_end = @intCast(u_idx);
        if (from != u_idx) {
            v.live = true;
            try work.append(s, @intCast(gi));
        }
    }
    assert(u_idx == uses.len);
    var head: usize = 0;
    while (head < work.items.len) : (head += 1) {
        const v = vars[work.items[head]];
        for (copies[v.copy_start..v.copy_end]) |c| {
            if (c.block == v.home or c.copy == v.value) continue;
            const dep = group_of[c.copy];
            if (dep == NONE or vars[dep].home == c.block or vars[dep].live) continue;
            vars[dep].live = true;
            try work.append(s, dep);
        }
    }
    return work.items.len != 0;
}

fn buildSlots(
    s: A,
    f: *const F,
    copies: []const Copy,
    group_of: []const u32,
    vars: []const Var,
    w: *Walk,
    resolved: []Copy,
) ![]CopyUse {
    var copy_uses: ArrayList(CopyUse) = .empty;
    for (vars) |v| {
        if (!v.live) continue;
        for (copies[v.copy_start..v.copy_end], resolved[v.copy_start..v.copy_end]) |c, *out| {
            if (c.block == v.home or c.copy == v.value) {
                out.* = .{ .value = c.value, .block = NONE, .copy = NONE };
            } else if (group_of[c.copy] != NONE and vars[group_of[c.copy]].home != c.block) {
                const dep = group_of[c.copy];
                const slot: u32 = @intCast(w.phis.items.len);
                try w.phis.append(s, .{ .block = NONE, .ty = f.insts.items(.ty)[c.copy], .inputs = &.{} });
                try copy_uses.append(s, .{ .dep = dep, .block = c.block, .slot = slot });
                out.* = .{ .value = c.value, .block = c.block, .copy = w.base + slot };
            } else {
                out.* = c;
            }
        }
    }
    std.mem.sort(CopyUse, copy_uses.items, {}, struct {
        fn less(_: void, x: CopyUse, y: CopyUse) bool {
            return if (x.dep != y.dep) x.dep < y.dep else x.slot < y.slot;
        }
    }.less);
    return copy_uses.items;
}

fn below(_: void, x: Use, y: Use) bool {
    return if (x.value != y.value) x.value < y.value else x.user < y.user;
}

/// The uses that another definition can reach.
fn find(s: A, f: *const F, group_of: []const u32, vars: []const Var) ![]Use {
    var uses: ArrayList(Use) = .empty;
    for (f.blocks.items, 0..) |b, i| {
        for (b.inst_start + 1..b.inst_end) |user| {
            var inputs = f.operands(user);
            while (inputs.next()) |input| {
                if (input.value >= group_of.len) continue;
                const g = group_of[input.value];
                if (g == NONE) continue;
                const at = input.block orelse @as(Block, @intCast(i));
                if (vars[g].home == at) continue;
                try uses.append(s, .{ .value = input.value, .user = @intCast(user), .input = input, .block = at });
            }
        }
    }
    std.mem.sort(Use, uses.items, {}, below);
    return uses.items;
}

const Phi = struct {
    block: Block,
    ty: ssa.IrType,
    /// One for each predecessor.
    inputs: []Id,
    /// What it turned out to be.
    same: Id = NONE,
};

const Walk = struct {
    f: *F,
    a: A,
    /// The value of the variable at hand at the start of each block, where it was asked for.
    here: []Id,
    /// Ids from here on are `phis`.
    base: Id,
    phis: ArrayList(Phi) = .empty,

    fn variable(
        w: *Walk,
        value: Id,
        home: Block,
        copies: []const Copy,
        uses: []Use,
        copy_uses: []const CopyUse,
        simplify_now: bool,
    ) !void {
        @memset(w.here, NONE);
        const f = w.f;
        const ty = f.insts.items(.ty)[value];
        const old = w.phis.items.len;
        const defs: Defs = .{ .value = value, .home = home, .copies = copies };
        for (uses) |*use| {
            // A phi reads its input at the end of the predecessor, all else reads where no definition of its own is.
            use.value = if (use.input.block != null)
                try w.end(defs, ty, use.block)
            else
                try w.start(defs, ty, use.block);
        }
        for (copy_uses) |cu| {
            const target = try w.start(defs, ty, cu.block);
            const v = w.resolve(target);
            w.phis.items[cu.slot].same = if (v == w.base + cu.slot) value else v;
        }
        var next = old;
        while (next < w.phis.items.len) : (next += 1) {
            const phi = w.phis.items[next];
            for (phi.inputs, f.predsOf(phi.block)) |*input, from| input.* = try w.end(defs, ty, from);
        }
        if (simplify_now) w.simplify(old);
    }

    fn end(w: *Walk, defs: Defs, ty: ssa.IrType, block: Block) !Id {
        return defs.at(block) orelse w.start(defs, ty, block);
    }

    fn start(w: *Walk, defs: Defs, ty: ssa.IrType, block: Block) !Id {
        var at = block;
        const found = for (0..w.here.len) |_| {
            if (w.here[at] != NONE) break w.here[at];
            const preds = w.f.predsOf(at);
            // The old definition dominated the use, so every way up ends at one, or in a block that lost its last way
            // in.
            if (preds.len == 0) break defs.value;
            if (preds.len != 1) {
                const id: Id = w.base + @as(Id, @intCast(w.phis.items.len));
                const inputs = try w.a.alloc(Id, preds.len);
                @memset(inputs, NONE);
                try w.phis.append(w.a, .{ .block = at, .ty = ty, .inputs = inputs });
                w.here[at] = id;
                break id;
            }
            if (defs.at(preds[0])) |id| break id;
            at = preds[0];
            // More steps than blocks go round a ring, and the one way into each block of it comes from the ring. So
            // nothing enters it: a loop with two entries lost both. The definition dominates each use that runs, and
            // would have been met on the way, so this use does not run.
        } else defs.value;
        var fill = block;
        while (w.here[fill] == NONE) {
            w.here[fill] = found;
            if (fill == at) break;
            fill = w.f.predsOf(fill)[0];
        }
        return found;
    }

    /// A phi of one value besides itself is that value. Each round takes away at least one.
    fn simplify(w: *Walk, old: usize) void {
        for (old..w.phis.items.len + 1) |_| {
            var changed = false;
            for (w.phis.items[old..], old..) |*phi, i| {
                if (phi.same != NONE) continue;
                var same: Id = NONE;
                for (phi.inputs) |input| {
                    const v = w.resolve(input);
                    if (v == w.base + i or v == same) continue;
                    if (same != NONE) break;
                    same = v;
                } else if (same != NONE) {
                    phi.same = same;
                    changed = true;
                }
            }
            if (!changed) break;
        }
    }

    fn resolve(w: *const Walk, id: Id) Id {
        var v = id;
        var steps: usize = 0;
        while (v >= w.base and w.phis.items[v - w.base].same != NONE) : (steps += 1) {
            assert(steps < w.phis.items.len);
            v = w.phis.items[v - w.base].same;
        }
        return v;
    }

    fn publish(w: *Walk, a: A, s: A, uses: []const Use) !void {
        const f = w.f;
        var plan: Plan = .{ .a = s, .base = f.insts.len };
        const Item = struct { block: Block, phi: Id };
        var left: ArrayList(Item) = .empty;
        for (w.phis.items, 0..) |phi, i| {
            if (phi.same == NONE) {
                assert(phi.block != NONE);
                try left.append(s, .{ .block = phi.block, .phi = @intCast(i) });
            }
        }
        std.mem.sort(Item, left.items, {}, struct {
            fn less(_: void, x: Item, y: Item) bool {
                return if (x.block != y.block) x.block < y.block else x.phi < y.phi;
            }
        }.less);
        const ids = try s.alloc(Id, w.phis.items.len);
        for (left.items, 0..) |item, i| {
            const phi = w.phis.items[item.phi];
            const at: u32 = @intCast(f.phi_incomings.items.len);
            for (phi.inputs, f.predsOf(phi.block)) |input, from| {
                try f.phi_incomings.append(a, .{ .block = from, .value = input });
            }
            ids[item.phi] = try plan.emit(.{
                .op = .phi,
                .ty = phi.ty,
                .lhs = at,
                .rhs = @intCast(phi.inputs.len),
                .aux = phi.block,
            });
            if (i + 1 == left.items.len or left.items[i + 1].block != phi.block)
                try plan.stage(f.blocks.items[phi.block].inst_start + 1, .insert);
        }
        for (left.items) |item| {
            const phi = w.phis.items[item.phi];
            const x = plan.code.items[ids[item.phi] - plan.base];
            for (phi.inputs, f.phi_incomings.items[x.lhs..][0..x.rhs]) |input, *inc| inc.value = w.final(ids, input);
        }
        if (left.items.len == 0) {
            for (uses) |use| use.input.set(f, use.user, w.final(ids, use.value));
            return;
        }
        const ready = try plan.prepare(a, f);
        defer ready.deinit();
        for (uses) |use| use.input.set(f, use.user, w.final(ids, use.value));
        _ = ready.apply();
    }

    fn final(w: *const Walk, ids: []const Id, id: Id) Id {
        const v = w.resolve(id);
        return if (v >= w.base) ids[v - w.base] else v;
    }
};

const Defs = struct {
    value: Id,
    home: Block,
    copies: []const Copy,

    fn at(d: Defs, block: Block) ?Id {
        if (block == d.home) return d.value;
        for (d.copies) |c| if (c.block == block) return c.copy;
        return null;
    }
};

fn firstInst(f: *const F, b: Block) Id {
    return f.blocks.items[b].inst_start + 1;
}

fn evalWord(a: A, f: *const F, args: []const u64) !u64 {
    var m: ssa.Module = .{};
    var vals: [8]ssa.Interp.Value = undefined;
    for (args, 0..) |w, i| vals[i] = .{ .word = w };
    var interp = ssa.Interp.init(a, &m, .{ .fuel = 1 << 12 });
    return (try interp.run(f, vals[0..args.len])).bits();
}

test "repair resolves copy referencing earlier repaired variable (v1 < v2)" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "v1_lt_v2", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const b1 = try b.createBlock();
    const b2 = try b.createBlock();
    const b3 = try b.createBlock();
    const b4 = try b.createBlock();
    const b5 = try b.createBlock();
    const b6 = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const c0 = try b.param(1);
    const c1 = try b.param(2);
    const k1 = try b.constU64(1);
    const k2 = try b.constU64(2);
    const k10 = try b.constU64(10);
    try b.branch(c0, b1, b2);
    b.switchToBlock(b1);
    const v1_raw = try b.add(x, k1);
    try b.jump(b3);
    b.switchToBlock(b2);
    _ = try b.add(x, k2);
    try b.jump(b3);
    b.switchToBlock(b3);
    try b.branch(c1, b4, b5);
    b.switchToBlock(b4);
    const v2_raw = try b.add(v1_raw, k10);
    try b.jump(b6);
    b.switchToBlock(b5);
    try b.jump(b6);
    b.switchToBlock(b6);
    try b.ret(v2_raw);

    var f = try b.finish();
    const v1 = firstInst(&f, b1);
    const v1_copy = firstInst(&f, b2);
    const v2 = firstInst(&f, b4);
    try t.expect(v1 < v2);
    try run(a, &f, &.{
        .{ .value = v1, .block = b2, .copy = v1_copy },
        .{ .value = v2, .block = b5, .copy = v1 },
    }, a);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(u64, 51), try evalWord(a, &f, &.{ 40, 1, 1 }));
    try t.expectEqual(@as(u64, 52), try evalWord(a, &f, &.{ 40, 0, 1 }));
    try t.expectEqual(@as(u64, 41), try evalWord(a, &f, &.{ 40, 1, 0 }));
    try t.expectEqual(@as(u64, 42), try evalWord(a, &f, &.{ 40, 0, 0 }));
}

test "repair resolves reversed ID order (v2 < v1) with distinct reaching defs of v1" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "v2_lt_v1", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const b1 = try b.createBlock();
    const b2 = try b.createBlock();
    const b3 = try b.createBlock();
    const b4 = try b.createBlock();
    const b5 = try b.createBlock();
    const mid = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const c0 = try b.param(1);
    const c1 = try b.param(2);
    const k1 = try b.constU64(1);
    const k2 = try b.constU64(2);
    const k100 = try b.constU64(100);
    try b.branch(c0, b1, b2);
    b.switchToBlock(b1);
    const v2_raw = try b.add(x, k100);
    try b.jump(join);
    b.switchToBlock(b2);
    _ = try b.add(x, k1);
    try b.branch(c1, b4, b3);
    b.switchToBlock(b3);
    _ = try b.add(x, k2);
    try b.jump(b5);
    b.switchToBlock(b4);
    try b.jump(mid);
    b.switchToBlock(b5);
    try b.jump(mid);
    b.switchToBlock(mid);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(v2_raw);

    var f = try b.finish();
    const v2 = firstInst(&f, b1);
    const v1 = firstInst(&f, b2);
    const v1_copy = firstInst(&f, b3);
    try t.expect(v2 < v1);
    // `b4` reaches `v1`, `b5` reaches `v1_copy`; `mid` must keep a phi instead of merging both copies to raw `v1`.
    try run(a, &f, &.{
        .{ .value = v2, .block = b4, .copy = v1 },
        .{ .value = v2, .block = b5, .copy = v1 },
        .{ .value = v1, .block = b3, .copy = v1_copy },
    }, a);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(u64, 140), try evalWord(a, &f, &.{ 40, 1, 1 }));
    try t.expectEqual(@as(u64, 140), try evalWord(a, &f, &.{ 40, 1, 0 }));
    try t.expectEqual(@as(u64, 41), try evalWord(a, &f, &.{ 40, 0, 1 }));
    try t.expectEqual(@as(u64, 42), try evalWord(a, &f, &.{ 40, 0, 0 }));
}

test "repair resolves transitive chain v1 -> v2 -> v3 in reversed ID order" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "chain", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const b1 = try b.createBlock();
    const b2 = try b.createBlock();
    const b3 = try b.createBlock();
    const b4 = try b.createBlock();
    const b5 = try b.createBlock();
    const b6 = try b.createBlock();
    const b7 = try b.createBlock();
    const b8 = try b.createBlock();
    const b9 = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const c0 = try b.param(1);
    const c1 = try b.param(2);
    const c2 = try b.param(3);
    const k1 = try b.constU64(1);
    const k2 = try b.constU64(2);
    const k20 = try b.constU64(20);
    const k30 = try b.constU64(30);
    try b.branch(c0, b1, b2);
    b.switchToBlock(b1);
    const v3_raw = try b.add(x, k30);
    try b.jump(b9);
    b.switchToBlock(b2);
    try b.branch(c1, b3, b4);
    b.switchToBlock(b3);
    _ = try b.add(x, k20);
    try b.jump(b8);
    b.switchToBlock(b4);
    try b.branch(c2, b5, b6);
    b.switchToBlock(b5);
    _ = try b.add(x, k1);
    try b.jump(b7);
    b.switchToBlock(b6);
    _ = try b.add(x, k2);
    try b.jump(b7);
    b.switchToBlock(b7);
    try b.jump(b8);
    b.switchToBlock(b8);
    try b.jump(b9);
    b.switchToBlock(b9);
    try b.ret(v3_raw);

    var f = try b.finish();
    const v3 = firstInst(&f, b1);
    const v2 = firstInst(&f, b3);
    const v1 = firstInst(&f, b5);
    const v1_copy = firstInst(&f, b6);
    try t.expect(v3 < v2);
    try t.expect(v2 < v1);
    try run(a, &f, &.{
        .{ .value = v3, .block = b8, .copy = v2 },
        .{ .value = v2, .block = b7, .copy = v1 },
        .{ .value = v1, .block = b6, .copy = v1_copy },
    }, a);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(@as(u64, 70), try evalWord(a, &f, &.{ 40, 1, 0, 0 }));
    try t.expectEqual(@as(u64, 60), try evalWord(a, &f, &.{ 40, 0, 1, 0 }));
    try t.expectEqual(@as(u64, 41), try evalWord(a, &f, &.{ 40, 0, 0, 1 }));
    try t.expectEqual(@as(u64, 42), try evalWord(a, &f, &.{ 40, 0, 0, 0 }));
}

test "repair resolves mutual cycles and same-block parallel swaps between repaired variables" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Reachable irreducible-loop cycle: `fast1` copies `v1 <- v2` and `fast2` copies `v2 <- v1`.
    {
        var b = try ssa.SsaBuilder.init(a, "cycle", &.{ .u64, .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const b1 = try b.createBlock();
        const m1 = try b.createBlock();
        const exit1 = try b.createBlock();
        const a2 = try b.createBlock();
        const fast2 = try b.createBlock();
        const b2 = try b.createBlock();
        const m2 = try b.createBlock();
        const exit2 = try b.createBlock();
        const a1 = try b.createBlock();
        const fast1 = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const enter_b1 = try b.param(2);
        const exit_m1 = try b.param(3);
        const exit_m2 = try b.param(4);
        const use_fast1 = try b.param(5);
        const use_fast2 = try b.param(6);
        const k1 = try b.constU64(1);
        const k2 = try b.constU64(2);
        try b.branch(enter_b1, b1, b2);
        b.switchToBlock(b1);
        const v1_raw = try b.add(x, k1);
        try b.jump(m1);
        b.switchToBlock(m1);
        try b.branch(exit_m1, exit1, a2);
        b.switchToBlock(exit1);
        try b.ret(v1_raw);
        b.switchToBlock(a2);
        try b.branch(use_fast2, fast2, b2);
        b.switchToBlock(fast2);
        try b.jump(m2);
        b.switchToBlock(b2);
        const v2_raw = try b.add(y, k2);
        try b.jump(m2);
        b.switchToBlock(m2);
        try b.branch(exit_m2, exit2, a1);
        b.switchToBlock(exit2);
        try b.ret(v2_raw);
        b.switchToBlock(a1);
        try b.branch(use_fast1, fast1, b1);
        b.switchToBlock(fast1);
        try b.jump(m1);

        var f = try b.finish();
        const v1 = firstInst(&f, b1);
        const v2 = firstInst(&f, b2);
        try t.expect(v1 < v2);
        try run(a, &f, &.{
            .{ .value = v1, .block = fast1, .copy = v2 },
            .{ .value = v2, .block = fast2, .copy = v1 },
        }, a);
        try ssa.validateFunc(a, &f, null);
        // b1 -> m1 -> a2 -> fast2 -> m2 -> exit2: carries v1 (10 + 1) across fast2.
        try t.expectEqual(@as(u64, 11), try evalWord(a, &f, &.{ 10, 20, 1, 0, 1, 0, 1 }));
        // b2 -> m2 -> a1 -> fast1 -> m1 -> exit1: carries v2 (20 + 2) across fast1.
        try t.expectEqual(@as(u64, 22), try evalWord(a, &f, &.{ 10, 20, 0, 1, 0, 1, 0 }));
        // b1 -> m1 -> a2 -> b2 -> m2 -> exit2: takes original v2 (20 + 2).
        try t.expectEqual(@as(u64, 22), try evalWord(a, &f, &.{ 10, 20, 1, 0, 1, 0, 0 }));
        // b2 -> m2 -> a1 -> b1 -> m1 -> exit1: takes original v1 (10 + 1).
        try t.expectEqual(@as(u64, 11), try evalWord(a, &f, &.{ 10, 20, 0, 1, 0, 0, 0 }));
    }

    // Same-block parallel swap: `v1` and `v2` swap entering `swap`.
    {
        var b = try ssa.SsaBuilder.init(a, "swap", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const swap = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const v1 = try b.param(0);
        const v2 = try b.param(1);
        const do_swap = try b.param(2);
        const k10 = try b.constU64(10);
        try b.branch(do_swap, swap, join);
        b.switchToBlock(swap);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.add(try b.mul(v1, k10), v2));

        var f = try b.finish();
        try run(a, &f, &.{
            .{ .value = 1, .block = swap, .copy = 2 },
            .{ .value = 2, .block = swap, .copy = 1 },
        }, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(u64, 37), try evalWord(a, &f, &.{ 3, 7, 0 }));
        try t.expectEqual(@as(u64, 73), try evalWord(a, &f, &.{ 3, 7, 1 }));
    }

    // Unreachable single-predecessor ring (`r1 <-> r2`) with mutual copies plus a reachable self-copy pass-through.
    {
        var b = try ssa.SsaBuilder.init(a, "ring_and_self", &.{ .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const pass = try b.createBlock();
        const join = try b.createBlock();
        const r1 = try b.createBlock();
        const r2 = try b.createBlock();
        b.switchToBlock(entry);
        const v1 = try b.param(0);
        const v2 = try b.param(1);
        const cond = try b.param(2);
        try b.branch(cond, pass, join);
        b.switchToBlock(pass);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(v1);
        b.switchToBlock(r1);
        try b.jump(r2);
        b.switchToBlock(r2);
        _ = try b.add(v1, v2);
        try b.jump(r1);

        var f = try b.finish();
        try run(a, &f, &.{
            .{ .value = 1, .block = pass, .copy = 1 },
            .{ .value = 1, .block = r1, .copy = 2 },
            .{ .value = 2, .block = r2, .copy = 1 },
        }, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(u64, 9), try evalWord(a, &f, &.{ 9, 4, 0 }));
        try t.expectEqual(@as(u64, 9), try evalWord(a, &f, &.{ 9, 4, 1 }));
    }

    // Same-register types (`u64` value copied from an `i1` comparison result, as legal phis allow).
    {
        var b = try ssa.SsaBuilder.init(a, "same_reg", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const b1 = try b.createBlock();
        const b2 = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const c0 = try b.param(1);
        const k5 = try b.constU64(5);
        try b.branch(c0, b1, b2);
        b.switchToBlock(b1);
        const v_raw = try b.add(x, k5);
        try b.jump(join);
        b.switchToBlock(b2);
        _ = try b.cmp(.cmp_ult, x, k5);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(v_raw);

        var f = try b.finish();
        const v = firstInst(&f, b1);
        const flag = firstInst(&f, b2);
        try t.expectEqual(ssa.IrType.u64, f.insts.items(.ty)[v]);
        try t.expectEqual(ssa.IrType.i1, f.insts.items(.ty)[flag]);
        try run(a, &f, &.{.{ .value = v, .block = b2, .copy = flag }}, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@as(u64, 8), try evalWord(a, &f, &.{ 3, 1 }));
        try t.expectEqual(@as(u64, 1), try evalWord(a, &f, &.{ 3, 0 }));
        try t.expectEqual(@as(u64, 0), try evalWord(a, &f, &.{ 9, 0 }));
    }
}
