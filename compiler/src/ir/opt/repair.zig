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

/// `copy`, at the end of `block`, stands for `value`. The value itself does at the end of its own block.
pub const Copy = struct { value: Id, block: Block, copy: Id };

const Use = struct { value: Id, user: Id, input: ssa.Operand, block: Block };

/// The copies are in the order of their values. Uses in the block of a definition read that definition already.
pub fn run(a: A, f: *F, copies: []const Copy, scratch: A) !void {
    if (copies.len == 0) return;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    const uses = try find(s, f, copies);
    var w: Walk = .{ .f = f, .a = s, .here = try s.alloc(Id, f.blocks.items.len), .base = @intCast(f.insts.len) };
    var first: usize = 0;
    var use: usize = 0;
    while (first < copies.len) {
        const value = copies[first].value;
        var last = first;
        while (last < copies.len and copies[last].value == value) last += 1;
        const from = use;
        while (use < uses.len and uses[use].value == value) use += 1;
        if (from != use) try w.variable(value, copies[first..last], uses[from..use]);
        first = last;
    }
    try w.publish(a, s, uses);
}

fn below(_: void, x: Use, y: Use) bool {
    return if (x.value != y.value) x.value < y.value else x.user < y.user;
}

/// The uses that another definition can reach.
fn find(s: A, f: *const F, copies: []const Copy) ![]Use {
    const homes = try s.alloc(Block, f.insts.len);
    @memset(homes, NONE);
    for (copies) |c| homes[c.value] = 0;
    for (f.blocks.items, 0..) |b, i| {
        for (homes[b.inst_start..b.inst_end]) |*home| {
            if (home.* != NONE) home.* = @intCast(i);
        }
    }
    var uses: std.ArrayList(Use) = .empty;
    for (f.blocks.items, 0..) |b, i| {
        for (b.inst_start + 1..b.inst_end) |user| {
            var inputs = f.operands(user);
            while (inputs.next()) |input| {
                if (input.value >= homes.len or homes[input.value] == NONE) continue;
                const at = input.block orelse @as(Block, @intCast(i));
                if (homes[input.value] == at) continue;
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
    phis: std.ArrayList(Phi) = .empty,

    fn variable(w: *Walk, value: Id, copies: []const Copy, uses: []Use) !void {
        @memset(w.here, NONE);
        const f = w.f;
        const home = for (f.blocks.items, 0..) |b, i| {
            if (b.inst_start < value and value < b.inst_end) break @as(Block, @intCast(i));
        } else unreachable;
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
        var next = old;
        while (next < w.phis.items.len) : (next += 1) {
            const phi = w.phis.items[next];
            for (phi.inputs, f.predsOf(phi.block)) |*input, from| input.* = try w.end(defs, ty, from);
        }
        w.simplify(old);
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
                } else {
                    phi.same = same;
                    changed = true;
                }
            }
            if (!changed) break;
        }
    }

    fn resolve(w: *const Walk, id: Id) Id {
        var v = id;
        while (v >= w.base and w.phis.items[v - w.base].same != NONE) v = w.phis.items[v - w.base].same;
        return v;
    }

    fn publish(w: *Walk, a: A, s: A, uses: []const Use) !void {
        const f = w.f;
        var plan: Plan = .{ .a = s, .base = f.insts.len };
        const Item = struct { block: Block, phi: Id };
        var left: std.ArrayList(Item) = .empty;
        for (w.phis.items, 0..) |phi, i| {
            if (phi.same == NONE) try left.append(s, .{ .block = phi.block, .phi = @intCast(i) });
        }
        std.mem.sort(Item, left.items, {}, struct {
            fn less(_: void, x: Item, y: Item) bool {
                return x.block < y.block;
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
