//! Change private storage only. The canonical layout remains the answer for
//! constants, ABI, pointer arithmetic and every other observer of a type.
const std = @import("std");
const remap = @import("remap.zig");
const ssa = remap.ssa;
const Tree = @import("loop_tree.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const none = ssa.NONE;

const Heat = struct {
    depth: u8 = 0,
    header: u32 = none,

    fn at(tree: []const Tree.Node, block: u32) Heat {
        const h = if (tree[block].header) block else tree[block].parent;
        var hot: Heat = .{ .header = h };
        var p = h;
        while (p != none and hot.depth < 16) : (p = tree[p].parent) hot.depth += 1;
        return hot;
    }

    fn before(x: Heat, y: Heat) bool {
        if (x.depth != y.depth) return x.depth > y.depth;
        return x.header < y.header;
    }
};

fn offset(x: *ssa.Inst) *u32 {
    return if (x.op.isStore()) &x.aux else &x.rhs;
}

const Storage = struct {
    slot: u32,
    size: u32,
    width: u32 = 0,
    rank: [32]u32 = undefined,

    // Closed set of uses. A call, returned address, phi, pointer comparison,
    // atomic or even storing the address as data leaves the entire slot alone.
    fn private(s: *Storage, f: *const F) bool {
        for (f.call_args.items) |v| if (v == s.slot) return false;
        for (f.phi_incomings.items) |p| if (p.value == s.slot) return false;
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            for (remap.inputs(&x)) |input| {
                const id = input orelse continue;
                if (id.* != s.slot) continue;
                const w = x.op.accessWidth();
                if (id != &x.lhs or w == 0) return false;
                if (s.width != 0 and s.width != w) return false;
                s.width = w;
                const off = offset(&x).*;
                if (off % w != 0 or off > s.size - w) return false;
            }
        }
        return s.width != 0 and s.size % s.width == 0 and s.size / s.width <= s.rank.len;
    }

    // Group fields by the deepest loop that reads them. Source offsets
    // break ties. Uniform aligned cells give a bijection even across casts.
    fn order(s: *Storage, f: *const F, tree: []const Tree.Node) bool {
        var heat: [32]Heat = @splat(.{});
        for (f.blocks.items, 0..) |block, b| {
            const hot = Heat.at(tree, @intCast(b));
            if (hot.depth == 0) continue;
            for (block.inst_start..block.inst_end) |i| {
                const x = f.insts.get(i);
                if (x.lhs != s.slot or x.op.accessWidth() == 0 or x.op.isStore()) continue;
                const field = &heat[x.rhs / s.width];
                if (hot.before(field.*)) field.* = hot;
            }
        }
        const fields = heat[0 .. s.size / s.width];
        var changed = false;
        for (fields, 0..) |x, i| {
            var rank: u32 = 0;
            for (fields, 0..) |y, j| {
                if (y.before(x) or (j < i and !x.before(y))) rank += 1;
            }
            s.rank[i] = rank;
            changed = changed or rank != i;
        }
        return changed;
    }

    fn apply(s: *const Storage, f: *F) void {
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (x.lhs != s.slot or x.op.accessWidth() == 0) continue;
            const off = offset(&x);
            off.* = s.rank[off.* / s.width] * s.width;
            f.insts.set(i, x);
        }
    }
};

pub fn run(f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 2) return false;
    var budget: u32 = 4;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .stack_alloc) continue;
        const slot = f.insts.get(i);
        if (slot.aux != none or slot.lhs < 64 or slot.lhs > 256) continue;
        if (budget == 0) break;
        budget -= 1;
        var s: Storage = .{ .slot = @intCast(i), .size = slot.lhs };
        if (!s.private(f)) continue;
        var d = try @import("dom.zig").computeDominators(scratch, f);
        defer d.deinit(scratch);
        const tree = try Tree.build(scratch, f, &d);
        defer scratch.free(tree);
        if (!s.order(f, tree)) continue;
        s.apply(f);
        return true;
    }
    return false;
}
