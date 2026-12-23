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
    stride: u32 = 0,
    rank: [32]u32 = undefined,

    fn displacement(s: *const Storage, x: ssa.Inst) ?u32 {
        if (x.op != .add or x.ty != .u64) return null;
        if (x.lhs == s.slot) return x.rhs;
        if (x.rhs == s.slot) return x.lhs;
        return null;
    }

    fn address(s: *const Storage, f: *const F, v: u32) bool {
        return v == s.slot or (v < f.insts.len and s.displacement(f.insts.get(v)) != null);
    }

    fn rowStride(f: *const F, id: u32) ?u32 {
        if (id >= f.insts.len) return null;
        const x = f.insts.get(id);
        if (x.ty != .u64 or (x.op != .shl and x.op != .mul)) return null;
        if (x.rhs >= f.insts.len) return null;
        const literal = f.insts.get(x.rhs);
        if (literal.op != .const_u64) return null;
        const n = literal.constVal();
        if (x.op == .shl) return if (n <= 8) @as(u32, 1) << @intCast(n) else null;
        if (n == 0 or n > 256 or n & (n - 1) != 0) return null;
        return @intCast(n);
    }

    // Closed set of uses. A call, returned address, phi, pointer comparison,
    // atomic or even storing the address as data leaves the entire slot alone.
    fn private(s: *Storage, f: *const F) bool {
        for (f.call_args.items) |v| if (s.address(f, v)) return false;
        for (f.phi_incomings.items) |p| if (s.address(f, p.value)) return false;
        var end: u32 = 0;
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            for (remap.inputs(&x)) |input| {
                const id = input orelse continue;
                if (!s.address(f, id.*)) continue;
                if (id.* == s.slot) {
                    if (s.displacement(x)) |delta| {
                        const stride = rowStride(f, delta) orelse return false;
                        if (s.stride != 0 and s.stride != stride) return false;
                        s.stride = stride;
                        continue;
                    }
                }
                const w = x.op.accessWidth();
                if (id != &x.lhs or w == 0) return false;
                if (s.width != 0 and s.width != w) return false;
                s.width = w;
                const off = offset(&x).*;
                if (off % w != 0 or off > s.size - w) return false;
                if (id.* != s.slot) end = @max(end, off + w);
            }
        }
        if (s.stride == 0) s.stride = s.size;
        if (s.size % s.stride != 0 or end > s.stride or s.width == 0) return false;
        return s.stride % s.width == 0 and s.stride / s.width <= s.rank.len;
    }

    // Group fields by the deepest loop that reads them. Source offsets
    // break ties. Uniform aligned cells give a bijection even across casts.
    fn order(s: *Storage, f: *const F, tree: []const Tree.Node) bool {
        var heat: [32]Heat = @splat(.{});
        var indexed = false;
        for (f.blocks.items, 0..) |block, b| {
            const hot = Heat.at(tree, @intCast(b));
            if (hot.depth == 0) continue;
            for (block.inst_start..block.inst_end) |i| {
                const x = f.insts.get(i);
                if (x.op.accessWidth() == 0 or x.op.isStore() or !s.address(f, x.lhs)) continue;
                // A loop-invariant row does not make a column scan.
                indexed = indexed or (x.lhs != s.slot and x.lhs >= block.inst_start and x.lhs < block.inst_end);
                const field = &heat[(x.rhs % s.stride) / s.width];
                if (hot.before(field.*)) field.* = hot;
            }
        }
        const fields = heat[0 .. s.stride / s.width];
        if (s.size != s.stride) {
            if (!indexed or s.size / s.stride < 8) return false;
            var reads: usize = 0;
            for (fields) |field| reads += @intFromBool(field.depth != 0);
            if (reads * 2 > fields.len) return false;
        }
        var changed = s.size != s.stride;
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

    fn apply(s: *const Storage, f: *F, a: A, scratch: A) !void {
        var plan: @import("rewrite.zig") = .{ .a = scratch, .base = f.insts.len };
        defer plan.deinit();
        const rows = s.size / s.stride;
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (s.displacement(x)) |delta| {
                if (rows == 1) continue;
                // Divide the original byte displacement, preserving wrap in
                // the index multiply. Its low stride bits are known zero.
                _ = try plan.binary(.add, s.slot, try plan.immediate(.lsr, delta, @ctz(s.stride / s.width)));
            } else {
                if (x.op.accessWidth() == 0 or !s.address(f, x.lhs)) continue;
                const off = offset(&x);
                const field = (off.* % s.stride) / s.width;
                const at = (s.rank[field] * rows + off.* / s.stride) * s.width;
                if (at == off.*) continue;
                off.* = at;
                _ = try plan.emit(x);
            }
            try plan.stage(@intCast(i), .replace);
        }
        try plan.prepare(a, f);
        plan.apply(f);
    }
};

pub fn run(a: A, f: *F, scratch: A) !bool {
    // A zero sample count marks the function cold. Function samples
    // cannot distinguish two loops in the same function.
    if (f.attrs.cold or f.blocks.items.len < 2) return false;
    var budget: u32 = 4;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .stack_alloc) continue;
        const slot = f.insts.get(i);
        if (slot.aux != none or slot.lhs < 64) continue;
        if (budget == 0) break;
        budget -= 1;
        var s: Storage = .{ .slot = @intCast(i), .size = slot.lhs };
        if (!s.private(f)) continue;
        var d = try @import("dom.zig").computeDominators(scratch, f);
        defer d.deinit(scratch);
        const tree = try Tree.build(scratch, f, &d);
        defer scratch.free(tree);
        if (!s.order(f, tree)) continue;
        try s.apply(f, a, scratch);
        return true;
    }
    return false;
}
