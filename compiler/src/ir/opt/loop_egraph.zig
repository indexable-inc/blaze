//! Equality saturation for wrapping u64 arithmetic. Phis and effects are
//! leaves, so the expression graph is acyclic even on a backedge. Each
//! e-node retains its original instruction and a normalized alternative.
//! Rules consume only child classes: RPO reaches closure in one bottom-up
//! sweep without enumerating associative permutations.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const limit = 64;

const Form = struct {
    kind: enum { leaf, scale, mask, xor_pair },
    base: u32,
    arg: u64 = 0,

    fn bucket(self: Form) u6 {
        const mixed = (self.arg ^ (self.arg >> 32) ^ self.base) *% 0x9e3779b97f4a7c15;
        return @truncate(mixed >> 58);
    }

    fn leaf(id: u32) Form {
        return .{ .kind = .leaf, .base = id };
    }

    fn scaled(self: Form, id: u32) Form {
        return if (self.kind == .scale) self else .{ .kind = .scale, .base = id, .arg = 1 };
    }
};

const Node = struct {
    block: u32,
    id: u32,
    class: u32,
    form: Form,
    next: u8,
};

const Graph = struct {
    nodes: [limit]Node = undefined,
    len: usize = 0,
    f: *ssa.Function,
    tree: *const dom.DomInfo,
    by_id: []u8,
    heads: [limit]u8 = undefined,
    uses: []u8,
    counted: bool = false,

    fn lookup(g: *Graph, id: u32) ?*Node {
        // A stale entry from the previous loop cannot match both checks.
        const slot = g.by_id[id];
        if (slot < g.len and g.nodes[slot].id == id) return &g.nodes[slot];
        return null;
    }

    fn classOf(g: *Graph, id: u32) u32 {
        return if (g.lookup(id)) |n| n.class else id;
    }

    fn formOf(g: *Graph, id: u32) Form {
        return if (g.lookup(id)) |n| n.form else .leaf(id);
    }

    fn constant(g: *Graph, id: u32) ?u64 {
        const inst = g.f.insts.get(id);
        return if (inst.op == .const_u64) inst.constVal() else null;
    }

    fn normalize(g: *Graph, id: u32, op: ssa.Op, a: u32, b: u32) Form {
        const x = g.formOf(a);
        const y = g.formOf(b);
        switch (op) {
            .add => {
                const l = x.scaled(a);
                const r = y.scaled(b);
                if (l.base == r.base) return .{ .kind = .scale, .base = l.base, .arg = l.arg +% r.arg };
            },
            .mul, .shl => {
                const c = g.constant(b) orelse return .leaf(id);
                if (op == .shl and c >= 64) return .leaf(id);
                const s = x.scaled(a);
                const factor = if (op == .mul) c else @as(u64, 1) << @intCast(c);
                return .{ .kind = .scale, .base = s.base, .arg = s.arg *% factor };
            },
            .bit_and => {
                const mask = g.constant(b) orelse return .leaf(id);
                if (x.kind == .mask) return .{ .kind = .mask, .base = x.base, .arg = x.arg & mask };
                return .{ .kind = .mask, .base = a, .arg = mask };
            },
            .bit_xor => {
                for ([_]Form{ x, y }, [_]u32{ b, a }) |pair, other| {
                    if (pair.kind != .xor_pair) continue;
                    if (pair.base == other) return .leaf(@intCast(pair.arg));
                    if (pair.arg == other) return .leaf(pair.base);
                }
                return .{ .kind = .xor_pair, .base = @min(a, b), .arg = @max(a, b) };
            },
            else => unreachable,
        }
        return .leaf(id);
    }

    fn mark(g: *Graph, id: u32) void {
        if (id < g.uses.len) g.uses[id] +|= 1;
    }

    // Count even non-value fields conservatively. False positives only
    // prevent recycling. Include off-block and side-table users.
    fn countUses(g: *Graph) void {
        @memset(g.uses, 0);
        for (g.f.insts.items(.lhs), g.f.insts.items(.rhs), g.f.insts.items(.aux)) |l, r, aux| {
            g.mark(l);
            g.mark(r);
            g.mark(aux);
        }
        for (g.f.phi_incomings.items) |p| g.mark(p.value);
        for (g.f.call_args.items) |v| g.mark(v);
        g.counted = true;
    }

    fn immediate(g: *Graph, inst: ssa.Inst, base: u32, value: u64) ?u32 {
        const args = [_]u32{ inst.lhs, inst.rhs };
        for (args) |v| if (g.constant(v) == value) return v;
        // Recycle only a private arithmetic intermediate. Remove its old
        // class from congruence lookup before publishing the constant.
        for (args) |v| {
            if (v == base) continue;
            const n = g.lookup(v) orelse continue;
            if (!g.counted) g.countUses();
            if (g.uses[v] != 1) continue;
            n.id = ssa.NONE;
            g.f.insts.set(v, ssa.Inst.makeConst(.u64, value));
            return v;
        }
        return null;
    }

    fn visit(g: *Graph, block: u32, id: u32) bool {
        const inst = g.f.insts.get(id);
        switch (inst.op) {
            .add, .mul, .shl, .bit_xor, .bit_and => {},
            else => return false,
        }
        const types = g.f.insts.items(.ty);
        if (inst.ty != .u64 or types[inst.lhs] != .u64 or types[inst.rhs] != .u64) return false;
        var a = g.classOf(inst.lhs);
        var b = g.classOf(inst.rhs);
        if (inst.op != .shl and g.constant(a) != null) std.mem.swap(u32, &a, &b);
        var form = g.normalize(id, inst.op, a, b);
        var class = id;
        if (form.kind == .leaf) {
            class = form.base;
            form = g.formOf(class);
        } else {
            // Sibling arms need separate representatives.
            var slot = g.heads[form.bucket()];
            while (slot != limit) : (slot = g.nodes[slot].next) {
                const n = g.nodes[slot];
                if (n.id != ssa.NONE and std.meta.eql(n.form, form) and g.tree.dominates(n.block, block)) {
                    class = n.class;
                    break;
                }
            }
        }
        defer {
            const head = &g.heads[form.bucket()];
            g.nodes[g.len] = .{ .id = id, .class = class, .block = block, .form = form, .next = head.* };
            g.by_id[id] = @intCast(g.len);
            head.* = @intCast(g.len);
            g.len += 1;
        }
        const replacement: ssa.Inst = if (class != id)
            .{ .op = .copy, .ty = .u64, .lhs = class }
        else switch (form.kind) {
            .scale, .mask => blk: {
                if (form.arg == 0) break :blk ssa.Inst.makeConst(.u64, 0);
                const scale = form.kind == .scale;
                if (scale and (!std.math.isPowerOfTwo(form.arg) or form.arg == 1)) return false;
                const op: ssa.Op = if (scale) .shl else .bit_and;
                if (inst.op == op and form.base == a) return false;
                const imm = g.immediate(inst, form.base, if (scale) @ctz(form.arg) else form.arg) orelse return false;
                break :blk .{ .op = op, .ty = .u64, .lhs = form.base, .rhs = imm };
            },
            else => return false,
        };
        if (g.counted) {
            g.mark(replacement.lhs);
            g.mark(replacement.rhs);
        }
        g.f.insts.set(id, replacement);
        return true;
    }
};

fn earlier(rpo: []const u32, a: u32, b: u32) bool {
    return rpo[a] < rpo[b];
}

pub fn run(scratch: std.mem.Allocator, f: *ssa.Function, module: ?*const ssa.Module) !u32 {
    const blocks = f.blocks.items;
    // Bound dominator workspace and use counts well below the 128 KiB slab.
    if (blocks.len < 2 or blocks.len > 1024 or f.insts.len > 8192 or ssa.isColdFunctionName(f.name)) return 0;
    scan: for (blocks, 0..) |blk, h| {
        if (blk.preds_len == 0) continue;
        for (f.predsOf(@intCast(h))) |p| if (p >= h) break :scan;
    } else return 0;
    const tree = try dom.computeDominators(scratch, f);
    const graph = try scratch.create(Graph);
    graph.* = .{
        .f = f,
        .tree = &tree,
        .uses = try scratch.alloc(u8, f.insts.len),
        .by_id = try scratch.alloc(u8, f.insts.len),
    };
    @memset(graph.by_id, limit);
    var headers: std.StaticBitSet(1024) = .empty;
    for (tree.rpo_order[1..]) |h| {
        for (f.predsOf(h)) |p| if (tree.dominates(h, p)) {
            headers.set(h);
            break;
        };
    }
    var changed: u32 = 0;
    loops: for (tree.rpo_order[1..]) |h| {
        if (!headers.isSet(h)) continue;
        var body: [limit]u32 = undefined;
        body[0] = h;
        var len: usize = 1;
        var seen: std.StaticBitSet(1024) = .empty;
        seen.set(h);
        var size: usize = 0;
        var cursor: usize = 0;
        while (cursor < len) : (cursor += 1) {
            const block = body[cursor];
            const blk = blocks[block];
            size += blk.inst_end - blk.inst_start;
            if (size > limit or f.isColdBlock(block, module)) continue :loops;
            for (f.predsOf(block)) |p| {
                if (seen.isSet(p) or tree.idom[p] == ssa.NONE or !tree.dominates(h, p)) continue;
                if (headers.isSet(p) or len == limit) continue :loops;
                seen.set(p);
                body[len] = p;
                len += 1;
            }
        }
        std.mem.sortUnstable(u32, body[0..len], tree.rpo_num, earlier);
        graph.len = 0;
        @memset(&graph.heads, limit);
        for (body[0..len]) |b| {
            const blk = blocks[b];
            for (blk.inst_start..blk.inst_end) |i| changed += @intFromBool(graph.visit(b, @intCast(i)));
        }
    }
    return changed;
}
