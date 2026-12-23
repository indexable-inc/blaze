//! Direct members of each natural loop. A nested header stands for the
//! whole child loop. Unreachable and irreducible backedges do not make loops.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const dom = @import("dom.zig");
const none = ssa.NONE;

pub const Node = struct {
    parent: u32 = none,
    first: u32 = none,
    next: u32 = none,
    header: bool = false,
};

fn representative(up: []u32, start: u32) u32 {
    var b = start;
    while (up[b] != b) {
        up[b] = up[up[b]];
        b = up[b];
    }
    return b;
}

pub fn build(a: std.mem.Allocator, f: *const ssa.Function, d: *const dom.DomInfo) ![]Node {
    const nodes = try a.alloc(Node, f.blocks.items.len);
    errdefer a.free(nodes);
    @memset(nodes, .{});
    const up = try a.alloc(u32, nodes.len);
    defer a.free(up);
    for (up, 0..) |*p, i| p.* = @intCast(i);

    // Inner loops first. Collapse an assigned member immediately so that
    // predecessors of a nested loop need only be visited at its header.
    var i = d.rpo_order.len;
    while (i != 0) {
        i -= 1;
        const h = d.rpo_order[i];
        var b = h;
        var tail = none;
        while (true) {
            for (f.predsOf(b)) |pred| {
                if (!d.dominates(h, pred)) continue;
                nodes[h].header = true;
                const p = representative(up, pred);
                if (p == h) continue;
                up[p] = h;
                nodes[p].parent = h;
                if (tail == none) nodes[h].first = p else nodes[tail].next = p;
                tail = p;
            }
            b = if (b == h) nodes[h].first else nodes[b].next;
            if (b == none) break;
        }
    }
    return nodes;
}
