const std = @import("std");
const row = @import("../../effect.zig");
const A = std.mem.Allocator;
const Row = row.Row;
const unseen = std.math.maxInt(u32);

// Reverse postorder of the transpose visits sink components first. Union is
// idempotent, so a component settles in one pass without requeuing callers.
// `cycle`: what each member of a cycle has by that alone.
pub fn settle(Bits: type, a: A, starts: []const usize, edges: []const u32, local: []Bits, cycle: Bits) ![]Bits {
    return solve(Bits, a, starts, edges, local, cycle, null);
}

pub fn solve(Bits: type, a: A, starts: []const usize, edges: []const u32, local: []Bits, cycle: Bits, trusted: ?[]const Bits) ![]Bits {
    const n = local.len;
    const rev = try a.alloc(usize, n + 1);
    @memset(rev, 0);
    for (edges) |to| rev[to] += 1;
    for (1..n + 1) |i| rev[i] += rev[i - 1];
    const callers = try a.alloc(u32, edges.len);
    for (0..n) |i| for (edges[starts[i]..starts[i + 1]]) |to| {
        rev[to] -= 1;
        callers[rev[to]] = @intCast(i);
    };
    const order = try a.alloc(u32, n);
    const stack = try a.alloc(u32, n);
    const cursor = try a.dupe(usize, rev);
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    var end = n;
    for (0..n) |root| {
        if (seen[root]) continue;
        seen[root] = true;
        stack[0] = @intCast(root);
        var depth: usize = 1;
        while (depth != 0) {
            const v = stack[depth - 1];
            if (cursor[v] == rev[v + 1]) {
                depth -= 1;
                end -= 1;
                order[end] = v;
                continue;
            }
            const next = callers[cursor[v]];
            cursor[v] += 1;
            if (seen[next]) continue;
            seen[next] = true;
            stack[depth] = next;
            depth += 1;
        }
    }
    const rows = try a.alloc(Bits, n);
    @memset(rows, 0);
    for (order) |root| {
        if (!seen[root]) continue;
        seen[root] = false;
        stack[0] = root;
        var count: usize = 1;
        var i: usize = 0;
        var summary: Bits = 0;
        var recursive = false;
        while (i < count) : (i += 1) {
            const v = stack[i];
            summary |= local[v];
            for (edges[starts[v]..starts[v + 1]]) |next| {
                if (next == v) recursive = true;
                if (!seen[next]) {
                    summary |= rows[next];
                    continue;
                }
                seen[next] = false;
                stack[count] = next;
                count += 1;
            }
        }
        for (stack[0..count]) |v| {
            if (recursive or count > 1) local[v] |= cycle;
            rows[v] = summary | local[v];
        }
    }
    // Trust can split a recursive component differently for each effect. Keep
    // the cycle seeds, then propagate only bits that cross each boundary.
    if (trusted) |masks| {
        var len: usize = 0;
        for (local, masks, 0..) |*seed, mask, i| {
            seed.* &= ~mask;
            rows[i] = seed.*;
            if (seed.* == 0) continue;
            stack[len] = @intCast(i);
            seen[i] = true;
            len += 1;
        }
        while (len != 0) {
            len -= 1;
            const v = stack[len];
            seen[v] = false;
            for (callers[rev[v]..rev[v + 1]]) |caller| {
                const added = rows[v] & ~(masks[caller] | rows[caller]);
                if (added == 0) continue;
                rows[caller] |= added;
                if (seen[caller]) continue;
                seen[caller] = true;
                stack[len] = caller;
                len += 1;
            }
        }
    }
    return rows;
}

pub fn witness(a: A, starts: []const usize, edges: []const u32, local: []const Row, root: u32, mask: Row, trusted: ?[]const Row) ![]const u32 {
    const parent = try a.alloc(u32, local.len);
    @memset(parent, unseen);
    const queue = try a.alloc(u32, local.len);
    queue[0] = root;
    parent[root] = root;
    var len: usize = 1;
    var i: usize = 0;
    while (i < len) : (i += 1) {
        const v = queue[i];
        if (local[v] & mask != 0) {
            var j = queue.len;
            var p = v;
            while (true) : (p = parent[p]) {
                j -= 1;
                queue[j] = p;
                if (p == root) return queue[j..];
            }
        }
        for (edges[starts[v]..starts[v + 1]]) |next| {
            if (parent[next] != unseen) continue;
            if (trusted) |masks| if (masks[next] & mask != 0) continue;
            parent[next] = v;
            queue[len] = next;
            len += 1;
        }
    }
    return error.MissingEffectWitness;
}
