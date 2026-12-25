const std = @import("std");
const row = @import("../../effect.zig");
const A = std.mem.Allocator;
const Row = row.Row;
const unseen = std.math.maxInt(u32);

// Reverse postorder of the transpose visits sink components first. Union is
// idempotent, so a component settles in one pass without requeuing callers.
// `cycle`: what each member of a cycle has by that alone.
pub fn settle(Bits: type, a: A, starts: []const usize, edges: []const u32, local: []Bits, cycle: Bits) ![]Bits {
    return settleMasked(Bits, a, starts, edges, local, cycle, null);
}

pub fn settleMasked(
    Bits: type,
    a: A,
    starts: []const usize,
    edges: []const u32,
    local: []Bits,
    cycle: Bits,
    trusted: ?[]const Bits,
) ![]Bits {
    return solve(Bits, a, starts, edges, local, cycle, trusted, null);
}

/// A candidate has the same local effects, trust mask and ordered callees.
/// Discard it if any callee changed, including through a recursive edge.
pub const Previous = struct { row: Row, recursive: Row };

pub fn solve(
    Bits: type,
    a: A,
    starts: []const usize,
    edges: []const u32,
    local: []Bits,
    cycle: Bits,
    trusted: ?[]const Bits,
    previous: ?[]?Previous,
) ![]Bits {
    const n = local.len;
    // Trust in all that a vertex does not do by itself ends every path there, so no cycle goes through it.
    const ends = try a.alloc(bool, n);
    for (ends, local, 0..) |*end, own, v| end.* = if (trusted) |m| m[v] | own == std.math.maxInt(Bits) else false;
    const rev = try a.alloc(usize, n + 1);
    @memset(rev, 0);
    for (0..n) |i| {
        if (!ends[i]) {
            for (edges[starts[i]..starts[i + 1]]) |to| {
                rev[to] += 1;
            }
        }
    }
    for (1..n + 1) |i| rev[i] += rev[i - 1];
    const callers = try a.alloc(u32, edges.len);
    for (0..n) |i| {
        if (!ends[i]) {
            for (edges[starts[i]..starts[i + 1]]) |to| {
                rev[to] -= 1;
                callers[rev[to]] = @intCast(i);
            }
        }
    }
    const order = try a.alloc(u32, n);
    const stack = try a.alloc(u32, n);
    const cursor = try a.dupe(usize, rev);
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    const rows = try a.alloc(Bits, n);
    @memset(rows, 0);
    if (previous) |old| {
        var len: usize = 0;
        for (old, 0..) |x, i| {
            if (x == null) {
                stack[len] = @intCast(i);
                len += 1;
            }
        }
        var at: usize = 0;
        while (at < len) : (at += 1) {
            const v = stack[at];
            for (callers[rev[v]..rev[v + 1]]) |caller| {
                if (old[caller] == null) continue;
                old[caller] = null;
                stack[len] = caller;
                len += 1;
            }
        }
        for (old, 0..) |x, i| {
            if (x) |hit| {
                seen[i] = true;
                rows[i] = @intCast(hit.row);
                local[i] |= @intCast(hit.recursive);
            }
        }
    }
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
    if (previous) |old| {
        for (old, 0..) |x, i| {
            if (x != null) seen[i] = false;
        }
    }
    for (order[end..]) |root| {
        if (!seen[root]) continue;
        seen[root] = false;
        stack[0] = root;
        var count: usize = 1;
        var i: usize = 0;
        var summary: Bits = 0;
        var recursive = false;
        var masked = false;
        while (i < count) : (i += 1) {
            const v = stack[i];
            if (trusted) |m| masked = masked or m[v] != 0;
            summary |= local[v];
            if (!ends[v]) {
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
        }
        for (stack[0..count]) |v| {
            if (recursive or count > 1) local[v] |= cycle;
            if (!masked) rows[v] = summary | local[v];
        }
        if (!masked) continue;

        // Trust cuts only selected effects at one vertex. Members of this
        // component can disagree, so propagate changes to their callers.
        const masks = trusted.?;
        for (stack[0..count]) |v| cursor[v] = 1;
        while (count != 0) {
            count -= 1;
            const v = stack[count];
            cursor[v] = 0;
            var bits = local[v];
            for (edges[starts[v]..starts[v + 1]]) |next| bits |= rows[next];
            bits &= ~masks[v];
            if (bits == rows[v]) continue;
            rows[v] = bits;
            // Callers outside this component have yet to be visited.
            for (callers[rev[v]..rev[v + 1]]) |caller| {
                if (seen[caller] or cursor[caller] != 0) continue;
                stack[count] = caller;
                count += 1;
                cursor[caller] = 1;
            }
        }
    }
    return rows;
}

pub fn witness(
    a: A,
    starts: []const usize,
    edges: []const u32,
    local: []const Row,
    rows: []const Row,
    root: u32,
    mask: Row,
) ![]const u32 {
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
            if (parent[next] != unseen or rows[next] & mask == 0) continue;
            parent[next] = v;
            queue[len] = next;
            len += 1;
        }
    }
    return error.MissingEffectWitness;
}
