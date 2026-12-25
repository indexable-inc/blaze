//! Which nominal types own themselves with a larger argument each time, as `struct F<T>(T, Option<Box<F<Vec<T>>>>)`
//! does: what the end of such a value ends has no end. rustc walks until a limit and says E0320.
//!
//! A node is a parameter of a definition. Where the end of `A<.., T, ..>` ends a `B<.., X, ..>` and `X` names `T`,
//! there is an edge from `T` to the parameter that `X` is for, and it grows if `X` is more than `T`. An edge that
//! grows and lies on a circle is taken again and again, whatever the arguments are.
const std = @import("std");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;

/// The definition by its place in a list, and the parameter.
pub const Node = packed struct(u64) { def: u32, param: u32 };
const none = std.math.maxInt(u32);

pub const Edges = struct {
    list: ArrayList(struct { from: Node, to: Node, grows: bool }) = .empty,
    grows: bool = false,

    pub fn deinit(s: *Edges, a: A) void {
        s.list.deinit(a);
    }

    pub fn clear(s: *Edges) void {
        s.list.clearRetainingCapacity();
        s.grows = false;
    }

    pub fn add(s: *Edges, a: A, from: Node, to: Node, grows: bool) !void {
        try s.list.append(a, .{ .from = from, .to = to, .grows = grows });
        s.grows = s.grows or grows;
    }

    /// The definitions with a parameter that grows on a circle. The caller owns the list.
    pub fn endless(s: *const Edges, a: A) ![]const u32 {
        if (!s.grows) return &.{};
        var arena: std.heap.ArenaAllocator = .init(a);
        defer arena.deinit();
        const own = arena.allocator();
        var ids: std.array_hash_map.Auto(Node, void) = .empty;
        const ends = try own.alloc([2]u32, s.list.items.len);
        for (s.list.items, ends) |e, *out| {
            for ([_]Node{ e.from, e.to }, out) |n, *id| {
                id.* = @intCast((try ids.getOrPut(own, n)).index);
            }
        }
        const nodes = try own.alloc(Circles.Row, ids.count());
        @memset(nodes, .{});
        const next = try own.alloc(u32, ends.len);
        for (ends, next, 0..) |e, *link, i| {
            link.* = nodes[e[0]].edge;
            nodes[e[0]].edge = @intCast(i);
        }
        var w: Circles = .{ .a = own, .nodes = nodes, .ends = ends, .next = next };
        for (0..nodes.len) |i| if (nodes[i].order == none) try w.enter(@intCast(i));
        var out: ArrayList(u32) = .empty;
        errdefer out.deinit(a);
        for (s.list.items, ends) |e, at| {
            if (e.grows and nodes[at[0]].circle == nodes[at[1]].circle) try out.append(a, e.from.def);
        }
        return out.toOwnedSlice(a);
    }
};

/// Tarjan's strongly connected components, with a stack of its own: a chain of definitions can be long.
const Circles = struct {
    const Row = struct { edge: u32 = none, order: u32 = none, low: u32 = none, circle: u32 = none };
    a: A,
    nodes: []Row,
    ends: []const [2]u32,
    next: []const u32,
    count: u32 = 0,
    open: ArrayList(u32) = .empty,
    path: ArrayList(u32) = .empty,

    fn push(s: *Circles, n: u32) !void {
        s.nodes[n].order = s.count;
        s.nodes[n].low = s.count;
        s.count += 1;
        try s.open.append(s.a, n);
        try s.path.append(s.a, n);
    }

    fn enter(s: *Circles, root: u32) !void {
        try s.push(root);
        while (s.path.items.len != 0) {
            const n = s.path.items[s.path.items.len - 1];
            const row = &s.nodes[n];
            if (row.edge != none) {
                const to = s.ends[row.edge][1];
                row.edge = s.next[row.edge];
                if (s.nodes[to].order == none) {
                    try s.push(to);
                } else if (s.nodes[to].circle == none) {
                    row.low = @min(row.low, s.nodes[to].order);
                }
                continue;
            }
            _ = s.path.pop();
            if (s.path.items.len != 0) {
                const above = &s.nodes[s.path.items[s.path.items.len - 1]];
                above.low = @min(above.low, row.low);
            }
            if (row.low != row.order) continue;
            while (true) {
                const m = s.open.pop().?;
                s.nodes[m].circle = n;
                if (m == n) break;
            }
        }
    }
};
