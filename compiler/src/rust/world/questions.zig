//! One immutable answer per revision. The arena and the borrowed rows must
//! survive until the next answer has been compared and its changes consumed.
const std = @import("std");
const fact = @import("fact.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Row = fact.Row;
const List = std.ArrayList(*const Row);
const Keys = struct {
    pub fn hash(_: Keys, k: fact.Key) u64 {
        var h = std.hash.Wyhash.init(0);
        std.hash.autoHashStrat(&h, k, .DeepRecursive);
        return h.final();
    }
    pub fn eql(_: Keys, x: fact.Key, y: fact.Key) bool {
        return std.mem.eql(u8, x.definition, y.definition) and x.kind == y.kind and
            x.ordinal == y.ordinal and std.meta.eql(x.place, y.place) and std.meta.eql(x.context, y.context);
    }
};

pub const Filter = struct {
    definition: ?S = null,
    kind: ?fact.Kind = null,
    target: ?S = null,

    fn matches(f: Filter, r: *const Row) bool {
        if (f.kind) |k| if (r.kind() != k) return false;
        if (f.definition) |d| if (!std.mem.eql(u8, r.definition, d)) return false;
        if (f.target) |t| if (r.kind() != .target or !std.mem.eql(u8, r.value.target.definition, t)) return false;
        return true;
    }
};

pub const Table = struct {
    all: List = .empty,
    kinds: [std.meta.fieldNames(fact.Kind).len]List = @splat(.empty),
    definitions: std.StringHashMapUnmanaged(List) = .empty,
    callers: std.StringHashMapUnmanaged(List) = .empty,
    keys: std.HashMapUnmanaged(fact.Key, *const Row, Keys, 80) = .empty,

    pub fn init(a: A, rows: []const Row) !Table {
        var t: Table = .{};
        for (rows) |*r| {
            const entry = try t.keys.getOrPut(a, r.key());
            if (entry.found_existing) return error.DuplicateFactKey;
            entry.value_ptr.* = r;
            try t.all.append(a, r);
            try t.kinds[@backingInt(r.kind())].append(a, r);
            try append(a, &t.definitions, r.definition, r);
            if (r.kind() == .target) try append(a, &t.callers, r.value.target.definition, r);
        }
        return t;
    }

    fn append(a: A, index: *std.StringHashMapUnmanaged(List), name: S, r: *const Row) !void {
        const entry = try index.getOrPut(a, name);
        if (!entry.found_existing) entry.value_ptr.* = .empty;
        try entry.value_ptr.append(a, r);
    }

    pub fn where(t: *const Table, f: Filter) Query {
        var q: Query = .{ .filter = f, .rows = t.all.items };
        if (f.kind) |k| q.choose(.kind, t.kinds[@backingInt(k)].items);
        if (f.definition) |d| q.choose(.definition, (t.definitions.get(d) orelse List.empty).items);
        if (f.target) |d| q.choose(.target, (t.callers.get(d) orelse List.empty).items);
        return q;
    }
};

pub const Query = struct {
    const Plan = enum { scan, kind, definition, target };
    plan: Plan = .scan,
    filter: Filter,
    rows: []const *const Row,

    fn choose(q: *Query, plan: Plan, rows: []const *const Row) void {
        if (rows.len <= q.rows.len) {
            q.rows = rows;
            q.plan = plan;
        }
    }
    pub fn explain(q: Query) Plan {
        return q.plan;
    }
    pub fn next(q: *Query) ?*const Row {
        while (q.rows.len > 0) {
            const r = q.rows[0];
            q.rows = q.rows[1..];
            if (q.filter.matches(r)) return r;
        }
        return null;
    }
};

test "fact questions pick the smallest posting and check the other fields" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const call: Row = .{ .definition = "read", .place = .{}, .value = .{ .target = .{ .definition = "fetch" } } };
    const other: Row = .{ .definition = "read", .place = .{}, .value = .{ .effect = .network } };
    const table = try Table.init(arena.allocator(), &.{ call, other });
    var q = table.where(.{ .definition = "read", .target = "fetch" });
    try std.testing.expect(q.explain() == .target);
    try std.testing.expect(q.next().?.kind() == .target);
    try std.testing.expect(q.next() == null);
    var miss = table.where(.{ .kind = .effect, .target = "fetch" });
    try std.testing.expect(miss.next() == null);
    try std.testing.expectError(error.DuplicateFactKey, Table.init(arena.allocator(), &.{ call, call }));
}
