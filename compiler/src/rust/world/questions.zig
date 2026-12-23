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

    /// One successfully completed world --facts stream per pinned scope.
    /// An unread record is not a Row. Reject it, a truncated final record
    /// or a schema mismatch before a watch can report spurious deletions.
    pub fn fromWorld(a: A, bytes: S) !Table {
        if (bytes.len != 0 and bytes[bytes.len - 1] != '\n') return error.TruncatedFactStream;
        var rows: std.ArrayList(Row) = .empty;
        var lines = std.mem.splitScalar(u8, bytes, '\n');
        while (lines.next()) |line| {
            if (line.len == 0) {
                if (lines.peek() != null) return error.EmptyFactRecord;
                break;
            }
            try rows.append(a, try std.json.parseFromSliceLeaky(Row, a, line, .{ .allocate = .alloc_always }));
        }
        return init(a, rows.items);
    }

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

/// A changed key leaves and enters the answer. A changed value at the same
/// key stays paired, so a review can distinguish a restored check from a new one.
pub const Change = struct {
    before: ?*const Row,
    after: ?*const Row,

    pub fn restored(c: Change) bool {
        const old = c.before orelse return false;
        const new = c.after orelse return false;
        return old.kind() == .check and new.kind() == .check and
            old.value.check.state == .gone and new.value.check.state == .stays and
            std.mem.eql(u8, old.value.check.operation, new.value.check.operation);
    }
};

/// Compare strings by content even when the two snapshots have unrelated arenas.
fn equal(x: anytype, y: @TypeOf(x)) bool {
    const T = @TypeOf(x);
    if (T == S) return std.mem.eql(u8, x, y);
    if (@typeInfo(T) == .@"struct") {
        inline for (comptime std.meta.fieldNames(T)) |field| {
            if (!equal(@field(x, field), @field(y, field))) return false;
        }
        return true;
    }
    if (@typeInfo(T) == .@"union") {
        const tag: std.meta.Tag(T) = x;
        if (tag != std.meta.activeTag(y)) return false;
        inline for (comptime std.meta.fieldNames(T)) |field| {
            if (tag == @field(std.meta.Tag(T), field)) return equal(@field(x, field), @field(y, field));
        }
        unreachable; // Tag names exhaust both tagged unions.
    }
    return std.meta.eql(x, y);
}

fn same(x: *const Row, y: *const Row) bool {
    if (!equal(x.value, y.value) or !equal(x.known, y.known) or x.because.len != y.because.len) return false;
    for (x.because, y.because) |l, r| if (!Keys.eql(.{}, l, r)) return false;
    return true;
}

pub const Watch = struct {
    filter: Filter,
    current: *const Table,

    /// Changed and removed rows in old order, then additions in new order.
    /// On allocation failure the caller can replay the same revision.
    pub fn advance(w: *Watch, a: A, next: *const Table) ![]const Change {
        var changes: std.ArrayList(Change) = .empty;
        var old = w.current.where(w.filter);
        while (old.next()) |r| {
            const after = matching(next, w.filter, r);
            if (after) |s| if (same(r, s)) continue;
            try changes.append(a, .{ .before = r, .after = after });
        }
        var new = next.where(w.filter);
        while (new.next()) |r| {
            if (matching(w.current, w.filter, r) == null)
                try changes.append(a, .{ .before = null, .after = r });
        }
        w.current = next;
        return changes.items;
    }

    fn matching(t: *const Table, f: Filter, r: *const Row) ?*const Row {
        const found = t.keys.get(r.key()) orelse return null;
        return if (f.matches(found)) found else null;
    }
};

test "fact questions track evidence, restored checks and changes of target" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const call: Row = .{ .definition = "open", .place = .{}, .value = .{ .target = .{ .definition = "local" } } };
    var changed = call;
    changed.value.target.definition = "remote";
    const check: Row = .{ .definition = "open", .place = .{}, .value = .{ .check = .{ .operation = "bounds", .state = .gone, .reason = "range" } } };
    var restored = check;
    restored.value.check.state = .stays;
    var copied = call;
    copied.value.target.definition = try a.dupe(u8, "local");
    const base = try Table.init(a, &.{ call, check });
    const branch = try Table.init(a, &.{ restored, copied });
    var watch: Watch = .{ .current = &base, .filter = .{} };
    const diff = try watch.advance(a, &branch);
    try std.testing.expectEqual(1, diff.len);
    try std.testing.expect(diff[0].restored());
    try std.testing.expectEqual(0, (try watch.advance(a, &branch)).len);
    restored.known = .open;
    const tip = try Table.init(a, &.{ changed, restored });
    try std.testing.expectEqual(2, (try watch.advance(a, &tip)).len);
    var local: Watch = .{ .current = &base, .filter = .{ .target = "local" } };
    try std.testing.expect((try local.advance(a, &tip))[0].after == null);
    try std.testing.expect((try local.advance(a, &base))[0].before == null);
}

/// Supplied by the producer for the entire pinned state. A digest of the
/// tokens, a partial set of facts or a measurement cannot certify either axis.
pub const Snapshot = struct {
    const Digest = @import("digest.zig").Digest;
    table: *const Table,
    configuration: Digest,
    meaning: ?Digest = null,
    machine_code: ?Digest = null,
};

pub const Review = struct {
    pub const Verdict = enum { unknown, unchanged, changed };
    meaning: Verdict,
    machine_code: Verdict,
    changes: []const Change,

    pub fn summary(r: Review) S {
        if (r.meaning == .unchanged and r.machine_code == .unchanged)
            return "Neither meaning nor machine code changed.";
        if (r.meaning == .changed and r.machine_code == .changed)
            return "Meaning and machine code changed.";
        if (r.meaning == .changed) return "Meaning changed.";
        if (r.machine_code == .changed) return "Machine code changed.";
        return "Incomplete evidence for meaning or machine code.";
    }

    fn compare(before: ?Snapshot.Digest, after: ?Snapshot.Digest) Verdict {
        const left = before orelse return .unknown;
        const right = after orelse return .unknown;
        return if (std.mem.eql(u8, &left, &right)) .unchanged else .changed;
    }
};

pub fn review(a: A, parent: Snapshot, branch: Snapshot) !Review {
    if (!std.mem.eql(u8, &parent.configuration, &branch.configuration)) return error.DifferentConfigurations;
    var watch: Watch = .{ .filter = .{}, .current = parent.table };
    return .{
        .meaning = Review.compare(parent.meaning, branch.meaning),
        .machine_code = Review.compare(parent.machine_code, branch.machine_code),
        .changes = try watch.advance(a, branch.table),
    };
}

test "fact questions never infer equivalence from two empty answers" {
    const a = std.testing.allocator;
    const table = try Table.init(a, &.{});
    var base: Snapshot = .{ .table = &table, .configuration = @splat(1) };
    try std.testing.expect((try review(a, base, base)).meaning == .unknown);
    base.meaning = @splat(2);
    base.machine_code = @splat(3);
    try std.testing.expectEqualStrings("Neither meaning nor machine code changed.", (try review(a, base, base)).summary());
    var branch = base;
    branch.machine_code = @splat(4);
    try std.testing.expect((try review(a, base, branch)).machine_code == .changed);
    branch.configuration = @splat(5);
    try std.testing.expectError(error.DifferentConfigurations, review(a, base, branch));
}

test "fact questions read a pinned world and reject incomplete input" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const row: Row = .{ .definition = "connect", .place = .{}, .value = .{ .effect = .network } };
    var stream = std.Io.Writer.Allocating.init(a);
    try std.json.Stringify.value(row, .{}, &stream.writer);
    try std.testing.expectError(error.TruncatedFactStream, Table.fromWorld(a, stream.written()));
    try stream.writer.writeByte('\n');
    const table = try Table.fromWorld(a, stream.written());
    var q = table.where(.{ .definition = "connect" });
    try std.testing.expect(q.next().?.value.effect == .network);
    try std.testing.expectError(error.UnknownField, Table.fromWorld(a, "{\"unread\":{}}\n"));
}
