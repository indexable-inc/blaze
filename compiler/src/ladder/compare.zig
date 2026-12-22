//! What one score lost against another, grouped by cause. Every function that was ok and is not
//! any more counts, and every gap that turned into an error.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

const Change = enum {
    /// It was ok.
    lost,
    /// It was a gap and now we report an error.
    accused,
    /// It was ok and now waits for something that failed before it.
    waits,
};

const Example = struct { root: S, dir: S, row: ledger.Row };

const Cluster = struct {
    change: Change,
    rung: Rung,
    reason: S,
    n: usize = 0,
    roots: usize = 0,
    last: S = "",
    examples: [3]Example = undefined,
    shown: usize = 0,

    fn before(_: void, x: Cluster, y: Cluster) bool {
        if (x.change != y.change) return @backingInt(x.change) < @backingInt(y.change);
        if (x.n != y.n) return x.n > y.n;
        if (x.rung != y.rung) return @backingInt(x.rung) < @backingInt(y.rung);
        return std.mem.lessThan(u8, x.reason, y.reason);
    }

    fn add(c: *Cluster, example: Example) void {
        c.n += 1;
        const fresh = !std.mem.eql(u8, c.last, example.root);
        c.roots += @intFromBool(fresh);
        c.last = example.root;
        // Three crates say more than three places in one, and one crate still shows three.
        if (c.shown < c.examples.len) {
            c.examples[c.shown] = example;
            c.shown += 1;
        } else if (fresh and c.roots <= c.examples.len) c.examples[c.roots - 1] = example;
    }

    fn print(c: *const Cluster, w: *Io.Writer) !void {
        try w.print("{s} {t} {s}: {d} in {d} crates\n", .{ switch (c.change) {
            .lost => "LOST",
            .accused => "GAP->WRONG",
            .waits => "WAITS",
        }, c.rung, c.reason, c.n, c.roots });
        for (c.examples[0..c.shown]) |x| {
            try w.print("    {s} {t}", .{ x.root, x.row.mark });
            try x.row.place(w);
            try w.writeByte('\n');
        }
        const x = c.examples[0];
        try w.print("    zig-out/bin/blaze-ladder {s} --rung={t} --failures", .{ x.dir, c.rung });
        if (x.row.file.len != 0) try w.print(" | rg -F '{s}:{d}'", .{ x.row.file, x.row.line });
        try w.writeByte('\n');
    }
};

const Pair = struct { rung: Rung, key: u64 };
const Marks = std.AutoHashMapUnmanaged(Pair, ledger.Mark);

fn changed(old: *const ledger.Root, marks: *const Marks, row: ledger.Row) ?Change {
    if (marks.get(.{ .rung = row.rung, .key = row.key })) |mark| return if (mark == .gap and row.mark == .wrong) .accused else null;
    // A row about a whole crate or file has no ok mark: without the row it was ok.
    const ok = if (row.path.len == 0) old.cells.getPtrConst(row.rung).measured else old.rows.has(row.rung, row.key);
    if (!ok) return null;
    return if (row.mark == .blocked) .waits else .lost;
}

/// True when anything got worse.
pub fn print(a: A, w: *Io.Writer, old: *const ledger.Table, new: *const ledger.Table) !bool {
    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var gone: usize = 0;
    var gained: usize = 0;
    var unloaded: usize = 0;
    for (std.enums.values(ledger.Group)) |group| {
        const now = new.getPtrConst(group);
        for (old.getPtrConst(group).keys(), old.getPtrConst(group).values()) |name, *before| {
            const root = now.getPtr(name) orelse {
                unloaded += 1;
                try w.print("UNLOADED {s}: not in the new score\n", .{name});
                continue;
            };
            if (!root.loads()) {
                if (!before.loads()) continue;
                unloaded += 1;
                try w.print("UNLOADED {s}: {s}\n", .{ name, if (root.rows.bad.items.len != 0) root.rows.bad.items[0].reason else "no reason recorded" });
                continue;
            }
            if (!before.loads()) continue;
            for (std.enums.values(Rung)) |rung| for (root.rows.ok.getPtrConst(rung).items) |key| {
                gained += @intFromBool(!before.rows.has(rung, key));
            };
            var marks: Marks = .empty;
            for (before.rows.bad.items) |row| {
                const slot = try marks.getOrPut(a, .{ .rung = row.rung, .key = row.key });
                // On the code rung one function can have several.
                if (!slot.found_existing or row.mark == .wrong) slot.value_ptr.* = row.mark;
            }
            // Per function the first rung that lost it is the cause; later ones only follow.
            var seen: std.AutoHashMapUnmanaged(u64, void) = .empty;
            for (root.rows.bad.items) |row| {
                const change = changed(before, &marks, row) orelse continue;
                if ((try seen.getOrPut(a, row.key)).found_existing and change == .waits) continue;
                const slot = try clusters.getOrPut(a, try std.fmt.allocPrint(a, "{t} {t} {s}", .{ change, row.rung, row.reason }));
                if (!slot.found_existing) slot.value_ptr.* = .{ .change = change, .rung = row.rung, .reason = row.reason };
                slot.value_ptr.add(.{ .root = name, .dir = root.dir, .row = row });
            }
            var here: usize = 0;
            var bad: std.AutoHashMapUnmanaged(u64, void) = .empty;
            for (root.rows.bad.items) |row| if (row.rung == .items) try bad.put(a, row.key, {});
            for (before.rows.ok.getPtrConst(.items).items) |key| here += @intFromBool(!root.rows.has(.items, key) and !bad.contains(key));
            if (here != 0) try w.print("GONE {s}: {d} items that were ok no longer exist\n", .{ name, here });
            gone += here;
        }
    }
    std.mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.before);
    var totals: std.EnumArray(Change, usize) = .initFill(0);
    for (clusters.values()) |*c| {
        totals.getPtr(c.change).* += c.n;
        try c.print(w);
    }
    try w.print("compare: {d} lost, {d} gap->wrong, {d} waiting on those, {d} gone, {d} crates unloaded; {d} newly ok\n", .{ totals.get(.lost), totals.get(.accused), totals.get(.waits), gone, unloaded, gained });
    return clusters.count() != 0 or gone != 0 or unloaded != 0;
}

pub fn run(a: A, io: Io, before: S, after: S, w: *Io.Writer) !u8 {
    const old = try ledger.load(a, io, before);
    const new = try ledger.load(a, io, after);
    return @intFromBool(try print(a, w, &old, &new));
}

test "rust.session compare names each lost function once and by its cause" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Build = struct {
        fn root(b: A, ok: []const u64, bad: []const ledger.Row) !ledger.Root {
            var r: ledger.Root = .{ .dir = "/x/c" };
            r.cells.getPtr(.names).measured = true;
            try r.rows.ok.getPtr(.bodies).appendSlice(b, ok);
            try r.rows.ok.getPtr(.flow).appendSlice(b, ok);
            try r.rows.bad.appendSlice(b, bad);
            return r;
        }
        fn row(key: u64, rung: Rung, mark: ledger.Mark, reason: S) ledger.Row {
            return .{ .key = key, .rung = rung, .mark = mark, .path = "c::f", .reason = reason, .file = "src/lib.rs", .line = 3 };
        }
    };
    const row = Build.row;
    const old = try Build.root(a, &.{ 1, 2, 3 }, &.{ row(4, .bodies, .gap, "gap"), row(5, .bodies, .wrong, "x") });
    for ([_]struct { ledger.Root, bool, []const S, []const S }{
        .{ try Build.root(a, &.{ 1, 2, 3, 5 }, &.{row(4, .bodies, .gap, "other gap")}), false, &.{"0 lost, 0 gap->wrong, 0 waiting on those, 0 gone, 0 crates unloaded; 2 newly ok"}, &.{ "LOST", "WAITS" } },
        .{ try Build.root(a, &.{3}, &.{ row(1, .bodies, .wrong, "mismatched_types"), row(2, .bodies, .wrong, "mismatched_types"), row(1, .flow, .blocked, "y"), row(4, .bodies, .wrong, "x"), row(9, .bodies, .wrong, "new item") }), true, &.{ "LOST bodies mismatched_types: 2 in 1 crates", "GAP->WRONG bodies x: 1 in 1 crates", "--rung=bodies --failures | rg -F 'src/lib.rs:3'", "2 lost, 1 gap->wrong, 0 waiting" }, &.{ "WAITS", "new item" } },
        .{ .{ .dir = "/x/c", .rows = .{ .bad = .fromOwnedSlice(try a.dupe(ledger.Row, &.{.{ .key = 1, .rung = .graph, .mark = .gap, .reason = "MissingRegistrySource z" }})) } }, true, &.{ "UNLOADED c: MissingRegistrySource z", "0 lost" }, &.{"LOST"} },
    }) |case| {
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        try tables[0].getPtr(.corpus).put(a, "c", old);
        try tables[1].getPtr(.corpus).put(a, "c", case[0]);
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(case[1], try print(a, &out.writer, &tables[0], &tables[1]));
        for (case[2]) |text| try t.expect(std.mem.indexOf(u8, out.written(), text) != null);
        for (case[3]) |text| try t.expect(std.mem.indexOf(u8, out.written(), text) == null);
    }
}
