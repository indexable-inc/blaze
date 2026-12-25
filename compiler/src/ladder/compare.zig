//! What one score lost against another, grouped by cause. Every function that was ok and is not
//! any more counts, and every gap that turned into an error.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const debug = std.debug;
const enums = std.enums;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

const Change = enum {
    /// It was ok.
    lost,
    /// It was a gap and now we report an error.
    accused,
    /// It was ok and now waits for something that failed before it.
    waits,
    /// It is not ok, and the old score did not ask.
    unknown,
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
        return mem.lessThan(u8, x.reason, y.reason);
    }

    fn add(c: *Cluster, example: Example) void {
        c.n += 1;
        const fresh = !mem.eql(u8, c.last, example.root);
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
            .unknown => "UNKNOWN",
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
const Marks = AutoHashMapUnmanaged(Pair, ledger.Mark);

fn changed(old: *const ledger.Root, marks: *const Marks, row: ledger.Row) ?Change {
    if (marks.get(.{ .rung = row.rung, .key = row.key })) |mark| {
        return if (mark == .gap and row.mark == .wrong) .accused else null;
    }
    // A row about a whole crate or file has no ok mark: without the row it was ok.
    const ok = if (!old.cells.getPtrConst(row.rung).measured)
        past(old, marks, row) orelse return if (row.mark == .blocked) null else .unknown
    else
        row.path.len == 0 or old.rows.has(row.rung, row.key);
    if (!ok) return null;
    return if (row.mark == .blocked) .waits else .lost;
}

/// Whether `row` was ok on a rung that the old score did not measure, null where it cannot say. Code is made only of
/// what all rungs before it let pass, so a rung answers for the earlier ones, and a fault answers for the later ones.
fn past(old: *const ledger.Root, marks: *const Marks, row: ledger.Row) ?bool {
    for (enums.values(Rung)) |rung| {
        if (!old.cells.getPtrConst(rung).measured) continue;
        if (marks.contains(.{ .rung = rung, .key = row.key })) return false;
        if (@backingInt(rung) < @backingInt(row.rung)) {
            // Nothing asked a crate that stopped.
            for (old.rows.bad.items) |bad| if (bad.rung == rung and bad.path.len == 0) return false;
        } else if (old.rows.has(rung, row.key) or old.answered(rung)) return true;
    }
    return null;
}

/// The first crate that `root` needs and that was answered on a rung in the old score and is not now. This holds for a
/// crate that was skipped too.
fn waiting(a: A, old: *const ledger.Table, new: *const ledger.Table, root: *const ledger.Root) !?ledger.Row {
    var needed: ledger.Needed = .{ .table = new, .root = root };
    while (needed.next()) |one| {
        const before = old.getPtrConst(one.group).getPtr(one.name) orelse continue;
        const rung = ledger.stops(root, one.root, .reject) orelse continue;
        if (!before.answered(rung)) continue;
        return .{
            .key = std.hash.Wyhash.hash(0, one.name),
            .rung = rung,
            .mark = .blocked,
            .reason = try fmt.allocPrint(a, "blocked by {s}", .{one.name}),
        };
    }
    return null;
}

/// Instructions per rung over the crates that both scores measured. More for the same units is named but fails nothing.
fn work(w: *Io.Writer, old: *const ledger.Table, new: *const ledger.Table) !void {
    const Side = std.EnumArray(Rung, ledger.Cell);
    var sides: [2]Side = @splat(.initFill(.{}));
    // By score, the rungs that some crate has in it alone.
    var alone: [2]std.EnumSet(Rung) = @splat(.empty);
    for (enums.values(ledger.Group)) |group| {
        for (old.getPtrConst(group).keys(), old.getPtrConst(group).values()) |name, *before| {
            const after = new.getPtrConst(group).getPtr(name) orelse continue;
            if (after.age != 0 or !before.loads() or !after.loads()) continue;
            for (enums.values(Rung)) |rung| {
                const cells = [_]ledger.Cell{ before.cells.get(rung), after.cells.get(rung) };
                for (cells, &alone, 0..) |cell, *set, i| if (cell.measured and !cells[1 - i].measured) set.insert(rung);
                // Without a counter on one side there is nothing to compare.
                const counted = cells[0].instructions != 0 and cells[1].instructions != 0;
                for (&sides, cells, 0..) |*side, c, i| {
                    if (!counted and cells[1 - i].measured) continue;
                    const sum = side.getPtr(rung);
                    inline for (.{ "done", "total", "instructions" }) |f| @field(sum, f) += @field(c, f);
                }
            }
        }
    }
    const first = @min(earliest(alone[0]), earliest(alone[1]));
    var sums: [2]f64 = @splat(0);
    for (enums.values(Rung)) |rung| {
        const a = sides[0].get(rung);
        const b = sides[1].get(rung);
        const from: f64 = @floatFromInt(a.instructions);
        const to: f64 = @floatFromInt(b.instructions);
        sums[0] += from;
        sums[1] += to;
        if (a.instructions == 0 and b.instructions == 0) continue;
        // The first rung to need an answer pays for it, so a rung that only one score has moves work out of the later
        // ones.
        const comparable = @backingInt(rung) < first;
        try w.print("instructions {t}: {d:.1} G -> {d:.1} G", .{ rung, from / 1e9, to / 1e9 });
        if (comparable) try ratio(w, from, to);
        const same = a.done == b.done and a.total == b.total;
        if (!same) try w.print(" ({d}/{d} -> {d}/{d} units)", .{ a.done, a.total, b.done, b.total });
        if (comparable and same and to > from * 1.05) try w.writeAll(" SLOWER for the same units");
        try w.writeByte('\n');
    }
    if (first == std.math.maxInt(usize)) return;
    for (alone, [_]S{ "old", "new" }) |set, side| {
        if (set.count() == 0) continue;
        try w.print("DIFFERENT COVERAGE: only the {s} score measured", .{side});
        var it = set.iterator();
        while (it.next()) |rung| try w.print(" {t}", .{rung});
        try w.writeByte('\n');
    }
    // A rung takes some of the work of the later ones and does the rest again, so neither a rung nor the sum compares.
    try w.print("instructions of all rungs: {d:.1} G -> {d:.1} G, not for the same work\n", .{
        sums[0] / 1e9,
        sums[1] / 1e9,
    });
}

fn earliest(set: std.EnumSet(Rung)) usize {
    return if (@constCast(&set.iterator()).next()) |rung| @backingInt(rung) else std.math.maxInt(usize);
}

fn ratio(w: *Io.Writer, from: f64, to: f64) !void {
    const percent = (to / from - 1) * 100;
    try w.print(", {s}{d:.1}%", .{ if (percent >= 0) "+" else "", percent });
}

/// Functions that were ok on the code rung of one crate and have no row of any kind there now: nothing asked for their
/// code.
const Unasked = struct {
    /// Ok on the code rung of some crate now, or in the old score of a crate that the new one was not asked about.
    somewhere: AutoHashMapUnmanaged(u64, void) = .empty,
    /// Those of other crates that still have code in the score of some crate.
    others: usize = 0,

    fn init(a: A, old: *const ledger.Table, new: *const ledger.Table) !Unasked {
        var u: Unasked = .{};
        for (enums.values(ledger.Group)) |group| {
            const now = new.getPtrConst(group);
            for (now.values()) |*root| {
                for (root.rows.ok.getPtrConst(.code).items) |key| try u.somewhere.put(a, key, {});
            }
            for (old.getPtrConst(group).keys(), old.getPtrConst(group).values()) |name, *root| {
                if (!now.contains(name)) {
                    for (root.rows.ok.getPtrConst(.code).items) |key| try u.somewhere.put(a, key, {});
                }
            }
        }
        return u;
    }

    /// How many have no code in any crate now. A crate that stopped or waits has rows that say so.
    fn count(u: *Unasked, a: A, w: *Io.Writer, name: S, before: *const ledger.Root, root: *const ledger.Root) !usize {
        for ([_]*const ledger.Root{ before, root }) |x| if (!x.cells.getPtrConst(.code).measured) return 0;
        // Each system has a library of its own, so other functions are asked for.
        if (!mem.eql(u8, before.system, root.system)) {
            const names = [_]S{ before.system, root.system };
            try w.print("OTHER SYSTEM {s}: {s} -> {s}, so which functions have code is not compared\n", .{
                name,
                if (names[0].len == 0) "this one" else names[0],
                if (names[1].len == 0) "this one" else names[1],
            });
            return 0;
        }
        var bad: AutoHashMapUnmanaged(u64, void) = .empty;
        for (root.rows.bad.items) |row| {
            if (row.path.len == 0) return 0;
            try bad.put(a, row.key, {});
        }
        var nowhere: std.ArrayList(u64) = .empty;
        var own: usize = 0;
        for (before.rows.ok.getPtrConst(.code).items) |key| {
            if (root.rows.has(.code, key) or bad.contains(key)) continue;
            if (!u.somewhere.contains(key)) {
                try nowhere.append(a, key);
            } else if (root.rows.has(.items, key)) {
                own += 1;
            } else {
                u.others += 1;
            }
        }
        if (own != 0) {
            try w.print("ELSEWHERE {s}: {d} of its functions have code only in the score of another crate now\n", .{
                name,
                own,
            });
        }
        if (nowhere.items.len != 0) {
            try w.print(
                "NO CODE {s}: {d} functions that were ok on the code rung have no code in any crate now, keys",
                .{ name, nowhere.items.len },
            );
            for (nowhere.items[0..@min(nowhere.items.len, 3)]) |key| try w.print(" {x}", .{key});
            try w.writeByte('\n');
        }
        return nowhere.items.len;
    }
};

/// True when anything got worse. The new score of a `part` was asked about some crates only, and one that it has not is
/// no loss.
pub fn print(a: A, w: *Io.Writer, old: *const ledger.Table, new: *const ledger.Table, part: bool) !bool {
    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var gone: usize = 0;
    var gained: usize = 0;
    var unloaded: usize = 0;
    var skipped: usize = 0;
    var unasked: Unasked = try .init(a, old, new);
    for (enums.values(ledger.Group)) |group| {
        const now = new.getPtrConst(group);
        for (old.getPtrConst(group).keys(), old.getPtrConst(group).values()) |name, *before| {
            const root = now.getPtr(name) orelse {
                if (part) continue;
                unloaded += 1;
                try w.print("UNLOADED {s}: not in the new score\n", .{name});
                continue;
            };
            if (try waiting(a, old, new, root)) |row| {
                const slot = try clusters.getOrPut(
                    a,
                    try fmt.allocPrint(a, "{t} {t} {s}", .{ Change.waits, row.rung, row.reason }),
                );
                if (!slot.found_existing) {
                    slot.value_ptr.* = .{ .change = .waits, .rung = row.rung, .reason = row.reason };
                }
                slot.value_ptr.add(.{ .root = name, .dir = root.dir, .row = row });
            }
            // Its rows are those of the old score, and say nothing about the new compiler.
            if (root.age != 0) {
                skipped += 1;
                continue;
            }
            if (!root.loads()) {
                if (!before.loads()) continue;
                unloaded += 1;
                try w.print("UNLOADED {s}: ", .{name});
                if (root.rows.bad.items.len != 0) {
                    try root.rows.bad.items[0].print(w);
                } else {
                    try w.writeAll("no reason recorded\n");
                }
                continue;
            }
            if (!before.loads()) continue;
            // What the old score did not measure can have been ok there.
            for (enums.values(Rung)) |rung| {
                if (before.cells.getPtrConst(rung).measured) {
                    for (root.rows.ok.getPtrConst(rung).items) |key| {
                        gained += @intFromBool(!before.rows.has(rung, key));
                    }
                }
            }
            var marks: Marks = .empty;
            for (before.rows.bad.items) |row| {
                const slot = try marks.getOrPut(a, .{ .rung = row.rung, .key = row.key });
                // On the code rung one function can have several.
                if (!slot.found_existing or row.mark == .wrong) slot.value_ptr.* = row.mark;
            }
            // Per function the first rung that lost it is the cause; later ones only follow.
            var seen: AutoHashMapUnmanaged(u64, void) = .empty;
            for (root.rows.bad.items) |row| {
                const change = changed(before, &marks, row) orelse continue;
                if ((try seen.getOrPut(a, row.key)).found_existing and change == .waits) continue;
                const slot = try clusters.getOrPut(
                    a,
                    try fmt.allocPrint(a, "{t} {t} {s}", .{ change, row.rung, row.reason }),
                );
                if (!slot.found_existing) {
                    slot.value_ptr.* = .{ .change = change, .rung = row.rung, .reason = row.reason };
                }
                slot.value_ptr.add(.{ .root = name, .dir = root.dir, .row = row });
            }
            var here: usize = 0;
            var bad: AutoHashMapUnmanaged(u64, void) = .empty;
            for (root.rows.bad.items) |row| if (row.rung == .items) try bad.put(a, row.key, {});
            if (root.cells.getPtrConst(.items).measured) {
                for (before.rows.ok.getPtrConst(.items).items) |key| {
                    here += @intFromBool(!root.rows.has(.items, key) and !bad.contains(key));
                }
            }
            if (here != 0) try w.print("GONE {s}: {d} items that were ok no longer exist\n", .{ name, here });
            gone += here + try unasked.count(a, w, name, before, root);
        }
    }
    mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.before);
    var totals: std.EnumArray(Change, usize) = .initFill(0);
    for (clusters.values()) |*c| {
        totals.getPtr(c.change).* += c.n;
        try c.print(w);
    }
    if (unasked.others != 0) {
        try w.print(
            "ELSEWHERE: {d} times a function of another crate has no code in a crate's score and still has it in one of the others\n",
            .{unasked.others},
        );
    }
    try work(w, old, new);
    if (totals.get(.unknown) != 0) {
        try w.print(
            "compare: {d} are not ok on a rung that the old score did not measure, and it cannot say whether they were: score the old compiler with the same --rung\n",
            .{totals.get(.unknown)},
        );
    }
    try w.print(
        "compare: {d} lost, {d} gap->wrong, {d} waiting on those, {d} gone, {d} crates unloaded; {d} newly ok\n",
        .{ totals.get(.lost), totals.get(.accused), totals.get(.waits), gone, unloaded, gained },
    );
    if (skipped != 0) {
        try w.print(
            "compare: {d} crates were not scored this time, so nothing is known about them; a full score is needed before landing\n",
            .{skipped},
        );
    }
    return clusters.count() != 0 or gone != 0 or unloaded != 0;
}

pub fn run(a: A, io: Io, before: S, after: S, part: bool, w: *Io.Writer) !u8 {
    if (!mem.eql(u8, &try ledger.buildsOf(io, before), &try ledger.buildsOf(io, after))) {
        try w.writeAll(
            "compare: one ledger has one build per package (--together) and the other not, or with other features: nothing in them is about the same crates\n",
        );
        return error.OtherBuilds;
    }
    const old = try ledger.load(a, io, before);
    const new = try ledger.load(a, io, after);
    return @intFromBool(try print(a, w, &old, &new, part));
}

/// Every field of the two scores but what a run costs, so also what is the same in number and not in name.
/// Exit 1 with the first differences.
pub fn identical(a: A, io: Io, before: S, after: S, w: *Io.Writer) !u8 {
    if (!mem.eql(u8, &try ledger.buildsOf(io, before), &try ledger.buildsOf(io, after))) return error.OtherBuilds;
    return @intFromBool(!try equal(w, &try ledger.load(a, io, before), &try ledger.load(a, io, after)));
}

/// Compare in global rank order. Only the reference and one shard need to fit in memory.
/// A package occurs exactly once if each shard contains all the next count() distinct IDs.
pub fn shards(
    a: A,
    io: Io,
    corpus: S,
    range: @import("score.zig").Ranks,
    whole: S,
    files: []const S,
    w: *Io.Writer,
) !u8 {
    const packages = try range.packagesIn(a, io, corpus);
    const builds = try ledger.buildsOf(io, whole);
    const reference = try ledger.load(a, io, whole);
    const expected = reference.getPtrConst(.corpus);
    if (expected.count() != packages.len) {
        try w.print("{s}: expected {d} packages, got {d}\n", .{ whole, packages.len, expected.count() });
        return 1;
    }
    var next: usize = 0;
    for (files) |file| {
        if (!mem.eql(u8, &builds, &try ledger.buildsOf(io, file))) return error.OtherBuilds;
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const part = try ledger.load(arena.allocator(), io, file);
        const roots = part.getPtrConst(.corpus);
        if (roots.count() == 0 or roots.count() > packages.len - next) {
            try w.print("{s}: got {d} packages with {d} ranks left\n", .{ file, roots.count(), packages.len - next });
            return 1;
        }
        for (packages[next..][0..roots.count()]) |pkg| {
            const name = std.fs.path.basename(pkg.root);
            const why = if (expected.getPtr(name)) |root|
                if (root.age != 0)
                    "stale reference"
                else if (roots.getPtr(name)) |row|
                    difference(root, row)
                else
                    "missing in shard"
            else
                "missing in reference";
            if (why) |reason| {
                try w.print("{s}: rank {d} {s}: {s}\n", .{ file, range.first + next, name, reason });
                return 1;
            }
            next += 1;
        }
        const library = reference.getPtrConst(.sysroot);
        const units = part.getPtrConst(.sysroot);
        if (library.count() != units.count()) {
            try w.print("{s}: expected {d} sysroot units, got {d}\n", .{ file, library.count(), units.count() });
            return 1;
        }
        for (library.keys(), library.values()) |name, *root| {
            const why = if (units.getPtr(name)) |unit| difference(root, unit) orelse continue else "missing";
            try w.print("{s}: sysroot {s}: {s}\n", .{ file, name, why });
            return 1;
        }
    }
    if (next != packages.len) {
        try w.print("missing shards from rank {d} through {d}\n", .{
            range.first + next,
            range.first + packages.len - 1,
        });
        return 1;
    }
    try w.print("same: {d} of {d} ranks verified across {d} shards\n", .{ next, packages.len, files.len });
    return 0;
}

fn equal(w: *Io.Writer, old: *const ledger.Table, new: *const ledger.Table) !bool {
    var n: usize = 0;
    var differ: usize = 0;
    for (enums.values(ledger.Group)) |group| {
        for (new.getPtrConst(group).keys()) |name| {
            if (!old.getPtrConst(group).contains(name)) {
                differ += 1;
                try w.print("differs {s}: only in the second\n", .{name});
            }
        }
        for (old.getPtrConst(group).keys(), old.getPtrConst(group).values()) |name, *root| {
            n += 1;
            const why = if (new.getPtrConst(group).getPtr(name)) |other|
                difference(root, other) orelse continue
            else
                "only in the first";
            differ += 1;
            if (differ <= 40) try w.print("differs {s}: {s}\n", .{ name, why });
        }
    }
    try w.print("same: {d} of {d} crates differ\n", .{ differ, n });
    return differ == 0;
}

fn difference(x: *const ledger.Root, y: *const ledger.Root) ?S {
    inline for (@typeInfo(ledger.Root).@"struct".field_names) |f| {
        const field = @field(std.meta.FieldEnum(ledger.Root), f);
        const l = &@field(x, f);
        const r = &@field(y, f);
        const is = switch (field) {
            // `waits` follows from the rest.
            .costs, .peak, .waits => true,
            .cells => for (l.values, r.values) |p, q| {
                if (p.measured != q.measured or p.done != q.done or p.total != q.total) break false;
            } else true,
            .rows => sameRows(l, r),
            .needs => for (l.values, r.values) |p, q| {
                if (p.len != q.len) break false;
                const other = for (p, q) |one, two| {
                    if (!mem.eql(u8, one, two)) break true;
                } else false;
                if (other) break false;
            } else true,
            .dir, .without, .system => mem.eql(u8, l.*, r.*),
            .age, .inputs, .class => l.* == r.*,
            // Last: the others say why.
            .built => true,
        };
        if (!is) return f;
    }
    return if (x.built == y.built) null else "built";
}

fn sameRows(x: *const ledger.Rows, y: *const ledger.Rows) bool {
    for (x.ok.values, y.ok.values) |p, q| if (!mem.eql(u64, p.items, q.items)) return false;
    if (x.bad.items.len != y.bad.items.len) return false;
    for (x.bad.items, y.bad.items) |p, q| {
        if (p.key != q.key or p.rung != q.rung or p.mark != q.mark or p.line != q.line or p.n != q.n) return false;
        inline for (.{ "path", "reason", "file", "detail" }) |text| {
            if (!mem.eql(u8, @field(p, text), @field(q, text))) return false;
        }
    }
    return true;
}

test "rust.session two scores are the same only when every row is" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { nothing, cost, key, reason, count, files, missing };
    for (enums.values(Case)) |case| {
        errdefer debug.print("{t}\n", .{case});
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        for (&tables, 0..) |*table, i| {
            const is: Case = if (i == 0) .nothing else case;
            if (is == .missing) continue;
            var root: ledger.Root = .{ .dir = "/x", .peak = if (is == .cost) 1 else 2 };
            root.cells.set(.lex, .{ .measured = true, .total = if (is == .files) 4 else 3 });
            root.cells.getPtr(.code).* = .{
                .measured = true,
                .done = if (is == .count) 0 else 1,
                .total = 2,
                .ns = root.peak,
            };
            try root.rows.ok.getPtr(.code).append(a, if (is == .key) 4 else 3);
            try root.rows.bad.append(a, .{
                .key = 5,
                .rung = .code,
                .mark = .gap,
                .reason = if (is == .reason) "x" else "y",
            });
            try table.getPtr(.corpus).put(a, "c", root);
        }
        var discard: Io.Writer.Discarding = .init(&.{});
        try t.expectEqual(case == .nothing or case == .cost, try equal(&discard.writer, &tables[0], &tables[1]));
    }
}

test "rust.session compare names each lost function once and by its cause" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Build = struct {
        fn root(b: A, ok: []const u64, bad: []const ledger.Row) !ledger.Root {
            var r: ledger.Root = .{ .dir = "/x/c" };
            for ([_]Rung{ .names, .bodies, .flow }) |rung| r.cells.getPtr(rung).measured = true;
            try r.rows.ok.getPtr(.bodies).appendSlice(b, ok);
            try r.rows.ok.getPtr(.flow).appendSlice(b, ok);
            try r.rows.bad.appendSlice(b, bad);
            return r;
        }

        fn row(key: u64, rung: Rung, mark: ledger.Mark, reason: S) ledger.Row {
            return .{
                .key = key,
                .rung = rung,
                .mark = mark,
                .path = "c::f",
                .reason = reason,
                .file = "src/lib.rs",
                .line = 3,
            };
        }
    };
    const row = Build.row;
    const old = try Build.root(a, &.{ 1, 2, 3 }, &.{ row(4, .bodies, .gap, "gap"), row(5, .bodies, .wrong, "x") });
    for ([_]struct { ledger.Root, bool, []const S, []const S }{
        .{
            try Build.root(a, &.{ 1, 2, 3, 5 }, &.{row(4, .bodies, .gap, "other gap")}),
            false,
            &.{"0 lost, 0 gap->wrong, 0 waiting on those, 0 gone, 0 crates unloaded; 2 newly ok"},
            &.{ "LOST", "WAITS" },
        },
        .{
            try Build.root(
                a,
                &.{3},
                &.{
                    row(1, .bodies, .wrong, "mismatched_types"),
                    row(2, .bodies, .wrong, "mismatched_types"),
                    row(1, .flow, .blocked, "y"),
                    row(4, .bodies, .wrong, "x"),
                    row(9, .bodies, .wrong, "new item"),
                },
            ),
            true,
            &.{
                "LOST bodies mismatched_types: 2 in 1 crates",
                "GAP->WRONG bodies x: 1 in 1 crates",
                "--rung=bodies --failures | rg -F 'src/lib.rs:3'",
                "2 lost, 1 gap->wrong, 0 waiting",
            },
            &.{ "WAITS", "new item" },
        },
        .{
            .{
                .dir = "/x/c",
                .rows = .{ .bad = .fromOwnedSlice(try a.dupe(
                    ledger.Row,
                    &.{.{ .key = 1, .rung = .graph, .mark = .gap, .reason = "MissingRegistrySource z" }},
                )) },
            },
            true,
            &.{ "UNLOADED c: gap graph MissingRegistrySource z", "0 lost" },
            &.{"LOST"},
        },
        .{
            .{ .dir = "/x/c", .age = 1 },
            false,
            &.{ "0 lost", "compare: 1 crates were not scored this time" },
            &.{ "GONE", "UNLOADED" },
        },
    }) |case| {
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        try tables[0].getPtr(.corpus).put(a, "c", old);
        try tables[1].getPtr(.corpus).put(a, "c", case[0]);
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(case[1], try print(a, &out.writer, &tables[0], &tables[1], false));
        for (case[2]) |text| try t.expect(mem.indexOf(u8, out.written(), text) != null);
        for (case[3]) |text| try t.expect(mem.indexOf(u8, out.written(), text) == null);
    }
}

test "rust.session compare names a rung that needs more instructions for the same units" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { u64, u64, S }{
        .{ 4, 2_120_000_000, "instructions code: 2.0 G -> 2.1 G, +6.0% SLOWER for the same units\n" },
        .{ 4, 1_500_000_000, "instructions code: 2.0 G -> 1.5 G, -25.0%\n" },
        .{ 5, 3_000_000_000, "instructions code: 2.0 G -> 3.0 G, +50.0% (4/9 -> 5/9 units)\n" },
        .{ 4, 0, "" },
    }) |case| {
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        for (&tables, [_]u64{ 4, case[0] }, [_]u64{ 2_000_000_000, case[1] }) |*table, done, instructions| {
            var root: ledger.Root = .{ .dir = "/x/c" };
            root.cells.getPtr(.names).measured = true;
            root.cells.getPtr(.code).* = .{ .measured = true, .done = done, .total = 9, .instructions = instructions };
            try table.getPtr(.corpus).put(a, "c", root);
        }
        var out = Io.Writer.Allocating.init(a);
        try t.expect(!try print(a, &out.writer, &tables[0], &tables[1], false));
        try t.expectEqualStrings(case[2], out.written()[0..mem.indexOf(u8, out.written(), "compare: ").?]);
    }
}

test "rust.session compare finds no saving in a score that measured other rungs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tables: [2]ledger.Table = @splat(.initFill(.empty));
    for (&tables, [_]u64{ 0, 3 }, [_]u64{ 8, 6 }) |*table, flow, code| {
        var root: ledger.Root = .{ .dir = "/x/c" };
        for ([_]Rung{ .names, .flow, .code }, [_]u64{ 1, flow, code }) |rung, g| {
            if (g != 0) {
                root.cells.getPtr(rung).* = .{
                    .measured = true,
                    .done = 1,
                    .total = 1,
                    .instructions = g * 1_000_000_000,
                };
                try root.rows.ok.getPtr(rung).append(a, 1);
            }
        }
        try table.getPtr(.corpus).put(a, "c", root);
    }
    for ([_][2]usize{ .{ 0, 1 }, .{ 1, 0 } }, [_]S{
        \\instructions names: 1.0 G -> 1.0 G, +0.0%
        \\instructions flow: 0.0 G -> 3.0 G (0/0 -> 1/1 units)
        \\instructions code: 8.0 G -> 6.0 G
        \\DIFFERENT COVERAGE: only the new score measured flow
        \\instructions of all rungs: 9.0 G -> 10.0 G, not for the same work
        \\compare: 0 lost, 0 gap->wrong, 0 waiting on those, 0 gone, 0 crates unloaded; 0 newly ok
        \\
        ,
        \\instructions names: 1.0 G -> 1.0 G, +0.0%
        \\instructions flow: 3.0 G -> 0.0 G (1/1 -> 0/0 units)
        \\instructions code: 6.0 G -> 8.0 G
        \\DIFFERENT COVERAGE: only the old score measured flow
        \\instructions of all rungs: 10.0 G -> 9.0 G, not for the same work
        \\compare: 0 lost, 0 gap->wrong, 0 waiting on those, 0 gone, 0 crates unloaded; 0 newly ok
        \\
    }) |pair, expected| {
        var out = Io.Writer.Allocating.init(a);
        try t.expect(!try print(a, &out.writer, &tables[pair[0]], &tables[pair[1]], false));
        try t.expectEqualStrings(expected, out.written());
    }
}

test "rust.session compare asks a later rung about one that the old score did not measure" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Old = struct { rung: Rung = .code, ok: []const u64 = &.{}, bad: ?ledger.Row = null, done: u64 = 1 };
    const row = struct {
        fn of(key: u64, rung: Rung, mark: ledger.Mark, path: S) ledger.Row {
            return .{ .key = key, .rung = rung, .mark = mark, .path = path, .reason = "r" };
        }
    }.of;
    for ([_]struct { Old, ledger.Row, bool, S }{
        .{ .{ .ok = &.{1}, .done = 0 }, row(1, .flow, .wrong, "f"), true, "1 lost, 0 gap->wrong" },
        // No code is made of a generic function, but its crate was whole.
        .{ .{ .ok = &.{2} }, row(1, .flow, .wrong, "f"), true, "1 lost, 0 gap->wrong" },
        .{ .{ .ok = &.{2} }, row(1, .items, .wrong, ""), true, "1 lost, 0 gap->wrong" },
        .{ .{ .ok = &.{2} }, row(1, .flow, .blocked, "f"), true, "0 lost, 0 gap->wrong, 1 waiting" },
        .{ .{ .bad = row(1, .code, .gap, "f") }, row(1, .flow, .wrong, "f"), false, "0 lost" },
        .{ .{ .bad = row(2, .code, .gap, "g") }, row(1, .flow, .wrong, "f"), true, "UNKNOWN flow r: 1 in 1 crates" },
        .{
            .{ .bad = row(2, .code, .gap, "g") },
            row(1, .flow, .wrong, "f"),
            true,
            "compare: 1 are not ok on a rung that the old score did not measure",
        },
        .{ .{ .bad = row(2, .code, .gap, "g") }, row(1, .flow, .blocked, "f"), false, "0 lost" },
        // An earlier rung says that it was not ok, or nothing.
        .{ .{ .rung = .bodies, .ok = &.{1} }, row(1, .flow, .wrong, "f"), true, "UNKNOWN" },
        .{ .{ .rung = .bodies, .bad = row(1, .bodies, .gap, "f") }, row(1, .flow, .wrong, "f"), false, "0 lost" },
        .{ .{ .rung = .items, .bad = row(9, .items, .gap, "") }, row(1, .flow, .wrong, "f"), false, "0 lost" },
    }) |case| {
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        var roots: [2]ledger.Root = @splat(.{ .dir = "/x/c" });
        for (&roots) |*root| root.cells.getPtr(.names).* = .{ .measured = true };
        roots[0].cells.getPtr(case[0].rung).* = .{ .measured = true, .done = case[0].done, .total = 1 };
        try roots[0].rows.ok.getPtr(case[0].rung).appendSlice(a, case[0].ok);
        if (case[0].bad) |bad| try roots[0].rows.bad.append(a, bad);
        roots[1].cells.getPtr(case[1].rung).* = .{ .measured = true, .total = 1 };
        try roots[1].rows.bad.append(a, case[1]);
        for (&tables, roots) |*table, root| try table.getPtr(.corpus).put(a, "c", root);
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(case[2], try print(a, &out.writer, &tables[0], &tables[1], true));
        try t.expect(mem.indexOf(u8, out.written(), case[3]) != null);
    }
}

test "rust.session compare names a function that nothing asks for code any more" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bad = struct {
        fn of(path: S) ledger.Row {
            return .{ .key = 1, .rung = .flow, .mark = .gap, .path = path, .reason = "r" };
        }
    }.of;
    // Crate c owns 1 and had code for 1 and 2. What c has now, what d has, and whether d was scored.
    for ([_]struct {
        ok: []const u64,
        bad: ?ledger.Row = null,
        d: []const u64 = &.{},
        scored: bool = true,
        system: S = "",
        fails: bool,
        says: S,
        not: S,
    }{
        .{ .ok = &.{ 1, 2 }, .fails = false, .says = " 0 gone", .not = "ELSEWHERE" },
        .{
            .ok = &.{2},
            .fails = true,
            .says = "NO CODE c: 1 functions that were ok on the code rung have no code in any crate now, keys 1\n",
            .not = "ELSEWHERE",
        },
        .{ .ok = &.{2}, .d = &.{1}, .fails = false, .says = "ELSEWHERE c: 1 of its functions", .not = "NO CODE" },
        .{ .ok = &.{1}, .d = &.{2}, .fails = false, .says = "ELSEWHERE: 1 times", .not = "NO CODE" },
        .{ .ok = &.{1}, .fails = true, .says = " 1 gone", .not = "ELSEWHERE" },
        .{ .ok = &.{1}, .scored = false, .fails = false, .says = "ELSEWHERE: 1 times", .not = "NO CODE" },
        .{
            .ok = &.{2},
            .bad = bad("c::f"),
            .fails = true,
            .says = "1 lost, 0 gap->wrong, 0 waiting on those, 0 gone",
            .not = "NO CODE",
        },
        .{ .ok = &.{2}, .system = "x", .fails = false, .says = "OTHER SYSTEM c: this one -> x", .not = "NO CODE" },
        .{
            .ok = &.{},
            .bad = bad(""),
            .fails = true,
            .says = "1 lost, 0 gap->wrong, 0 waiting on those, 0 gone",
            .not = "NO CODE",
        },
    }) |case| {
        var tables: [2]ledger.Table = @splat(.initFill(.empty));
        for (&tables, [_][2][]const u64{ .{ &.{ 1, 2 }, &.{2} }, .{ case.ok, case.d } }, 0..) |*table, oks, new| {
            for ([_]S{ "c", "d" }, oks, 0..) |name, ok, d| {
                if (new == 1 and d == 1 and !case.scored) continue;
                // What d had is only of interest where d is not scored again.
                if (new == 0 and d == 1 and case.scored) continue;
                var root: ledger.Root = .{ .dir = "/x", .system = if (new == 1) case.system else "" };
                for ([_]Rung{ .names, .items, .flow, .code }) |rung| root.cells.getPtr(rung).measured = true;
                if (d == 0) try root.rows.ok.getPtr(.items).append(a, 1);
                if (d == 0 and new == 0) try root.rows.ok.getPtr(.flow).append(a, 1);
                try root.rows.ok.getPtr(.code).appendSlice(a, ok);
                if (new == 1 and d == 0) if (case.bad) |row| try root.rows.bad.append(a, row);
                try table.getPtr(.corpus).put(a, name, root);
            }
        }
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(case.fails, try print(a, &out.writer, &tables[0], &tables[1], !case.scored));
        try t.expect(mem.indexOf(u8, out.written(), case.says) != null);
        try t.expect(mem.indexOf(u8, out.written(), case.not) == null);
    }
}

test "rust.session compare of a part leaves out the crates that it was not asked about" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tables: [2]ledger.Table = @splat(.initFill(.empty));
    for ([_]S{ "c", "d" }) |name| try tables[0].getPtr(.corpus).put(a, name, .{ .dir = "/x" });
    try tables[1].getPtr(.corpus).put(a, "c", .{ .dir = "/x" });
    for ([_]bool{ false, true }) |part| {
        var out = Io.Writer.Allocating.init(a);
        try t.expectEqual(!part, try print(a, &out.writer, &tables[0], &tables[1], part));
        try t.expectEqual(!part, mem.indexOf(u8, out.written(), "UNLOADED d: not in the new score") != null);
    }
}

test "rust.session ranked shards cover each package and row exactly once" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "src");
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const corpus = try fmt.allocPrint(a, "--corpus={s}", .{dir});
    var tsv = Io.Writer.Allocating.init(a);
    var tables: [3]ledger.Table = @splat(.initFill(.empty));
    var paths: [3]S = undefined;
    for (&paths, 0..) |*path, i| path.* = try fmt.allocPrint(a, "{s}/{d}", .{ dir, i });
    for (1..101) |rank| {
        try tsv.writer.print("pkg{d}\t1\n", .{rank});
        const name = try fmt.allocPrint(a, "pkg{d}-1", .{rank});
        var root: ledger.Root = .{ .dir = name };
        try root.rows.ok.getPtr(.code).append(a, rank);
        try tables[0].getPtr(.corpus).put(a, name, root);
        root.peak = rank;
        const shard: usize = if (rank <= 50) 1 else 2;
        try tables[shard].getPtr(.corpus).put(a, name, root);
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = tsv.written() });
    for (&tables, paths) |*table, file| try ledger.save(a, t.io, file, table, ledger.own_builds, "");
    var discard: Io.Writer.Discarding = .init(&.{});
    const command = @import("mod.zig").command;
    const args = [_]S{ "--same", corpus, "--ranks=1-100", paths[0], paths[1], paths[2] };
    try t.expectEqual(0, try command(a, t.io, &args, &discard.writer));
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "top5000.tsv",
        .data = try mem.concat(a, u8, &.{ "skip\t1\n", tsv.written() }),
    });
    try t.expectEqual(
        0,
        try command(a, t.io, &.{ "--same", corpus, "--ranks=2-101", paths[0], paths[1], paths[2] }, &discard.writer),
    );
    try t.expectEqual(1, try command(a, t.io, &args, &discard.writer));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = tsv.written() });
    try t.expectEqual(
        1,
        try command(a, t.io, &.{ "--same", corpus, "--ranks=1-100", paths[0], paths[1], paths[1] }, &discard.writer),
    );
    const last = tables[2].getPtr(.corpus);
    last.getPtr("pkg99-1").?.rows.ok.getPtr(.code).items[0] = 1;
    try ledger.save(a, t.io, paths[2], &tables[2], ledger.own_builds, "");
    try t.expectEqual(1, try command(a, t.io, &args, &discard.writer));
    last.getPtr("pkg99-1").?.rows.ok.getPtr(.code).items[0] = 99;
    try t.expect(last.swapRemove("pkg100-1"));
    try ledger.save(a, t.io, paths[2], &tables[2], ledger.own_builds, "");
    try t.expectEqual(1, try command(a, t.io, &args, &discard.writer));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = "a\t1\na\t1\n" });
    try t.expectError(
        error.DuplicateCorpusPackage,
        command(a, t.io, &.{ "--same", corpus, "--ranks=1-2", paths[0], paths[1], paths[2] }, &discard.writer),
    );
}
