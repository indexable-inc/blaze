//! The shortest way to more crates that compile whole: which causes to fix together, best first.
//! A crate is done when no cause is left on any rung, so a cause that is alone on one rung but not
//! on the next unlocks nothing. Each step takes one crate's remaining causes, chosen for the most
//! crates done per cause; the best choice of all is NP-hard. A fix can show a cause that was hidden
//! behind it, so the counts are upper bounds.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

const Cause = struct { rung: Rung, mark: ledger.Mark, reason: S, crates: usize = 0, example: ledger.Row, dir: S };
const Set = std.DynamicBitSetUnmanaged;
const Crate = struct { name: S, open: Set, done: bool = false };

pub fn print(a: A, w: *Io.Writer, table: *const ledger.Table, steps: usize) !void {
    const roots = table.getPtrConst(.corpus);
    var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
    for (roots.values()) |*root| {
        var seen: std.AutoHashMapUnmanaged(usize, void) = .empty;
        for (root.rows.bad.items) |row| {
            if (row.mark == .blocked) continue;
            const slot = try causes.getOrPut(a, try std.fmt.allocPrint(a, "{t} {s}", .{ row.rung, row.reason }));
            if (!slot.found_existing) slot.value_ptr.* = .{ .rung = row.rung, .mark = row.mark, .reason = row.reason, .example = row, .dir = root.dir };
            if (!(try seen.getOrPut(a, slot.index)).found_existing) slot.value_ptr.crates += 1;
        }
    }
    // A score that stopped at a rung says who is whole up to there.
    var last: Rung = .names;
    for (roots.values()) |*root| for ([_]Rung{ .items, .bodies, .flow, .code }) |rung| {
        if (root.cells.getPtrConst(rung).measured and @backingInt(rung) > @backingInt(last)) last = rung;
    };
    var crates: std.ArrayList(Crate) = .empty;
    var whole: usize = 0;
    var silent: usize = 0;
    for (roots.keys(), roots.values()) |name, *root| {
        var open: Set = try .initEmpty(a, causes.count());
        for (root.rows.bad.items) |row| {
            if (row.mark == .blocked) continue;
            open.set(causes.getIndex(try std.fmt.allocPrint(a, "{t} {s}", .{ row.rung, row.reason })).?);
        }
        if (open.count() != 0) {
            try crates.append(a, .{ .name = name, .open = open });
        } else if (root.clean(last)) {
            whole += 1;
        } else {
            silent += 1;
            try w.print("NO CAUSE {s}: not whole, and no row says why\n", .{name});
        }
    }
    try w.print("{d} of {d} crates are whole up to {t}. {d} causes stop {d}, {d} have no cause. A fix can show a hidden cause: counts are upper bounds.\n", .{ whole, roots.count(), last, causes.count(), crates.items.len, silent });
    var fixed: usize = 0;
    for (1..steps + 1) |step| {
        var best: ?usize = null;
        var best_done: usize = 0;
        var best_cost: usize = 1;
        for (crates.items, 0..) |*c, i| {
            if (c.done) continue;
            const cost = c.open.count();
            var done: usize = 0;
            for (crates.items) |*other| done += @intFromBool(!other.done and other.open.subsetOf(c.open));
            // More crates per cause; for the same rate more crates.
            const mine = done * best_cost;
            const theirs = best_done * cost;
            if (mine < theirs or (mine == theirs and done <= best_done)) continue;
            best, best_done, best_cost = .{ i, done, cost };
        }
        const fix = try crates.items[best orelse break].open.clone(a);
        whole += best_done;
        fixed += best_cost;
        try w.print("{d}. {d} fixes -> +{d} crates, {d} whole after {d} fixes:", .{ step, best_cost, best_done, whole, fixed });
        for (crates.items) |*c| {
            if (c.done) continue;
            if (c.open.subsetOf(fix)) {
                c.done = true;
                try w.print(" {s}", .{c.name});
            } else {
                var it = fix.iterator(.{});
                while (it.next()) |i| c.open.unset(i);
            }
        }
        try w.writeByte('\n');
        var it = fix.iterator(.{});
        while (it.next()) |i| {
            const c = &causes.values()[i];
            try w.print("    {t} {t} {s} (stops {d})", .{ c.mark, c.rung, c.reason, c.crates });
            try c.example.place(w);
            try w.print("\n        zig-out/bin/blaze-ladder {s} --rung={t} --failures\n", .{ c.dir, c.rung });
        }
    }
}

pub fn run(a: A, io: Io, file: S, steps: usize, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, file);
    try print(a, w, &table, steps);
    return 0;
}

test "rust.session plan takes the causes that finish the most crates" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    // x is alone in two crates. y stops the most crates, but never alone, so x comes first.
    for ([_]struct { S, []const S }{ .{ "a", &.{"x"} }, .{ "b", &.{"x"} }, .{ "c", &.{ "y", "z" } }, .{ "d", &.{ "y", "z", "u" } }, .{ "e", &.{ "y", "v", "w" } }, .{ "whole", &.{} }, .{ "mute", &.{} } }) |case| {
        var root: ledger.Root = .{ .dir = "/x" };
        if (!std.mem.eql(u8, case[0], "mute")) root.cells.getPtr(.code).measured = true;
        for (case[1], 0..) |reason, i| try root.rows.bad.append(a, .{ .key = i, .rung = .flow, .mark = .wrong, .path = "f", .reason = reason });
        try root.rows.bad.append(a, .{ .key = 9, .rung = .names, .mark = .blocked, .reason = "waits" });
        try table.getPtr(.corpus).put(a, case[0], root);
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try print(a, &out.writer, &table, 9);
    for ([_]S{
        "NO CAUSE mute",
        "1 of 7 crates are whole up to code. 6 causes stop 5, 1 have no cause.",
        "1. 1 fixes -> +2 crates, 3 whole after 1 fixes: a b\n",
        "wrong flow y (stops 3)",
        "6 whole after 6 fixes",
    }) |text| try t.expect(std.mem.indexOf(u8, out.written(), text) != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "waits") == null);
}
