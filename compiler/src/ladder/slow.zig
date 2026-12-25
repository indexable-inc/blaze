//! What to make fast first: the crates and the functions that took the most instructions, in a ledger.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;

fn giga(n: u64) f64 {
    return @as(f64, @floatFromInt(n)) / 1e9;
}

fn ratio(n: u64, of: u64) u64 {
    return if (of == 0) 0 else n / of;
}

pub fn print(a: A, w: *Io.Writer, table: *const ledger.Table, top: usize) !void {
    const Crate = struct {
        name: S,
        root: *const ledger.Root,
        sum: u64 = 0,

        fn before(_: void, x: @This(), y: @This()) bool {
            return if (x.sum != y.sum) x.sum > y.sum else mem.lessThan(u8, x.name, y.name);
        }

        fn larger(_: void, x: @This(), y: @This()) bool {
            return if (x.root.peak != y.root.peak) x.root.peak > y.root.peak else before({}, x, y);
        }
    };
    // `all` counts only the crates that keep the function among their dearest.
    const Body = struct {
        cost: ledger.Cost,
        name: S,
        all: u64 = 0,
        crates: usize = 0,

        fn before(_: void, x: @This(), y: @This()) bool {
            return ledger.Cost.dearer({}, x.cost, y.cost);
        }

        fn beforeAll(_: void, x: @This(), y: @This()) bool {
            return if (x.all != y.all) x.all > y.all else before({}, x, y);
        }
    };
    var crates: std.ArrayList(Crate) = .empty;
    var bodies: std.StringArrayHashMapUnmanaged(Body) = .empty;
    var total: u64 = 0;
    var skipped: usize = 0;
    for (&table.values) |*roots| {
        for (roots.keys(), roots.values()) |name, *root| {
            if (root.age != 0) {
                skipped += 1;
                continue;
            }
            var crate: Crate = .{ .name = name, .root = root };
            for (root.cells.values) |c| crate.sum += c.instructions;
            total += crate.sum;
            try crates.append(a, crate);
            for (root.costs.items) |cost| {
                const slot = try bodies.getOrPut(
                    a,
                    try std.fmt.allocPrint(a, "{t} {s} {s}", .{ cost.rung, cost.path, cost.file }),
                );
                const old = slot.value_ptr;
                if (!slot.found_existing) old.* = .{ .cost = cost, .name = name };
                if (cost.instructions > old.cost.instructions) old.cost, old.name = .{ cost, name };
                old.all += cost.instructions;
                old.crates += 1;
            }
        }
    }
    if (total == 0) {
        return w.writeAll(
            "no instructions in this ledger: the system has no counter, or the ledger is older than them\n",
        );
    }
    mem.sortUnstable(Crate, crates.items, {}, Crate.before);
    try w.print("{d:.1} G instructions in {d} crates", .{ giga(total), crates.items.len });
    if (skipped != 0) try w.print(" ({d} more were not scored)", .{skipped});
    try w.writeAll(". The crates with the most:\n");
    for (crates.items[0..@min(top, crates.items.len)]) |c| {
        var ns: u64 = 0;
        for (c.root.cells.values) |cell| ns += cell.ns;
        try w.print("{d:>8.2} G {d:>3}% {d:>6.2} s {d:>5} MiB  {s}:", .{
            giga(c.sum),
            c.sum * 100 / total,
            giga(ns),
            c.root.peak >> 20,
            c.name,
        });
        for (std.enums.values(Rung)) |rung| {
            const cell = c.root.cells.get(rung);
            if (cell.instructions == 0) continue;
            try w.print(" {t} {d:.2}", .{ rung, giga(cell.instructions) });
            if (cell.total != 0 and rung != .graph) {
                try w.print(" ({d} k each)", .{ratio(cell.instructions, cell.total * 1000)});
            }
        }
        try w.writeByte('\n');
    }
    mem.sortUnstable(Crate, crates.items, {}, Crate.larger);
    try w.writeAll("The crates with the most memory at once, without the library that all share:\n");
    for (crates.items[0..@min(top, crates.items.len)]) |c| {
        if (c.root.peak != 0) try w.print("{d:>8} MiB  {s}\n", .{ c.root.peak >> 20, c.name });
    }
    const list = bodies.values();
    mem.sortUnstable(Body, list, {}, Body.before);
    try w.writeAll("The functions with the most in one crate (bodies: with flow; code: all instances):\n");
    for (list[0..@min(top, list.len)]) |b| {
        try w.print("{d:>8.3} G  {t} {s}  {s}:{d}", .{
            giga(b.cost.instructions), b.cost.rung, b.cost.path, b.cost.file,
            b.cost.line,
        });
        if (b.cost.n > 1) try w.print("  {d} instances", .{b.cost.n});
        try w.print("  in {s}\n", .{b.name});
    }
    mem.sortUnstable(Body, list, {}, Body.beforeAll);
    try w.writeAll("The functions with the most over all crates that have them among their dearest:\n");
    for (list[0..@min(top, list.len)]) |b| {
        try w.print("{d:>8.3} G  in {d} crates: {t} {s}\n", .{ giga(b.all), b.crates, b.cost.rung, b.cost.path });
    }
}

pub fn run(a: A, io: Io, file: S, top: usize, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, file);
    try print(a, w, &table, top);
    return 0;
}

test "rust.session slow names the dearest crates and functions and leaves out what was skipped" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    for ([_]struct { S, u32, u64 }{ .{ "small", 0, 1 }, .{ "big", 0, 3 }, .{ "old", 1, 9 } }) |case| {
        var root: ledger.Root = .{ .dir = case[0], .age = case[1] };
        root.cells.getPtr(.code).* = .{
            .measured = true,
            .done = 2,
            .total = 2,
            .instructions = case[2] * 1_000_000_000,
        };
        try root.costs.append(a, .{
            .rung = .code,
            .path = "core::f",
            .file = "lib.rs",
            .line = 7,
            .instructions = case[2] * 500_000_000,
            .n = 2,
        });
        try table.getPtr(.corpus).put(a, case[0], root);
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try print(a, &out.writer, &table, 1);
    for ([_]S{
        "4.0 G instructions in 2 crates (1 more were not scored)",
        "3.00 G  75%   0.00 s     0 MiB  big: code 3.00 (1500000 k each)\n",
        "1.500 G  code core::f  lib.rs:7  2 instances  in big\n",
        "2.000 G  in 2 crates: code core::f\n",
    }) |text| try t.expect(mem.indexOf(u8, out.written(), text) != null);
    try t.expect(mem.indexOf(u8, out.written(), "small:") == null);
}
