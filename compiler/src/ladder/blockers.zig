//! Every cause that stops a function of the library on one rung, in a ledger, with places.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

const Cause = struct {
    row: ledger.Row,
    dir: S,
    n: u64 = 0,
    crates: usize = 0,
    last: S = "",
    places: std.ArrayList(Place) = .empty,

    const Place = struct { crate: S, row: ledger.Row };

    fn before(_: void, x: Cause, y: Cause) bool {
        // What waits for something else is fixed by fixing that.
        const waits = .{ x.row.mark == .blocked, y.row.mark == .blocked };
        if (waits[0] != waits[1]) return waits[1];
        return if (x.n != y.n) x.n > y.n else std.mem.lessThan(u8, x.row.reason, y.row.reason);
    }
};

pub fn print(a: A, w: *Io.Writer, table: *const ledger.Table, rung: Rung, places: usize) !void {
    const roots = table.getPtrConst(.sysroot);
    var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
    var sum: ledger.Cell = .{};
    var clean: usize = 0;
    for (roots.keys(), roots.values()) |name, *root| {
        const cell = root.cells.get(rung);
        if (!cell.measured) return error.RungNotScored;
        sum.done += cell.done;
        sum.total += cell.total;
        clean += @intFromBool(root.clean(rung));
        for (root.rows.bad.items) |row| {
            if (row.rung != rung) continue;
            const slot = try causes.getOrPut(a, try std.fmt.allocPrint(a, "{t} {s}", .{ row.mark, row.reason }));
            const cause = slot.value_ptr;
            if (!slot.found_existing) cause.* = .{ .row = row, .dir = root.dir };
            cause.n += row.n;
            if (!std.mem.eql(u8, cause.last, name)) cause.crates += 1;
            cause.last = name;
            if (cause.places.items.len < places) try cause.places.append(a, .{ .crate = name, .row = row });
        }
    }
    try w.print("{t}: {d} of {d} units ok, {d} of {d} library crates whole, {d} causes\n", .{
        rung,
        sum.done,
        sum.total,
        clean,
        roots.count(),
        causes.count(),
    });
    std.mem.sortUnstable(Cause, causes.values(), {}, Cause.before);
    for (causes.values()) |*c| {
        try w.print("{d} in {d} crates: {t} {s}\n", .{ c.n, c.crates, c.row.mark, c.row.reason });
        for (c.places.items) |p| {
            try w.print("    {s}", .{p.crate});
            try p.row.place(w);
            try w.writeByte('\n');
        }
        try w.print("    zig-out/bin/blaze-ladder {s} --rung={t} --failures\n", .{ c.dir, rung });
    }
}

pub fn run(a: A, io: Io, file: S, rung: Rung, places: usize, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, file);
    try print(a, w, &table, rung, places);
    return 0;
}

test "rust.session blockers lists the library's causes on one rung with places" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    for ([_]S{ "core", "alloc" }) |name| {
        var root: ledger.Root = .{ .dir = name };
        root.cells.getPtr(.flow).* = .{ .measured = true, .done = 2, .total = 5 };
        for ([_]struct { Rung, ledger.Mark, S }{
            .{ .flow, .gap, "x" },          .{ .flow, .gap, "x" }, .{ .flow, .blocked, "waits" },
            .{ .code, .gap, "other rung" },
        }, 0..) |row, i|
            try root.rows.bad.append(a, .{
                .key = i,
                .rung = row[0],
                .mark = row[1],
                .path = "f",
                .reason = row[2],
                .file = "src/lib.rs",
                .line = 3,
            });
        try table.getPtr(.sysroot).put(a, name, root);
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try print(a, &out.writer, &table, .flow, 1);
    try t.expectEqualStrings(
        \\flow: 4 of 10 units ok, 0 of 2 library crates whole, 2 causes
        \\4 in 2 crates: gap x
        \\    core  f  src/lib.rs:3
        \\    zig-out/bin/blaze-ladder core --rung=flow --failures
        \\2 in 2 crates: blocked waits
        \\    core  f  src/lib.rs:3
        \\    zig-out/bin/blaze-ladder core --rung=flow --failures
        \\
    , out.written());
    try t.expectError(error.RungNotScored, print(a, &out.writer, &table, .items, 1));
}
