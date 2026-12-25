//! The shortest way to more crates that compile whole: which causes to fix together, best first.
//! A crate is done when no cause is left on any rung, so a cause that is alone on one rung but not
//! on the next unlocks nothing. Each step takes one crate's remaining causes, chosen for the most
//! crates done per cause; the best choice of all is NP-hard. A fix can show a cause that was hidden
//! behind it, so the counts are upper bounds.
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const unexplained = @import("keys.zig").unexplained;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const mem = std.mem;

const Cause = struct {
    rung: Rung,
    mark: ledger.Mark,
    reason: S,
    crates: usize = 0,
    example: ledger.Row,
    dir: S,
    system: S = "",
};
const Set = std.DynamicBitSetUnmanaged;
const Crate = struct { name: S, open: Set, done: bool = false };

/// What a row says has to be fixed. A row can wait for a function of another crate, mostly of the library,
/// and that function's own cause is not a row of this crate. A row that waits for a row here says nothing new.
const Blame = struct { rung: Rung, reason: S, waits: bool };

fn blame(row: ledger.Row) ?Blame {
    const prefix = "blocked by ";
    const waits = mem.startsWith(u8, row.reason, prefix);
    if (row.mark != .blocked and !waits) return .{ .rung = row.rung, .reason = row.reason, .waits = false };
    if (mem.startsWith(u8, row.reason, "gap: ")) {
        return .{ .rung = row.rung, .reason = row.reason["gap: ".len..], .waits = false };
    }
    if (!waits) return null;
    const rest = row.reason[prefix.len..];
    const colon = mem.indexOf(u8, rest, ": ") orelse return null;
    return .{
        .rung = std.meta.stringToEnum(Rung, rest[0..colon]) orelse return null,
        .reason = rest[colon + 2 ..],
        .waits = true,
    };
}

/// The name of the error that a cause is one of, without what it is about: `Eq: UnionDerive` is a `UnionDerive`, `unsatisfied_bound
/// u8: Tr` an `unsatisfied_bound`. A gap names the macro first, so its name is the last one in capitals.
fn kind(gap: bool, whole: S) S {
    const prefix = "gap: ";
    const named = mem.startsWith(u8, whole, prefix);
    const reason = if (named) whole[prefix.len..] else whole;
    if (gap or named) {
        var parts = mem.splitBackwardsSequence(u8, reason, ": ");
        while (parts.next()) |part| {
            const word = part[0 .. mem.indexOfScalar(u8, part, ' ') orelse part.len];
            var capitals: usize = 0;
            for (word) |c| {
                if (!std.ascii.isAlphanumeric(c)) break;
                capitals += @intFromBool(std.ascii.isUpper(c));
            } else if (capitals > 1 and std.ascii.isUpper(word[0])) return word;
        }
        if (mem.eql(u8, reason, outputs)) return outputs;
    }
    return reason[0 .. mem.indexOfAny(u8, reason, ": ") orelse reason.len];
}

const outputs = "build outputs";

/// Nothing in the compiler's checks fixes these: a program has to be made or run first.
fn missing(name: S) bool {
    return mem.eql(u8, name, "MacroProgramNotCompiled") or mem.eql(u8, name, outputs);
}

/// Which kinds of error stop the most crates. A crate that waits for a macro program or build outputs has rows that
/// only follow from that, so the kinds are counted in the crates that wait for neither.
fn kinds(a: A, w: *Io.Writer, causes: []const Cause, crates: []const Crate, steps: usize) !void {
    const Kind = struct { rung: Rung, name: S, of: Set, causes: usize = 0, crates: usize = 0, alone: usize = 0 };
    var all: StringArrayHashMapUnmanaged(Kind) = .empty;
    var inputs: Set = try .initEmpty(a, causes.len);
    for (causes, 0..) |c, i| {
        const name = kind(c.mark == .gap, c.reason);
        if (missing(name)) inputs.set(i);
        const slot = try all.getOrPut(a, try std.fmt.allocPrint(a, "{t} {s}", .{ c.rung, name }));
        if (!slot.found_existing) {
            slot.value_ptr.* = .{ .rung = c.rung, .name = name, .of = try .initEmpty(a, causes.len) };
        }
        slot.value_ptr.of.set(i);
    }
    var wait: usize = 0;
    var only: usize = 0;
    var seen: Set = try .initEmpty(a, causes.len);
    for (crates) |c| {
        only += @intFromBool(c.open.subsetOf(inputs));
        var both = try c.open.clone(a);
        both.setIntersection(inputs);
        if (both.count() != 0) {
            wait += 1;
            continue;
        }
        seen.setUnion(c.open);
        for (all.values()) |*k| {
            var here = try c.open.clone(a);
            here.setIntersection(k.of);
            if (here.count() == 0) continue;
            k.crates += 1;
            k.alone += @intFromBool(c.open.subsetOf(k.of));
        }
    }
    for (all.values()) |*k| {
        var here = try k.of.clone(a);
        here.setIntersection(seen);
        k.causes = here.count();
    }
    const list = all.values();
    mem.sort(Kind, list, {}, struct {
        fn less(_: void, x: Kind, y: Kind) bool {
            return if (x.alone != y.alone) x.alone > y.alone else x.crates > y.crates;
        }
    }.less);
    try w.print(
        "{d} crates wait for a macro program or build outputs, {d} of them only for that. What stops the other {d}:\n",
        .{ wait, only, crates.len - wait },
    );
    for (list[0..@min(steps * 3, list.len)]) |k| {
        if (k.crates == 0) break;
        try w.print("    {t} {s}: {d} crates, {d} of them only by this, {d} causes\n", .{
            k.rung,
            k.name,
            k.crates,
            k.alone,
            k.causes,
        });
    }
}

/// The crate to look at: a function of the library fails there and not in the crate that waits for it.
fn home(row: ledger.Row, dir: S) S {
    if (row.mark != .blocked or !std.fs.path.isAbsolute(row.file)) return dir;
    return row.file[0 .. mem.lastIndexOf(u8, row.file, "/src/") orelse return dir];
}

/// The functions and crates that other crates wait for, the ones that alone hold up the most crates first.
fn functions(a: A, w: *Io.Writer, roots: *const ledger.Roots, steps: usize) !void {
    const Wait = struct { row: ledger.Row, crates: usize = 0, alone: usize = 0 };
    var waits: StringArrayHashMapUnmanaged(Wait) = .empty;
    for (roots.values()) |*root| {
        var seen: std.AutoArrayHashMapUnmanaged(usize, void) = .empty;
        var others = false;
        for (root.rows.bad.items) |row| {
            const b = blame(row) orelse continue;
            // Its path is the item that waits, not the one it waits for, or empty when the cause is in the crate
            // itself.
            if (!b.waits or row.path.len == 0 or row.rung == .items or row.rung == .bodies or row.rung == .flow) {
                others = true;
                continue;
            }
            const slot = try waits.getOrPut(a, row.path);
            if (!slot.found_existing) slot.value_ptr.* = .{ .row = row };
            try seen.put(a, slot.index, {});
        }
        for (seen.keys()) |i| waits.values()[i].crates += 1;
        if (!others and seen.count() == 1) waits.values()[seen.keys()[0]].alone += 1;
    }
    const list = waits.values();
    mem.sort(Wait, list, {}, struct {
        fn less(_: void, x: Wait, y: Wait) bool {
            return if (x.alone != y.alone) x.alone > y.alone else x.crates > y.crates;
        }
    }.less);
    if (list.len != 0) try w.print("{d} functions and crates are waited for:\n", .{list.len});
    for (list[0..@min(steps, list.len)]) |x| {
        try w.print("    {d} crates, {d} of them only for this: {s}", .{
            x.crates,
            x.alone,
            x.row.reason["blocked by ".len..],
        });
        try x.row.place(w);
        try w.writeByte('\n');
    }
}

/// The causes that the rows of `root` name, each once, as places in `causes`.
fn causesOf(a: A, causes: *StringArrayHashMapUnmanaged(Cause), root: *const ledger.Root) ![]const usize {
    var found: std.AutoArrayHashMapUnmanaged(usize, void) = .empty;
    for (root.rows.bad.items) |row| {
        const b = blame(row) orelse continue;
        const slot = try causes.getOrPut(a, try std.fmt.allocPrint(a, "{t} {s}", .{ b.rung, b.reason }));
        if (!slot.found_existing) {
            slot.value_ptr.* = .{
                .rung = b.rung,
                .mark = row.mark,
                .reason = b.reason,
                .example = row,
                .dir = home(row, root.dir),
                .system = root.system,
            };
        }
        try found.put(a, slot.index, {});
    }
    return found.keys();
}

/// `lost_to` gets a line for each crate with a row that does not say why. Returns how many there are.
pub fn print(a: A, w: *Io.Writer, lost_to: *Io.Writer, table: *const ledger.Table, steps: usize) !usize {
    // A crate that a partial score skipped was whole once. That is no news, so it stands in no count but its own.
    var scored: ledger.Roots = .empty;
    for (table.getPtrConst(.corpus).keys(), table.getPtrConst(.corpus).values()) |name, root| {
        if (root.age == 0 and !root.class.apart()) try scored.put(a, name, root);
    }
    const roots = &scored;
    var skipped: usize = 0;
    for (table.getPtrConst(.corpus).values()) |*root| skipped += @intFromBool(root.age != 0);
    var causes: StringArrayHashMapUnmanaged(Cause) = .empty;
    // A crate has the causes of each crate that it waits for too.
    var own: std.AutoHashMapUnmanaged(*const ledger.Root, []const usize) = .empty;
    const open_of = try a.alloc([]const usize, roots.count());
    for (roots.values(), open_of) |*root, *open| {
        var all: std.AutoArrayHashMapUnmanaged(usize, void) = .empty;
        for (try causesOf(a, &causes, root)) |i| try all.put(a, i, {});
        var needed: ledger.Needed = .{ .table = table, .root = root };
        while (needed.next()) |one| {
            if (ledger.stops(root, one.root, .reject) == null) continue;
            const slot = try own.getOrPut(a, one.root);
            if (!slot.found_existing) slot.value_ptr.* = try causesOf(a, &causes, one.root);
            for (slot.value_ptr.*) |i| try all.put(a, i, {});
        }
        open.* = all.keys();
        for (all.keys()) |i| causes.values()[i].crates += 1;
    }
    // A score that stopped at a rung says who is whole up to there.
    var last: Rung = .names;
    for (roots.values()) |*root| {
        for ([_]Rung{ .items, .bodies, .flow, .code }) |rung| {
            if (root.cells.getPtrConst(rung).measured and @backingInt(rung) > @backingInt(last)) last = rung;
        }
    }
    var crates: std.ArrayList(Crate) = .empty;
    var whole: usize = 0;
    var silent: usize = 0;
    var apart: usize = 0;
    var lost: usize = 0;
    for (roots.keys(), roots.values(), open_of) |name, *root, stopped_by| {
        var open: Set = try .initEmpty(a, causes.count());
        for (stopped_by) |i| open.set(i);
        for (root.rows.bad.items) |row| {
            if (mem.eql(u8, row.reason, unexplained)) {
                lost += 1;
                try lost_to.print("{s}: {t}", .{ name, row.rung });
                try row.place(lost_to);
                try lost_to.writeByte('\n');
                break;
            }
        }
        if (open.count() != 0) {
            try crates.append(a, .{ .name = name, .open = open });
        } else if (root.clean(last)) {
            whole += 1;
        } else if (root.unharmed(last)) {
            apart += 1;
        } else {
            silent += 1;
            if (root.waits.get(last).len != 0) {
                try w.print("NO CAUSE {s}: waits for {s}, of which no row says why\n", .{ name, root.waits.get(last) });
            } else {
                try w.print("NO CAUSE {s}: not whole, and no row says why\n", .{name});
            }
        }
    }
    try w.print(
        "{d} of {d} crates are whole up to {t}. {d} causes stop {d}, {d} have no cause. A fix can show a hidden cause: counts are upper bounds.\n",
        .{ whole, roots.count(), last, causes.count(), crates.items.len, silent },
    );
    if (apart != 0) {
        try w.print("{d} more have nothing against them but a system library that is not on this machine.\n", .{apart});
    }
    if (skipped != 0) {
        try w.print(
            "{d} more crates were not scored this time and are not counted: they were whole when last scored.\n",
            .{skipped},
        );
    }
    try kinds(a, w, causes.values(), crates.items, steps);
    try functions(a, w, roots, steps);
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
        try w.print("{d}. {d} fixes -> +{d} crates, {d} whole after {d} fixes:", .{
            step,
            best_cost,
            best_done,
            whole,
            fixed,
        });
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
            try w.print("\n        zig-out/bin/blaze-ladder {s} --rung={t}{s}{s} --failures\n", .{
                c.dir,
                c.rung,
                if (c.system.len == 0) "" else " --target=",
                c.system,
            });
        }
    }
    return lost;
}

pub fn run(a: A, io: Io, file: S, steps: usize, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, file);
    var lines = Io.Writer.Allocating.init(a);
    const lost = try print(a, w, &lines.writer, &table, steps);
    if (lost != 0) {
        const to = try std.fmt.allocPrint(a, "{s}.lost", .{file});
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = to, .data = lines.written() });
        try w.print(
            "{d} crates have a row that waits for a refused item and does not say why, so their causes can be too few: {s}\n",
            .{ lost, to },
        );
    }
    return 0;
}

test "rust.session plan takes the causes that finish the most crates" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    // x is alone in two crates. y stops the most crates, but never alone, so x comes first.
    for ([_]struct { S, []const S }{
        .{ "a", &.{"x"} },             .{ "b", &.{"x"} },             .{ "c", &.{ "y", "z" } },
        .{ "d", &.{ "y", "z", "u" } }, .{ "e", &.{ "y", "v", "w" } }, .{ "whole", &.{} },
        .{ "mute", &.{} },
    }) |case| {
        var root: ledger.Root = .{ .dir = "/x" };
        if (!mem.eql(u8, case[0], "mute")) root.cells.getPtr(.code).measured = true;
        for (case[1], 0..) |reason, i| {
            try root.rows.bad.append(a, .{ .key = i, .rung = .flow, .mark = .wrong, .path = "f", .reason = reason });
        }
        try root.rows.bad.append(a, .{ .key = 9, .rung = .names, .mark = .blocked, .reason = "waits" });
        try table.getPtr(.corpus).put(a, case[0], root);
    }
    // This one waits for a function of the library, which has x.
    var root: ledger.Root = .{ .dir = "/x" };
    try root.rows.bad.append(a, .{
        .key = 3,
        .rung = .code,
        .mark = .blocked,
        .path = "core::g",
        .reason = "blocked by flow: x",
    });
    try root.rows.bad.append(a, .{ .key = 4, .rung = .bodies, .mark = .blocked, .path = "f", .reason = unexplained });
    try table.getPtr(.corpus).put(a, "waiter", root);
    try table.getPtr(.corpus).put(a, "skipped", .{ .dir = "/x", .age = 2 });
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    var lost = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try print(a, &out.writer, &lost.writer, &table, 9));
    try t.expectEqualStrings("waiter: bodies  f", mem.trimEnd(u8, lost.written(), " \n"));
    for ([_]S{
        "NO CAUSE mute",
        "1 more crates were not scored this time",
        "1 of 8 crates are whole up to code. 6 causes stop 6, 1 have no cause.",
        "1. 1 fixes -> +3 crates, 4 whole after 1 fixes: a b waiter\n",
        "1 functions and crates are waited for:\n    1 crates, 1 of them only for this: flow: x",
        "wrong flow y (stops 3)",
        "7 whole after 6 fixes",
        "0 crates wait for a macro program or build outputs, 0 of them only for that. What stops the other 6:\n    flow x: 3 crates, 3 of them only by this, 1 causes\n",
    }) |text| try t.expect(mem.indexOf(u8, out.written(), text) != null);
    try t.expect(mem.indexOf(u8, out.written(), " waits") == null);
}

test "rust.session plan names the kind of a cause and counts apart what waits for a program" {
    const t = std.testing;
    for ([_]struct { bool, S, S }{
        .{ true, "Eq: UnionDerive", "UnionDerive" },
        .{ false, "gap: pin_project: MacroProgramNotCompiled", "MacroProgramNotCompiled" },
        .{ false, "gap: Serialize: UnsupportedBridgeMethod span_join", "UnsupportedBridgeMethod" },
        .{ false, "gap: build outputs", outputs },
        .{ false, "gap: FromMeta: MacroProgramNotCompiled", "MacroProgramNotCompiled" },
        .{ true, "hex", "hex" },
        .{ false, "unsatisfied_bound u8: AsRef<T>", "unsatisfied_bound" },
        .{ false, "compile_error: Please", "compile_error" },
        .{ true, "GapOutlives", "GapOutlives" },
    }) |case| try t.expectEqualStrings(case[2], kind(case[0], case[1]));
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    for ([_]struct { S, []const S }{
        .{ "a", &.{"A: MacroProgramNotCompiled"} },
        .{ "b", &.{ "A: MacroProgramNotCompiled", "GapX" } },
        .{ "c", &.{ "GapX a", "GapX b" } },
        .{ "d", &.{ "GapX a", "GapY" } },
    }) |case| {
        var root: ledger.Root = .{ .dir = "/x" };
        for (case[1], 0..) |reason, i| {
            try root.rows.bad.append(a, .{ .key = i, .rung = .flow, .mark = .gap, .path = "f", .reason = reason });
        }
        try table.getPtr(.corpus).put(a, case[0], root);
    }
    var out = Io.Writer.Allocating.init(a);
    var lost = Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try print(a, &out.writer, &lost.writer, &table, 9));
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expect(mem.indexOf(
        u8,
        out.written(),
        "2 crates wait for a macro program or build outputs, 1 of them only for that. What stops the other 2:\n    flow GapX: 2 crates, 1 of them only by this, 2 causes\n    flow GapY: 1 crates, 0 of them only by this, 1 causes\n",
    ) != null);
}
