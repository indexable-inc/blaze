//! The crates to score after a change to `mono/`, `code/` or `layout/`: few that together have every form of `mono/forms.zig`
//! and every refusal that all crates had. A change that acts on a form alone shows in one of them. One that needs two
//! forms at once in one function, or a number, can pass them all, so a full score still has the last word.
const std = @import("std");
const ledger = @import("ledger.zig");
const Lock = @import("../fast/sync.zig").Lock;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// Before the name of a crate and its forms.
const Head = extern struct { name: u32, forms: u32 };

/// What `--forms=FILE` leaves: which crate's work first had which forms. An instance that crates share counts for the
/// one that made it, which has it in every score.
pub const File = struct {
    io: Io,
    file: Io.File,
    end: u64,
    lock: Lock = .{},

    /// An earlier worker of the same score can have left some there, and have died in the middle of one.
    pub fn open(a: A, io: Io, path: S) !File {
        const file = try Io.Dir.cwd().createFile(io, path, .{ .read = true, .truncate = false });
        errdefer file.close(io);
        const bytes = try Io.Dir.cwd().readFileAlloc(io, path, a, .limited(16 << 30));
        defer a.free(bytes);
        var it: Iterator = .{ .bytes = bytes };
        while (it.next()) |_| {}
        return .{ .io = io, .file = file, .end = bytes.len - it.bytes.len };
    }

    pub fn append(f: *File, a: A, name: S, forms: []const u64) !void {
        var out: ArrayList(u8) = .empty;
        defer out.deinit(a);
        try out.appendSlice(a, mem.asBytes(&Head{ .name = @intCast(name.len), .forms = @intCast(forms.len) }));
        try out.appendSlice(a, name);
        try out.appendSlice(a, mem.sliceAsBytes(forms));
        f.lock.lock();
        defer f.lock.unlock();
        try f.file.writePositionalAll(f.io, out.items, f.end);
        f.end += out.items.len;
    }
};

const Entry = struct { name: S, forms: S };
/// Ends before one that is not whole.
const Iterator = struct {
    bytes: S,

    fn next(it: *Iterator) ?Entry {
        if (it.bytes.len < @sizeOf(Head)) return null;
        const head = mem.bytesToValue(Head, it.bytes[0..@sizeOf(Head)]);
        const rest = it.bytes[@sizeOf(Head)..];
        const len = @as(u64, head.name) + @as(u64, head.forms) * 8;
        if (len > rest.len) return null;
        defer it.bytes = rest[@intCast(len)..];
        return .{ .name = rest[0..head.name], .forms = rest[head.name..@intCast(len)] };
    }
};

/// The library is in every score, so what it has needs no crate.
pub const library = "";

const Crate = struct { name: S, cost: u64, forms: ArrayList(u32) = .empty, left: usize = 0 };

/// The best crate next is the one with the most new forms for its price. Its forms only get fewer, so an old number is
/// an upper bound, and only the first of the queue is counted again.
fn choose(a: A, crates: []Crate, covered: *std.DynamicBitSetUnmanaged) ![]const usize {
    const Queue = std.PriorityQueue(usize, []const Crate, struct {
        fn order(all: []const Crate, x: usize, y: usize) std.math.Order {
            const p = &all[x];
            const q = &all[y];
            const one = @as(u128, p.left) * q.cost;
            const two = @as(u128, q.left) * p.cost;
            return if (one != two) std.math.order(two, one) else std.math.order(x, y);
        }
    }.order);
    var queue: Queue = .initContext(crates);
    for (crates, 0..) |*c, i| {
        c.left = c.forms.items.len;
        try queue.push(a, i);
    }
    var out: ArrayList(usize) = .empty;
    while (queue.pop()) |i| {
        const c = &crates[i];
        var n: usize = 0;
        for (c.forms.items) |form| n += @intFromBool(!covered.isSet(form));
        if (n == 0) continue;
        if (n != c.left) {
            c.left = n;
            try queue.push(a, i);
            continue;
        }
        for (c.forms.items) |form| covered.set(form);
        try out.append(a, i);
    }
    return out.items;
}

/// Prints a list for `--crates`.
pub fn run(a: A, io: Io, forms: S, scored: S, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, scored);
    var numbers: std.AutoHashMapUnmanaged(u64, u32) = .empty;
    var crates: std.StringArrayHashMapUnmanaged(Crate) = .empty;
    var always: ArrayList(u32) = .empty;
    var it: Iterator = .{ .bytes = try Io.Dir.cwd().readFileAlloc(io, forms, a, .limited(16 << 30)) };
    while (it.next()) |entry| {
        const to = if (entry.name.len == 0) &always else to: {
            const slot = try crates.getOrPutValue(a, entry.name, .{ .name = entry.name, .cost = 0 });
            break :to &slot.value_ptr.forms;
        };
        for (0..entry.forms.len / 8) |i| {
            const slot = try numbers.getOrPutValue(
                a,
                mem.readInt(u64, entry.forms[i * 8 ..][0..8], @import("builtin").cpu.arch.endian()),
                numbers.count(),
            );
            try to.append(a, slot.value_ptr.*);
        }
    }
    if (it.bytes.len != 0) return error.InvalidForms;
    var total: u64 = 0;
    const roots = table.getPtrConst(.corpus);
    for (roots.keys(), roots.values()) |name, *root| {
        const slot = try crates.getOrPutValue(a, name, .{ .name = name, .cost = 0 });
        for (root.cells.values) |cell| slot.value_ptr.cost += cell.instructions;
        total += slot.value_ptr.cost;
        for (root.rows.bad.items) |row| {
            if (row.rung == .code) {
                const number = try numbers.getOrPutValue(a, std.hash.Wyhash.hash(3, row.reason), numbers.count());
                try slot.value_ptr.forms.append(a, number.value_ptr.*);
            }
        }
    }
    for (crates.values()) |*c| {
        if (c.cost == 0) return error.FormsOfOtherScore;
        mem.sort(u32, c.forms.items, {}, std.sort.asc(u32));
        var n: usize = 0;
        for (c.forms.items) |form| {
            if (n == 0 or c.forms.items[n - 1] != form) {
                c.forms.items[n] = form;
                n += 1;
            }
        }
        c.forms.items.len = n;
    }
    var covered: std.DynamicBitSetUnmanaged = try .initEmpty(a, numbers.count());
    for (always.items) |form| covered.set(form);
    const free = covered.count();
    const chosen = try choose(a, crates.values(), &covered);
    var cost: u64 = 0;
    for (chosen) |i| cost += crates.values()[i].cost;
    try w.print(
        "# {d} of {d} crates have all {d} forms and refusals, {d} of which the library has: {d} of {d} G instructions\n",
        .{ chosen.len, crates.count(), numbers.count(), free, cost / 1_000_000_000, total / 1_000_000_000 },
    );
    for (chosen) |i| try w.print("{s}\n", .{crates.keys()[i]});
    return 0;
}

test "rust.session a sample has every form for little, and a torn file keeps what is whole" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var crates: [4]Crate = undefined;
    for (&crates, [_]u64{ 10, 1, 2, 1 }, [_][]const u32{
        &.{ 0, 1, 2, 3 },
        &.{ 0, 1 },
        &.{ 1, 2, 3 },
        &.{4},
    }) |*c, cost, forms| {
        c.* = .{ .name = "", .cost = cost };
        try c.forms.appendSlice(a, forms);
    }
    var covered: std.DynamicBitSetUnmanaged = try .initEmpty(a, 5);
    covered.set(4);
    try t.expectEqualSlices(usize, &.{ 1, 2 }, try choose(a, &crates, &covered));
    try t.expectEqual(5, covered.count());

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const path = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const at = try std.fs.path.join(a, &.{ path, "forms" });
    var first = try File.open(a, t.io, at);
    try first.append(a, "one", &.{ 1, 2 });
    const whole = first.end;
    try first.append(a, "two", &.{3});
    try first.file.setLength(t.io, first.end - 1);
    first.file.close(t.io);
    var second = try File.open(a, t.io, at);
    try t.expectEqual(whole, second.end);
    try second.append(a, "three", &.{4});
    second.file.close(t.io);
    var it: Iterator = .{ .bytes = try Io.Dir.cwd().readFileAlloc(t.io, at, a, .unlimited) };
    try t.expectEqualStrings("one", it.next().?.name);
    try t.expectEqualStrings("three", it.next().?.name);
    try t.expectEqual(null, it.next());
}
