//! What a score knows of every function: on each rung it is ok, or a row says why not.
//! Ok is a hash of the item's stable path (keys.zig), since there are a million of them. A row keeps its text.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const Rung = @import("mod.zig").Rung;
const State = rust.state.State;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const EnumArray = std.EnumArray;
const enums = std.enums;
const mem = std.mem;

/// Why an item is not ok on a rung. `blocked` is no state of its own: an earlier rung, or
/// something the item uses, already has the gap or the error.
pub const Mark = enum(u8) {
    gap,
    wrong,
    blocked,

    pub fn of(state: State) Mark {
        return switch (state) {
            .gap => .gap,
            .wrong => .wrong,
            .blocked => .blocked,
        };
    }
};

pub const Row = struct {
    key: u64,
    rung: Rung,
    mark: Mark,
    /// Empty when the row is about the whole crate or a file.
    path: S = "",
    reason: S,
    /// Relative to the root's directory when the file is inside it.
    file: S = "",
    line: u32 = 0,
    /// The source line, and the types that disagree.
    detail: S = "",
    /// How many units it stands for: the code rung counts instances.
    n: u32 = 1,

    fn less(_: void, x: Row, y: Row) bool {
        if (x.rung != y.rung) return @backingInt(x.rung) < @backingInt(y.rung);
        switch (mem.order(u8, x.path, y.path)) {
            .lt => return true,
            .gt => return false,
            .eq => {},
        }
        if (x.key != y.key) return x.key < y.key;
        if (x.mark != y.mark) return rank(x.mark) < rank(y.mark);
        return mem.lessThan(u8, x.reason, y.reason);
    }

    fn rank(m: Mark) u8 {
        return switch (m) {
            .wrong => 0,
            .gap => 1,
            .blocked => 2,
        };
    }

    pub fn print(r: Row, w: *Io.Writer) !void {
        try w.print("{t} {t} {s}", .{ r.mark, r.rung, r.reason });
        try r.place(w);
        try w.writeByte('\n');
    }

    pub fn place(r: Row, w: *Io.Writer) !void {
        if (r.path.len != 0) try w.print("  {s}", .{r.path});
        if (r.file.len != 0) try w.print("  {s}:{d}", .{ r.file, r.line });
        if (r.detail.len != 0) try w.print(": {s}", .{r.detail});
    }
};

pub const Rows = struct {
    ok: EnumArray(Rung, std.ArrayList(u64)) = .initFill(.empty),
    bad: std.ArrayList(Row) = .empty,

    pub fn copy(r: *Rows, a: A, part: *const Rows) !void {
        for (&r.ok.values, part.ok.values) |*to, from| try to.appendSlice(a, from.items);
        try r.bad.ensureUnusedCapacity(a, part.bad.items.len);
        for (part.bad.items) |row| {
            var own = row;
            inline for (.{ "path", "reason", "file", "detail" }) |f| @field(own, f) = try a.dupe(u8, @field(row, f));
            r.bad.appendAssumeCapacity(own);
        }
    }

    /// Order does not depend on which lane found what. One row stays per item, or per reason on
    /// the code rung, and an item with a row is not ok.
    pub fn settle(r: *Rows, scratch: A) !void {
        mem.sortUnstable(Row, r.bad.items, {}, Row.less);
        var failing: std.AutoHashMapUnmanaged(struct { rung: Rung, key: u64 }, void) = .empty;
        defer failing.deinit(scratch);
        var kept: usize = 0;
        for (r.bad.items) |row| {
            try failing.put(scratch, .{ .rung = row.rung, .key = row.key }, {});
            if (kept != 0) {
                const last = &r.bad.items[kept - 1];
                if (last.rung == row.rung and last.key == row.key) {
                    const same = mem.eql(u8, last.reason, row.reason);
                    if (same and (row.rung == .code or row.path.len == 0)) last.n += row.n;
                    if (same or row.rung != .code) continue;
                }
            }
            r.bad.items[kept] = row;
            kept += 1;
        }
        r.bad.shrinkRetainingCapacity(kept);
        for (&r.ok.values, 0..) |*ok, i| {
            mem.sortUnstable(u64, ok.items, {}, std.sort.asc(u64));
            var last: ?u64 = null;
            var n: usize = 0;
            for (ok.items) |key| {
                if (last == key) continue;
                last = key;
                if (failing.contains(.{
                    .rung = @fromBackingInt(@as(@typeInfo(Rung).@"enum".tag_type, @intCast(i))),
                    .key = key,
                })) {
                    continue;
                }
                ok.items[n] = key;
                n += 1;
            }
            ok.shrinkRetainingCapacity(n);
        }
    }

    pub fn has(r: *const Rows, rung: Rung, key: u64) bool {
        const keys = r.ok.getPtrConst(rung).items;
        const i = std.sort.lowerBound(u64, keys, key, struct {
            fn order(want: u64, x: u64) std.math.Order {
                return std.math.order(want, x);
            }
        }.order);
        return i < keys.len and keys[i] == key;
    }
};

pub const Group = enum(u8) { sysroot, corpus };

pub const Cell = struct {
    measured: bool = false,
    done: u64 = 0,
    total: u64 = 0,
    ns: u64 = 0,
    /// 0: the system has no counter, or an older ledger.
    instructions: u64 = 0,
};

/// What one function costs on one rung.
pub const Cost = struct {
    rung: Rung,
    path: S,
    file: S = "",
    line: u32 = 0,
    instructions: u64,
    /// How many units it stands for: the code rung counts instances.
    n: u32 = 1,

    /// A root keeps its dearest functions: enough to name the dearest of all roots.
    pub const kept = 20;

    pub fn dearer(_: void, x: Cost, y: Cost) bool {
        if (x.instructions != y.instructions) return x.instructions > y.instructions;
        if (x.rung != y.rung) return @backingInt(x.rung) < @backingInt(y.rung);
        return mem.lessThan(u8, x.path, y.path);
    }
};

/// Who decides whether a crate can build.
pub const Class = enum(u8) {
    ours,
    /// Names that its own source uses are there only with its docs.rs features, so it is scored with those.
    other_features,
    /// Other features did not help, or some script has no output for them yet.
    tried_features,
    /// Its own source has a `compile_error!` on every system asked, with its docs.rs features too.
    source,
    /// docs.rs builds it only for systems that this compiler has no cfgs or no machine code for, and it fails
    /// elsewhere.
    system,
    /// A build script refuses its defaults here, such as one that wants a feature or a system library, so it is scored
    /// with other features, under which its scripts run.
    script_features,
    /// All that it lacks are names in unstable modules of the library. They come and go with the nightly, and the
    /// pinned one has other names there, so rustc refuses the crate too.
    toolchain,

    /// Nothing in this compiler can make such a crate whole.
    pub fn apart(c: Class) bool {
        return switch (c) {
            .source, .system, .toolchain => true,
            .ours, .other_features, .tried_features, .script_features => false,
        };
    }
};

pub const Root = struct {
    /// What `blaze-ladder DIR --rung=R` takes to measure it alone.
    dir: S,
    /// Rounds since it was scored. Above 0 a partial score skipped it, and the rest is what that round said.
    age: u32 = 0,
    /// What it is built from: sources, configuration, outputs of scripts, dependencies. 0 when that is not known.
    inputs: u64 = 0,
    /// Of what the crates that its code rows are about were built, for `carry.zig`. 0: those rows serve no later score.
    built: u64 = 0,
    costs: std.ArrayList(Cost) = .empty,
    /// The most bytes that its lane held at once. The library that every crate shares is not in it.
    peak: u64 = 0,
    cells: EnumArray(Rung, Cell) = .initFill(.{}),
    rows: Rows = .{},
    /// The system libraries that are not here, with the crate that wants each. Such a crate is never whole.
    without: S = "",
    /// The triple that it was scored for, when that is not the system of this machine. See `system.zig`.
    system: S = "",
    class: Class = .ours,
    /// Every crate that it is built from, by the names that they have in a table.
    needs: Needs = .initFill(&.{}),
    /// By rung: the first of `needs` that is not answered there, by its name. `settle` knows it; a file does not hold
    /// it.
    waits: EnumArray(Rung, S) = .initFill(""),

    /// The names rung is the first that needs the whole crate.
    pub fn loads(r: *const Root) bool {
        return r.cells.getPtrConst(.names).measured;
    }

    pub fn clean(r: *const Root, rung: Rung) bool {
        return r.without.len == 0 and r.unharmed(rung);
    }

    /// Also of a crate that was checked without a library.
    pub fn unharmed(r: *const Root, rung: Rung) bool {
        return r.waits.get(rung).len == 0 and r.answered(rung);
    }

    /// Nothing in the crate itself is against it. Whether it is whole depends on those that it needs too.
    pub fn answered(r: *const Root, rung: Rung) bool {
        const c = r.cells.get(rung);
        if (!c.measured or c.done != c.total) return false;
        for (r.rows.bad.items) |row| if (row.rung == rung) return false;
        return true;
    }
};

pub const Roots = std.StringArrayHashMapUnmanaged(Root);
pub const Table = EnumArray(Group, Roots);
pub const Needs = EnumArray(Group, []const S);

/// What `root` needs and `table` has, but for the library when the root was scored for another system than it.
pub const Needed = struct {
    table: *const Table,
    root: *const Root,
    group: usize = 0,
    next_name: usize = 0,
    /// Those that are not in the table, so that only what the root itself saw of them is known.
    unscored: usize = 0,

    pub const One = struct { group: Group, name: S, root: *const Root };

    pub fn next(n: *Needed) ?One {
        while (n.group < n.root.needs.values.len) {
            const group: Group = @fromBackingInt(@as(u8, @intCast(n.group)));
            const names = n.root.needs.get(group);
            if (n.next_name == names.len) {
                n.group += 1;
                n.next_name = 0;
                continue;
            }
            const name = names[n.next_name];
            n.next_name += 1;
            const other = group == .sysroot and n.root.system.len != 0;
            if (!other) {
                if (n.table.getPtrConst(group).getPtr(name)) |found| {
                    return .{ .group = group, .name = name, .root = found };
                }
            }
            n.unscored += 1;
        }
        return null;
    }
};

/// The first rung up to `last` on which `needed` is not answered though `root` was asked there.
pub fn stops(root: *const Root, needed: *const Root, last: Rung) ?Rung {
    for (enums.values(Rung)) |rung| {
        if (@backingInt(rung) > @backingInt(last)) return null;
        if (root.cells.getPtrConst(rung).measured and !needed.answered(rung)) return rung;
    }
    return null;
}

/// Says of every crate which one it waits for on each rung, so that each reader of a table counts the same crates as
/// whole. Again after any change of a root.
pub fn settle(table: *Table) void {
    for (&table.values) |*roots| {
        for (roots.values()) |*root| {
            root.waits = .initFill("");
            var needed: Needed = .{ .table = table, .root = root };
            while (needed.next()) |one| {
                const first = stops(root, one.root, .reject) orelse continue;
                for (enums.values(Rung)) |rung| {
                    if (@backingInt(rung) < @backingInt(first) or root.waits.get(rung).len != 0) continue;
                    root.waits.set(rung, one.name);
                }
            }
        }
    }
}

/// Layout: head, strings (length, bytes), roots. A row names its strings by number.
/// Each version is one letter, so that all are as long.
const magic = "blaze ledger B\n";
/// Without `built`.
const tenth_magic = "blaze ledger A\n";
/// Also without the tests rung, which is the last.
const ninth_magic = "blaze ledger 9\n";
/// Also without what a crate needs.
const eighth_magic = "blaze ledger 8\n";
/// Also without classes.
const seventh_magic = "blaze ledger 7\n";
/// Also without systems.
const sixth_magic = "blaze ledger 6\n";
/// Also without missing libraries.
const fifth_magic = "blaze ledger 5\n";
/// Also without inputs.
const fourth_magic = "blaze ledger 4\n";
/// Also without ages and costs.
const third_magic = "blaze ledger 3\n";
/// Also without instructions.
const second_magic = "blaze ledger 2\n";
/// Also without the reject rung.
const first_magic = "blaze ledger 1\n";

const Pool = struct {
    a: A,
    map: std.StringArrayHashMapUnmanaged(void) = .empty,

    fn id(p: *Pool, s: S) !u32 {
        return @intCast((try p.map.getOrPut(p.a, s)).index);
    }
};

const texts = .{ "path", "reason", "file", "detail" };
const cost_texts = .{ "path", "file" };

pub fn write(a: A, w: *Io.Writer, table: *const Table) !void {
    var strings: Pool = .{ .a = a };
    for (&table.values) |*roots| {
        for (roots.keys(), roots.values()) |name, *root| {
            _ = try strings.id(name);
            _ = try strings.id(root.dir);
            _ = try strings.id(root.without);
            _ = try strings.id(root.system);
            for (root.needs.values) |needs| {
                for (needs) |need| {
                    _ = try strings.id(need);
                }
            }
            for (root.rows.bad.items) |row| {
                inline for (texts) |f| {
                    _ = try strings.id(@field(row, f));
                }
            }
            for (root.costs.items) |cost| {
                inline for (cost_texts) |f| {
                    _ = try strings.id(@field(cost, f));
                }
            }
        }
    }
    try w.writeAll(magic);
    try w.writeInt(u32, @intCast(strings.map.count()), .little);
    for (strings.map.keys()) |s| {
        try w.writeInt(u32, @intCast(s.len), .little);
        try w.writeAll(s);
    }
    for (&table.values) |*roots| {
        try w.writeInt(u32, @intCast(roots.count()), .little);
        for (roots.keys(), roots.values()) |name, *root| {
            try w.writeInt(u32, try strings.id(name), .little);
            try w.writeInt(u32, try strings.id(root.dir), .little);
            try w.writeInt(u32, root.age, .little);
            try w.writeInt(u64, root.peak, .little);
            try w.writeInt(u64, root.inputs, .little);
            try w.writeInt(u64, root.built, .little);
            try w.writeInt(u32, try strings.id(root.without), .little);
            try w.writeInt(u32, try strings.id(root.system), .little);
            try w.writeByte(@backingInt(root.class));
            for (root.needs.values) |needs| {
                try w.writeInt(u32, @intCast(needs.len), .little);
                for (needs) |need| try w.writeInt(u32, try strings.id(need), .little);
            }
            for (root.cells.values) |c| {
                try w.writeByte(@intFromBool(c.measured));
                inline for (.{ c.done, c.total, c.ns, c.instructions }) |n| try w.writeInt(u64, n, .little);
            }
            for (&root.rows.ok.values) |*ok| {
                try w.writeInt(u32, @intCast(ok.items.len), .little);
                for (ok.items) |key| try w.writeInt(u64, key, .little);
            }
            try w.writeInt(u32, @intCast(root.rows.bad.items.len), .little);
            for (root.rows.bad.items) |row| {
                try w.writeInt(u64, row.key, .little);
                try w.writeByte(@backingInt(row.rung));
                try w.writeByte(@backingInt(row.mark));
                try w.writeInt(u32, row.line, .little);
                try w.writeInt(u32, row.n, .little);
                inline for (texts) |f| try w.writeInt(u32, try strings.id(@field(row, f)), .little);
            }
            try w.writeInt(u32, @intCast(root.costs.items.len), .little);
            for (root.costs.items) |cost| {
                try w.writeByte(@backingInt(cost.rung));
                try w.writeInt(u64, cost.instructions, .little);
                try w.writeInt(u32, cost.line, .little);
                try w.writeInt(u32, cost.n, .little);
                inline for (cost_texts) |f| try w.writeInt(u32, try strings.id(@field(cost, f)), .little);
            }
        }
    }
}

const Input = struct {
    bytes: S,

    fn take(i: *Input, n: usize) !S {
        if (n > i.bytes.len) return error.InvalidLedger;
        defer i.bytes = i.bytes[n..];
        return i.bytes[0..n];
    }

    fn int(i: *Input, comptime T: type) !T {
        return mem.readInt(T, (try i.take(@sizeOf(T)))[0..@sizeOf(T)], .little);
    }

    /// How many follow, each of at least `size` bytes, so a broken file cannot ask for the world.
    fn count(i: *Input, size: usize) !u32 {
        const n = try i.int(u32);
        if (n > i.bytes.len / size) return error.InvalidLedger;
        return n;
    }

    fn text(i: *Input, strings: []const S) !S {
        const n = try i.int(u32);
        return if (n < strings.len) strings[n] else error.InvalidLedger;
    }
};

pub fn parse(a: A, bytes: S) !Table {
    const first = mem.startsWith(u8, bytes, first_magic);
    const latest = mem.startsWith(u8, bytes, magic);
    const tested = latest or mem.startsWith(u8, bytes, tenth_magic);
    const newest = tested or mem.startsWith(u8, bytes, ninth_magic);
    const classes = newest or mem.startsWith(u8, bytes, eighth_magic);
    const systems = classes or mem.startsWith(u8, bytes, seventh_magic);
    const libraries = systems or mem.startsWith(u8, bytes, sixth_magic);
    const known = libraries or mem.startsWith(u8, bytes, fifth_magic);
    const aged = known or mem.startsWith(u8, bytes, fourth_magic);
    const counted = aged or mem.startsWith(u8, bytes, third_magic);
    if (!first and !counted and !mem.startsWith(u8, bytes, second_magic)) return error.InvalidLedger;
    const width = enums.values(Rung).len - @intFromBool(first) - @intFromBool(!tested);
    var in: Input = .{ .bytes = bytes[magic.len..] };
    const strings = try a.alloc(S, try in.count(4));
    for (strings) |*s| s.* = try in.take(try in.int(u32));
    var table: Table = .initFill(.empty);
    for (&table.values) |*roots| {
        for (0..try in.count(8)) |_| {
            const slot = try roots.getOrPut(a, try in.text(strings));
            if (slot.found_existing) return error.InvalidLedger;
            const root = slot.value_ptr;
            root.* = .{
                .dir = try in.text(strings),
                .age = if (aged) try in.int(u32) else 0,
                .peak = if (aged) try in.int(u64) else 0,
                .inputs = if (known) try in.int(u64) else 0,
                .built = if (latest) try in.int(u64) else 0,
                .without = if (libraries) try in.text(strings) else "",
                .system = if (systems) try in.text(strings) else "",
                .class = if (classes) enums.fromInt(Class, try in.int(u8)) orelse return error.InvalidLedger else .ours,
            };
            if (newest) {
                for (&root.needs.values) |*needs| {
                    const names = try a.alloc(S, try in.count(4));
                    for (names) |*name| name.* = try in.text(strings);
                    needs.* = names;
                }
            }
            for (root.cells.values[0..width]) |*c| {
                c.* = .{
                    .measured = try in.int(u8) != 0,
                    .done = try in.int(u64),
                    .total = try in.int(u64),
                    .ns = try in.int(u64),
                    .instructions = if (counted) try in.int(u64) else 0,
                };
            }
            for (root.rows.ok.values[0..width]) |*ok| {
                const keys = try a.alloc(u64, try in.count(8));
                for (keys) |*key| key.* = try in.int(u64);
                ok.* = .fromOwnedSlice(keys);
            }
            const rows = try a.alloc(Row, try in.count(34));
            for (rows) |*row| {
                row.* = .{
                    .key = try in.int(u64),
                    .rung = enums.fromInt(Rung, try in.int(u8)) orelse return error.InvalidLedger,
                    .mark = enums.fromInt(Mark, try in.int(u8)) orelse return error.InvalidLedger,
                    .line = try in.int(u32),
                    .n = try in.int(u32),
                    .reason = "",
                };
                inline for (texts) |f| @field(row, f) = try in.text(strings);
            }
            root.rows.bad = .fromOwnedSlice(rows);
            if (!aged) continue;
            const costs = try a.alloc(Cost, try in.count(25));
            for (costs) |*cost| {
                cost.* = .{
                    .rung = enums.fromInt(Rung, try in.int(u8)) orelse return error.InvalidLedger,
                    .instructions = try in.int(u64),
                    .line = try in.int(u32),
                    .n = try in.int(u32),
                    .path = "",
                };
                inline for (cost_texts) |f| @field(cost, f) = try in.text(strings);
            }
            root.costs = .fromOwnedSlice(costs);
        }
    }
    if (in.bytes.len != 0) return error.InvalidLedger;
    return table;
}

/// Which builds of the packages a ledger is about: the id of a together.zig file, or zero where each root has its own.
/// Two ledgers with other builds have nothing to say about each other.
pub const Builds = [32]u8;
pub const own_builds: Builds = @splat(0);
/// Before the head of a ledger whose roots share their builds; then `Builds`.
const together_magic = "blaze shared builds\n";

pub fn buildsOf(io: Io, file: S) !Builds {
    var head: [together_magic.len + @sizeOf(Builds)]u8 = undefined;
    const f = try Io.Dir.cwd().openFile(io, file, .{});
    defer f.close(io);
    const n = try f.readPositionalAll(io, &head, 0);
    return if (n == head.len and mem.startsWith(u8, &head, together_magic))
        head[together_magic.len..].*
    else
        own_builds;
}

/// A ledger, or the journal of a score that was stopped: a ledger per finished crate, each after its length.
pub fn load(a: A, io: Io, file: S) !Table {
    return (try loadAll(a, io, file)).table;
}

/// Before the head, and after the builds: the length of what `carry.zig` keeps, and that.
const answers_magic = "blaze answers 1\n";
pub const All = struct { table: Table, answers: S };

pub fn loadAll(a: A, io: Io, file: S) !All {
    const text = try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(8 << 30));
    var bytes: S = if (mem.startsWith(u8, text, together_magic) and text.len >= together_magic.len + @sizeOf(Builds))
        text[together_magic.len + @sizeOf(Builds) ..]
    else
        text;
    var answers: S = "";
    if (mem.startsWith(u8, bytes, answers_magic)) {
        var in: Input = .{ .bytes = bytes[answers_magic.len..] };
        answers = try in.take(std.math.cast(usize, try in.int(u64)) orelse return error.InvalidLedger);
        bytes = in.bytes;
    }
    var table: Table = .initFill(.empty);
    if (bytes.len < 8 + magic.len or !mem.eql(u8, bytes[8..][0..magic.len], magic)) {
        table = try parse(a, bytes);
    } else {
        try join(a, bytes[0..whole(bytes)], &table);
    }
    settle(&table);
    return .{ .table = table, .answers = answers };
}

/// How long the finished ledgers of a journal are. Its writer may have died in the middle of one.
pub fn whole(journal: S) usize {
    var end: usize = 0;
    while (journal.len - end >= 8) {
        const len = mem.readInt(u64, journal[end..][0..8], .little);
        if (len > journal.len - end - 8) break;
        end += 8 + @as(usize, @intCast(len));
    }
    return end;
}

pub fn join(a: A, journal: S, table: *Table) !void {
    var rest = journal;
    while (rest.len != 0) {
        const len: usize = @intCast(mem.readInt(u64, rest[0..8], .little));
        const one = try parse(a, rest[8..][0..len]);
        rest = rest[8 + len ..];
        for (&table.values, &one.values) |*to, *from| {
            for (from.keys(), from.values()) |name, root| {
                const slot = try to.getOrPut(a, name);
                if (slot.found_existing) return error.DuplicateScore;
                slot.value_ptr.* = root;
            }
        }
    }
}

pub fn save(a: A, io: Io, file: S, table: *const Table, builds: Builds, answers: S) !void {
    var output = try Io.Dir.cwd().createFileAtomic(io, file, .{ .replace = true });
    defer output.deinit(io);
    var buf: [1 << 16]u8 = undefined;
    var writer = output.file.writer(io, &buf);
    if (!mem.eql(u8, &builds, &own_builds)) {
        try writer.interface.writeAll(together_magic);
        try writer.interface.writeAll(&builds);
    }
    if (answers.len != 0) {
        try writer.interface.writeAll(answers_magic);
        try writer.interface.writeInt(u64, answers.len, .little);
        try writer.interface.writeAll(answers);
    }
    try write(a, &writer.interface, table);
    try writer.interface.flush();
    try output.replace(io);
}

test "rust.session ledger settles one row per item and survives its file" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Table = .initFill(.empty);
    var rows: Rows = .{};
    try rows.ok.getPtr(.bodies).appendSlice(a, &.{ 9, 3, 7, 3 });
    for ([_]Row{
        .{ .key = 7, .rung = .bodies, .mark = .blocked, .path = "c::f", .reason = "Reported" },
        .{
            .key = 7,
            .rung = .bodies,
            .mark = .wrong,
            .path = "c::f",
            .reason = "mismatched_types",
            .file = "src/lib.rs",
            .line = 4,
        },
        .{ .key = 1, .rung = .code, .mark = .gap, .path = "c::g", .reason = "GapAsm" },
        .{ .key = 1, .rung = .code, .mark = .gap, .path = "c::g", .reason = "GapAsm" },
        .{ .key = 1, .rung = .code, .mark = .gap, .path = "c::g", .reason = "GapBody" },
    }) |row| try rows.bad.append(a, row);
    try rows.settle(a);
    try t.expectEqualSlices(u64, &.{ 3, 9 }, rows.ok.getPtr(.bodies).items);
    try t.expectEqual(3, rows.bad.items.len);
    try t.expectEqual(Mark.wrong, rows.bad.items[0].mark);
    try t.expectEqual(2, rows.bad.items[1].n);
    try t.expect(rows.has(.bodies, 9) and !rows.has(.bodies, 7) and !rows.has(.flow, 9));
    try table.getPtr(.corpus).put(a, "c-1.0.0", .{
        .dir = "/x/c-1.0.0",
        .age = 3,
        .inputs = 8,
        .built = 9,
        .rows = rows,
        .without = "x >= 2",
        .system = "s",
        .class = .source,
        .needs = .init(.{ .sysroot = &.{ "core", "std" }, .corpus = &.{"d-1.0.0"} }),
    });
    const costs = [_]Cost{.{
        .rung = .code,
        .path = "c::g",
        .file = "src/lib.rs",
        .line = 5,
        .instructions = 1 << 40,
        .n = 6,
    }};
    try table.getPtr(.corpus).getPtr("c-1.0.0").?.costs.appendSlice(a, &costs);
    table.getPtr(.corpus).getPtr("c-1.0.0").?.cells.getPtr(.code).* = .{
        .measured = true,
        .done = 1,
        .total = 2,
        .ns = 3,
        .instructions = 4,
    };
    var out = Io.Writer.Allocating.init(a);
    try write(a, &out.writer, &table);
    const back = try parse(a, out.written());
    try t.expectEqualDeep(rows.bad.items, back.getPtrConst(.corpus).get("c-1.0.0").?.rows.bad.items);
    try t.expectEqual(4, back.getPtrConst(.corpus).get("c-1.0.0").?.cells.get(.code).instructions);
    try t.expectEqual(3, back.getPtrConst(.corpus).get("c-1.0.0").?.age);
    try t.expectEqual(8, back.getPtrConst(.corpus).get("c-1.0.0").?.inputs);
    try t.expectEqual(9, back.getPtrConst(.corpus).get("c-1.0.0").?.built);
    try t.expectEqualStrings("x >= 2", back.getPtrConst(.corpus).get("c-1.0.0").?.without);
    try t.expectEqualStrings("s", back.getPtrConst(.corpus).get("c-1.0.0").?.system);
    try t.expectEqualDeep(
        table.getPtrConst(.corpus).get("c-1.0.0").?.needs,
        back.getPtrConst(.corpus).get("c-1.0.0").?.needs,
    );
    try t.expectEqual(.source, back.getPtrConst(.corpus).get("c-1.0.0").?.class);
    try t.expectEqualDeep(&costs, back.getPtrConst(.corpus).get("c-1.0.0").?.costs.items);
    // Every cut of the file is refused.
    for (0..out.written().len) |n| try t.expectError(error.InvalidLedger, parse(a, out.written()[0..n]));
}

test "rust.session a crate waits for one that it needs and that has no answer on a rung" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Table = .initFill(.empty);
    const measured: Cell = .{ .measured = true, .done = 1, .total = 1 };
    const Case = struct {
        group: Group = .corpus,
        name: S,
        needs: Needs = .initFill(&.{}),
        system: S = "",
        bad: ?Rung = null,
        want: [2]S,
    };
    const cases = [_]Case{
        .{ .group = .sysroot, .name = "libc", .bad = .names, .want = .{ "", "" } },
        .{ .group = .sysroot, .name = "core", .want = .{ "", "" } },
        .{
            .name = "bodies",
            .needs = .init(.{ .sysroot = &.{"core"}, .corpus = &.{} }),
            .bad = .bodies,
            .want = .{ "", "" },
        },
        .{
            .name = "std",
            .needs = .init(.{ .sysroot = &.{ "core", "libc" }, .corpus = &.{"bodies"} }),
            .want = .{ "libc", "libc" },
        },
        .{
            .name = "no-std",
            .needs = .init(.{ .sysroot = &.{"core"}, .corpus = &.{ "old", "bodies" } }),
            .want = .{ "", "bodies" },
        },
        .{
            .name = "away",
            .needs = .init(.{ .sysroot = &.{"libc"}, .corpus = &.{} }),
            .system = "s",
            .want = .{ "", "" },
        },
        .{ .name = "alone", .needs = .init(.{ .sysroot = &.{"core"}, .corpus = &.{"old"} }), .want = .{ "", "" } },
    };
    for (cases) |case| {
        var root: Root = .{ .dir = "/x", .needs = case.needs, .system = case.system };
        for ([_]Rung{ .names, .bodies }) |rung| root.cells.set(rung, measured);
        if (case.bad) |rung| try root.rows.bad.append(a, .{ .key = 1, .rung = rung, .mark = .gap, .reason = "x" });
        try table.getPtr(case.group).put(a, case.name, root);
    }
    // A second time says the same.
    for (0..2) |_| settle(&table);
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case.name});
        const root = table.getPtrConst(case.group).getPtr(case.name).?;
        for ([_]Rung{ .names, .bodies }, case.want) |rung, want| {
            try t.expectEqualStrings(want, root.waits.get(rung));
            try t.expectEqual(want.len == 0 and case.bad != rung, root.clean(rung));
        }
    }
    var needed: Needed = .{ .table = &table, .root = table.getPtrConst(.corpus).getPtr("alone").? };
    try t.expectEqualStrings("core", needed.next().?.name);
    try t.expectEqual(null, needed.next());
    try t.expectEqual(1, needed.unscored);
}
