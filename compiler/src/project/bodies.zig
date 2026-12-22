//! The checked bodies and graphs of each crate below a program, in one file for each key of `verdicts.keys`, which any
//! program with that crate maps. The file is written whole beside the old one and put in its place, so a reader has the
//! old one or the new one, whoever dies. A file that is lost, damaged or of another key costs the check of its bodies.
const std = @import("std");
const session = @import("../rust/session.zig");
const portable = @import("../rust/types/portable.zig");
const checked = @import("../rust/body/stored.zig");
const flow = @import("../rust/flow/stored.zig");
const heap_image = @import("../store/heap_image.zig");
const publication = @import("../store/publication.zig");
const Def = @import("../rust/ids.zig").Def;
const Team = @import("../fast/team.zig").Team;
const Table = @import("../rust/types/cache.zig").Table;
const Topic = @import("../rust/types/cache.zig").Topic;
const Io = std.Io;
const A = std.mem.Allocator;
const Key = portable.Key;
const Blake3 = std.crypto.hash.Blake3;

pub const Bodies = struct {
    io: Io,
    dir: Io.Dir,
    db: *session.Database,
    /// The first crate that has a file. Those below are the library's.
    first: usize,
    /// By crate, of the whole program. Two crates with one key have none.
    keys: []const ?Key,
    maps: []?Io.File.MemoryMap,
    /// By crate, why its file was not used.
    refused: []?anyerror,

    /// Puts the files of the crates of `db` in their place. `keys` are those of the crates from `first` on, by
    /// their number, and `base` names the library. `a` lives as long as the database.
    pub fn open(a: A, io: Io, home: []const u8, db: *session.Database, first: usize, base: Key, own: []const ?Key, team: Team) !Bodies {
        const parent = try Io.Dir.openDirAbsolute(io, home, .{});
        defer parent.close(io);
        const n = db.crates.len;
        const keys = try a.alloc(?Key, n);
        @memset(keys, null);
        for (keys[0..first], 0..) |*to, i| to.* = digest(&.{ "library crate", &base, std.mem.asBytes(&@as(u64, i)) });
        for (keys[first..][0..own.len], own) |*to, key| to.* = key;
        var numbers: std.AutoHashMapUnmanaged(Key, u11) = .empty;
        for (keys, 0..) |key, i| {
            const slot = try numbers.getOrPut(a, key orelse continue);
            if (slot.found_existing) keys[slot.value_ptr.*] = null else slot.value_ptr.* = @intCast(i);
        }
        for (keys) |*key| if (key.*) |x| if (keys[numbers.get(x).?] == null) {
            key.* = null;
        };
        var it = numbers.iterator();
        while (it.next()) |x| if (keys[x.value_ptr.*] == null) {
            x.value_ptr.* = nobody;
        };
        const out: Bodies = .{ .io = io, .dir = try parent.createDirPathOpen(io, ".blaze/store/bodies-1", .{}), .db = db, .first = first, .keys = keys, .maps = try a.alloc(?Io.File.MemoryMap, n), .refused = try a.alloc(?anyerror, n) };
        @memset(out.maps, null);
        @memset(out.refused, null);
        const records = try a.alloc(?*portable.Record, n);
        @memset(records, null);
        const Opening = struct {
            b: *const Bodies,
            numbers: *const std.AutoHashMapUnmanaged(Key, u11),
            records: []?*portable.Record,
            a: A,
            fn one(s: @This(), _: usize, i: usize) void {
                s.records[i] = s.b.map(s.a, i, s.numbers) catch |err| none: {
                    s.b.refused[i] = err;
                    break :none null;
                };
            }
        };
        team.each(n, Opening{ .b = &out, .numbers = &numbers, .records = records, .a = a }, Opening.one);
        db.records = records;
        return out;
    }

    /// No question runs any more.
    pub fn close(b: *Bodies) void {
        b.db.records = &.{};
        for (b.maps) |*m| if (m.*) |*x| x.destroy(b.io);
        b.dir.close(b.io);
        b.* = undefined;
    }

    fn map(b: *const Bodies, a: A, i: usize, numbers: *const std.AutoHashMapUnmanaged(Key, u11)) !?*portable.Record {
        if (i < b.first) return null;
        const key = b.named(i) orelse return null;
        const file = b.dir.openFile(b.io, &name(key), .{}) catch |err| return if (err == error.FileNotFound) null else err;
        defer file.close(b.io);
        const size = std.math.cast(usize, try file.length(b.io)) orelse return error.TornRecord;
        if (size == 0) return error.TornRecord;
        var m = try file.createMemoryMap(b.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
        errdefer m.destroy(b.io);
        const record = try portable.Record.open(a, @alignCast(m.memory), key, b.db.types, b.db.symbols, numbers);
        b.maps[i] = m;
        return record;
    }

    /// The key of the file of crate `i`: everything that decides its bytes.
    fn named(b: *const Bodies, i: usize) ?Key {
        const key = b.keys[i] orelse return null;
        return digest(&.{ "bodies 1", heap_image.layout_rules, &key, &.{@intFromBool(b.db.obligations)} });
    }

    pub const Kept = struct { files: usize = 0, bytes: usize = 0 };
    /// Writes the files of the crates about which this program found out more than they have. No question runs meanwhile.
    pub fn keep(b: *const Bodies, backing: A, team: Team) !Kept {
        const Writing = struct {
            b: *const Bodies,
            backing: A,
            sizes: []usize,
            errors: []?anyerror,
            fn one(s: @This(), _: usize, i: usize) void {
                s.sizes[i] = s.b.write(s.backing, i) catch |err| {
                    s.errors[i] = err;
                    return;
                };
            }
        };
        const n = b.keys.len;
        const sizes = try backing.alloc(usize, n);
        defer backing.free(sizes);
        @memset(sizes, 0);
        const errors = try backing.alloc(?anyerror, n);
        defer backing.free(errors);
        @memset(errors, null);
        team.each(n, Writing{ .b = b, .backing = backing, .sizes = sizes, .errors = errors }, Writing.one);
        var out: Kept = .{};
        for (sizes, errors) |size, err| {
            if (err) |e| return e;
            out.files += @intFromBool(size != 0);
            out.bytes += size;
        }
        return out;
    }

    fn write(b: *const Bodies, backing: A, i: usize) !usize {
        if (i < b.first) return 0;
        const key = b.named(i) orelse return 0;
        const db = b.db;
        const count = db.crates[i].rows.len;
        const old = db.records[i];
        const fresh = for (0..count) |j| {
            const at = db.position(try .init(@fromBackingInt(@as(u32, @intCast(i))), @intCast(j)));
            if (kept(at, db)) |x| if (x.fresh()) break true;
        } else false;
        if (!fresh) return 0;
        var arena = std.heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        var scratch = std.heap.ArenaAllocator.init(backing);
        defer scratch.deinit();
        const s = scratch.allocator();
        var w: portable.Writer = .{ .a = arena.allocator(), .ts = db.types, .text = db.symbols };
        for (0..count) |j| {
            defer _ = scratch.reset(.{ .retain_with_limit = 1 << 20 });
            const item: u32 = @intCast(j);
            const found = kept(db.position(try .init(@fromBackingInt(@as(u32, @intCast(i))), item)), db) orelse All{};
            if (found.checked orelse if (old) |r| try checked.Checked.Kept.read(r, s, item) else null) |x| try whole(&w, x.write(&w, s, item));
            for ([_]?flow.Family{ found.graph, found.graph_in_const }, [_]bool{ false, true }) |f, in_const|
                if (f orelse if (old) |r| try flow.Family.read(r, s, item, in_const) else null) |x| try whole(&w, x.write(&w, s, item, in_const));
        }
        const keys = try arena.allocator().alloc(Key, b.keys.len);
        for (keys, b.keys) |*to, k| to.* = k orelse @splat(0);
        for (w.crates.items) |c| if (b.keys[c] == null) return 0;
        const bytes = try w.finish(key, keys);
        try publication.write(b.io, b.dir, &name(key), &.{bytes}, .{ .kind = .private });
        return bytes.len;
    }

    /// What names a function that the compiler made has no name for another program.
    fn whole(w: *portable.Writer, result: anyerror!void) !void {
        result catch |err| {
            if (err != error.GapMadeItem) return err;
            w.failed = null;
        };
    }
};

/// The number of no crate, so that a record which names it is refused.
const nobody = @backingInt(@import("../rust/ids.zig").Crate.made);

const All = struct {
    checked: ?checked.Checked.Kept = null,
    graph: ?flow.Family = null,
    graph_in_const: ?flow.Family = null,

    /// Whether this program made any of it.
    fn fresh(x: All) bool {
        if (x.checked) |k| if (k.from == null) return true;
        for ([_]?flow.Family{ x.graph, x.graph_in_const }) |f| if (f) |y| if (y.body.from == null) return true;
        return false;
    }
};

/// The answers that nothing was refused for. `at` is the place of the item in `db`.
fn kept(at: usize, db: *const session.Database) ?All {
    var out: All = .{};
    inline for (.{ .checked, .graph, .graphInConst }, .{ "checked", "graph", "graph_in_const" }) |topic, field| {
        const answer = db.memo.clean(topic, at * Table.width + @backingInt(@as(Topic, topic)));
        if (answer) |x| if (topic == .checked) switch (@as(*const checked.Checked, @ptrCast(@alignCast(x.body))).*) {
            .body => |b| out.checked = b,
            .fault, .refused => {},
        } else switch (@as(*const flow.Graph, @ptrCast(@alignCast(x.body))).*) {
            .family => |f| @field(out, field) = f,
            .fault, .refused => {},
        };
    }
    return if (out.checked == null and out.graph == null and out.graph_in_const == null) null else out;
}

fn digest(parts: []const []const u8) Key {
    var h = Blake3.init(.{});
    for (parts) |x| {
        h.update(std.mem.asBytes(&@as(u64, x.len)));
        h.update(x);
    }
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn name(key: Key) [32]u8 {
    return std.fmt.bytesToHex(key[0..16].*, .lower);
}

test "rust.portable a file on disk gives the bodies back, and a flipped byte costs only the check" {
    const t = std.testing;
    const Program = @import("../rust/tests/portable.zig").Program;
    const filler = @import("../rust/tests/portable.zig").filler;
    const plain = @import("../rust/tests/portable.zig").plain;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Once = struct { bytes: []const u8, made: u32, wrote: Bodies.Kept, refused: bool, name: [32]u8 };
    const once = struct {
        fn run(x: A, at: []const u8, before: ?[]const u8) !Once {
            const p: *Program = try .init(x, before, plain);
            const own = try x.alloc(?Key, p.keys.len - 1);
            for (own, p.keys[1..]) |*to, k| to.* = k;
            var b: Bodies = try .open(x, t.io, at, &p.db, 1, @splat(9), own, .{});
            defer b.close();
            const i = @backingInt(p.middle.options.id);
            const bytes = try p.file(x);
            const made = p.db.memo.bodies.load(.monotonic);
            return .{ .bytes = bytes, .made = made, .wrote = try b.keep(t.allocator, .{}), .refused = b.refused[i] != null, .name = name(b.named(i).?) };
        }
    }.run;
    const first = try once(a, home, null);
    try t.expect(first.made != 0 and first.wrote.files == 1);
    // Another program, where the crate has another number.
    const again = try once(a, home, filler);
    try t.expectEqualSlices(u8, first.bytes, again.bytes);
    try t.expectEqual(0, again.made);
    try t.expectEqual(0, again.wrote.files);

    const dir = try tmp.dir.openDir(t.io, ".blaze/store/bodies-1", .{});
    defer dir.close(t.io);
    const sound = try dir.readFileAlloc(t.io, &first.name, a, .unlimited);
    var tables: usize = 0;
    var inside: usize = 0;
    for (0..24) |n| {
        const torn = try a.dupe(u8, sound);
        const at = n * (sound.len - 1) / 23;
        torn[at] ^= 0x10;
        try dir.writeFile(t.io, .{ .sub_path = &first.name, .data = torn });
        errdefer std.debug.print("byte {d} of {d}\n", .{ at, sound.len });
        const got = try once(a, home, filler);
        try t.expectEqualSlices(u8, first.bytes, got.bytes);
        // Whoever finds the damage makes what it hit, and writes the file whole again.
        try t.expect(got.made != 0 and got.wrote.files == 1);
        try t.expect(got.refused or got.made < first.made);
        if (got.refused) tables += 1 else inside += 1;
        const healed = try once(a, home, null);
        try t.expectEqual(0, healed.made);
        try t.expectEqualSlices(u8, first.bytes, healed.bytes);
    }
    try t.expect(tables != 0 and inside != 0);
    // A file that ends early, as after a writer that died without the rename.
    for ([_]usize{ 0, 7, sound.len / 2, sound.len - 1 }) |len| {
        try dir.writeFile(t.io, .{ .sub_path = &first.name, .data = sound[0..len] });
        const got = try once(a, home, null);
        try t.expect(got.refused);
        try t.expectEqualSlices(u8, first.bytes, got.bytes);
    }
}
