//! Which crates this compiler already checked without a fault, so that `blaze check` and `blaze build` check only what
//! changed. One file of fixed size below the store. Losing a row costs one check of one crate: a row that was
//! overwritten, half written or damaged equals no key.
const std = @import("std");
const session = @import("../rust/session.zig");
const check = @import("../rust/check.zig");
const reuse = @import("../rust/reuse.zig");
const publication = @import("../store/publication.zig");
const sources = @import("sources");
const Crate = @import("../rust/names/crate.zig").Crate;
const Team = @import("../fast/team.zig").Team;
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

pub const Key = [32]u8;
/// All zero, as in a new file, equals no key.
const Bucket = [4]Key;
const buckets = 1 << 15;

pub const Verdicts = struct {
    io: Io,
    file: Io.File,

    pub fn open(io: Io, home: []const u8) !Verdicts {
        const parent = try Io.Dir.openDirAbsolute(io, home, .{});
        defer parent.close(io);
        const store = try parent.createDirPathOpen(io, ".blaze/store", .{});
        defer store.close(io);
        return .{ .io = io, .file = try store.createFile(io, "checked-crates-1", .{ .read = true, .truncate = false }) };
    }

    pub fn close(v: Verdicts) void {
        v.file.close(v.io);
    }

    fn place(key: Key) u64 {
        return (std.mem.readInt(u32, key[0..4], .little) % buckets) * @as(u64, @sizeOf(Bucket));
    }

    fn read(v: Verdicts, key: Key) !Bucket {
        var bucket: Bucket = @splat(@splat(0));
        _ = try v.file.readPositionalAll(v.io, std.mem.asBytes(&bucket), place(key));
        return bucket;
    }

    pub fn has(v: Verdicts, key: Key) !bool {
        for (try v.read(key)) |row| if (std.mem.eql(u8, &row, &key)) return true;
        return false;
    }

    /// Takes a free row of the bucket, or else one that the key picks.
    pub fn put(v: Verdicts, key: Key) !void {
        const bucket = try v.read(key);
        var at: usize = key[4] % bucket.len;
        for (bucket, 0..) |row, i| {
            if (std.mem.eql(u8, &row, &key)) return;
            if (std.mem.allEqual(u8, &row, 0)) at = i;
        }
        try v.file.writePositionalAll(v.io, &key, place(key) + at * @sizeOf(Key));
    }
};

/// Where the verdicts lie, and the key of the library that the crates were checked on.
/// `contents` has, by unit, that of the crates which come from an image: hashing a crate costs as much as reading it.
pub const At = struct { home: []const u8, base: Key, contents: []const ?Key = &.{} };

/// Checks what no earlier run found right on the same library. `roots` are all built crates of `plan`, in its order.
/// Without `at` nothing is stored.
pub fn judge(a: A, backing: A, io: Io, db: *session.Database, roots: []const check.Root, plan: *const session.Plan, plan_keys: []const session.Key, at: ?At, team: Team) !check.Report {
    const place = at orelse return check.program(a, backing, db, roots, team, null);
    const stored = try Verdicts.open(io, place.home);
    defer stored.close();
    const all = try keys(a, plan, plan_keys, place, team);
    const asked = try a.dupe(check.Root, roots);
    const mine = try a.alloc(Key, roots.len);
    var n: usize = 0;
    for (plan.built, all) |crate, key| if (crate != null) {
        mine[n] = key;
        asked[n].known = try stored.has(key);
        n += 1;
    };
    var bodies: Bodies = try .open(a, io, place, db, plan, plan_keys, all, for (asked) |root| {
        if (!root.known) break true;
    } else false);
    const found = try check.program(a, backing, db, asked, team, if (bodies.past) |*past| past else null);
    for (mine, asked, found.clean) |key, root, clean| if (clean and !root.known) try stored.put(key);
    try bodies.keep(io);
    return found;
}

/// What the last check of this program left about each body, in one file for each program. Programs share a fixed number
/// of files, so they need no cleaning, and one that finds another's starts from nothing.
const Bodies = struct {
    path: []const u8 = "",
    past: ?reuse.Past = null,

    const slots = 1 << 10;

    fn open(a: A, io: Io, at: At, db: *const session.Database, plan: *const session.Plan, plan_keys: []const session.Key, all: []const Key, asked: bool) !Bodies {
        if (!asked) return .{};
        var h = Blake3.init(.{});
        h.update("checked bodies 1");
        for (plan.units, plan.built) |unit, built| if (built != null) {
            h.update(std.mem.asBytes(&@as(u64, unit.root.len)));
            h.update(unit.root);
        };
        for (plan_keys) |*key| h.update(key);
        var name: Key = undefined;
        h.final(&name);
        // What is below the program's own crates is one with this check, and those are told apart piece by piece.
        h = .init(.{});
        h.update(&name);
        h.update(&sources.verdicts);
        h.update(&at.base);
        const below = if (db.base) |b| b.crates.len else 0;
        h.update(std.mem.asBytes(&@as(u64, below)));
        for (plan.built, all) |built, *key| if (built) |c| if (@backingInt(c.options.id) < below) h.update(key);
        var key: Key = undefined;
        h.final(&key);
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/checked-bodies-1/{x:0>3}", .{ at.home, std.mem.readInt(u16, name[0..2], .little) % slots });
        const bytes: []align(16) const u8 = Io.Dir.cwd().readFileAllocOptions(io, path, a, .limited(1 << 30), .@"16", null) catch |err| switch (err) {
            error.FileNotFound => &.{},
            else => return err,
        };
        return .{ .path = path, .past = .{ .key = key, .bytes = bytes } };
    }

    fn keep(b: *const Bodies, io: Io) !void {
        const past = b.past orelse return;
        try publication.write(io, Io.Dir.cwd(), b.path, &.{past.left orelse return}, .{ .kind = .private, .make_path = true });
    }
};

/// By unit: everything that decides whether its crate is right. `plan_keys` are `plan.keys`, `at.base` names
/// the library. The checker is named here: it is more than what the library is made with.
pub fn keys(a: A, plan: *const session.Plan, plan_keys: []const session.Key, at: At, team: Team) ![]const Key {
    const out = try a.alloc(Key, plan.units.len);
    const Hashing = struct {
        built: []const ?*const Crate,
        contents: []const ?Key,
        out: []Key,
        fn one(s: @This(), _: usize, i: usize) void {
            if (s.built[i]) |c| s.out[i] = (if (i < s.contents.len) s.contents[i] else null) orelse content(c);
        }
    };
    team.each(out.len, Hashing{ .built = plan.built, .contents = at.contents, .out = out }, Hashing.one);
    for (plan.units, plan.built, out, 0..) |unit, built, *key, i| {
        var h = Blake3.init(.{});
        h.update("checked crate 2");
        h.update(&sources.verdicts);
        h.update(&at.base);
        if (built != null) {
            h.update(&plan_keys[i]);
            h.update(key);
        }
        // `plan.keys` has the order and the names of the dependencies, but not what is in their files.
        for (unit.dependencies) |dep| h.update(&out[dep.unit]);
        h.final(key);
    }
    return out;
}

/// The crate after all macros, without its comments and spaces.
pub fn content(c: *const Crate) Key {
    var h = Blake3.init(.{});
    h.update(&c.included);
    for (c.sources()) |source| {
        const t = source.tokens;
        h.update(std.mem.asBytes(&@as(u64, t.tags.len)));
        h.update(std.mem.sliceAsBytes(t.tags));
        for (0..t.text.len()) |i| {
            const symbol = t.text.at(i);
            if (symbol == .empty) continue;
            const text = c.symbols.get(symbol);
            h.update(std.mem.asBytes(&@as(u64, text.len)));
            h.update(text);
        }
    }
    var out: Key = undefined;
    h.final(&out);
    return out;
}

test "rust.check a stored verdict is found again, and a damaged one is not" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(home);
    var held: [6]Key = undefined;
    // One bucket holds four of them.
    for (&held, 0..) |*key, i| key.* = @as([4]u8, .{ 7, 0, 0, 0 }) ++ @as([28]u8, @splat(@intCast(i + 1)));
    {
        const v = try Verdicts.open(t.io, home);
        defer v.close();
        for (held[0..4]) |key| {
            try t.expect(!try v.has(key));
            try v.put(key);
            try v.put(key);
        }
    }
    const v = try Verdicts.open(t.io, home);
    defer v.close();
    for (held[0..4]) |key| try t.expect(try v.has(key));
    for (held[4..]) |key| {
        try v.put(key);
        try t.expect(try v.has(key));
    }
    // Every length of a write that stopped early.
    for (0..32) |n| {
        var key: Key = @splat(9);
        key[8] = @intCast(n);
        try v.file.writePositionalAll(t.io, key[0..n], Verdicts.place(key));
        try v.file.writePositionalAll(t.io, &[_]u8{0}, Verdicts.place(key) + n);
        try t.expect(!try v.has(key));
    }
}
