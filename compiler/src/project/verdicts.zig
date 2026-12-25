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
const mem = std.mem;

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
        return .{
            .io = io,
            .file = try store.createFile(io, "checked-crates-1", .{ .read = true, .truncate = false }),
        };
    }

    pub fn close(v: Verdicts) void {
        v.file.close(v.io);
    }

    fn place(key: Key) u64 {
        return (mem.readInt(u32, key[0..4], .little) % buckets) * @as(u64, @sizeOf(Bucket));
    }

    fn read(v: Verdicts, key: Key) !Bucket {
        var bucket: Bucket = @splat(@splat(0));
        _ = try v.file.readPositionalAll(v.io, mem.asBytes(&bucket), place(key));
        return bucket;
    }

    pub fn has(v: Verdicts, key: Key) !bool {
        for (try v.read(key)) |row| if (mem.eql(u8, &row, &key)) return true;
        return false;
    }

    /// Takes a free row of the bucket, or else one that the key picks.
    pub fn put(v: Verdicts, key: Key) !void {
        const bucket = try v.read(key);
        var at: usize = key[4] % bucket.len;
        for (bucket, 0..) |row, i| {
            if (mem.eql(u8, &row, &key)) return;
            if (mem.allEqual(u8, &row, 0)) at = i;
        }
        try v.file.writePositionalAll(v.io, &key, place(key) + at * @sizeOf(Key));
    }
};

/// Where the verdicts lie, and the key of the library that the crates were checked on.
/// `contents` has, by unit, that of the crates which come from an image: hashing a crate costs as much as reading it.
pub const At = struct {
    home: []const u8,
    base: Key,
    contents: []const ?Key = &.{},

    fn published(at: At, unit: usize) bool {
        return unit < at.contents.len and at.contents[unit] != null;
    }
};

/// Between a check and the image of its crates.
pub const Own = struct {
    /// What differs from the image that the crates are from. They hold the old bodies too, so no key can stand for
    /// them.
    edit: ?reuse.Edit = null,
    /// Of a check that had no image.
    past: ?reuse.Past = null,
    /// The program, and all that decides about an answer and is not in its own crates.
    place: ?Place = null,

    pub const Place = struct { name: Key, key: Key };
};

/// Checks what no earlier run found right on the same library. `roots` are all built crates of `plan`, in its order.
/// Without `at` nothing is stored. `also` runs at the end of the check, whether or not there was anything to check.
pub fn judge(
    a: A,
    backing: A,
    io: Io,
    db: *session.Database,
    roots: []const check.Root,
    plan: *const session.Plan,
    plan_keys: []const session.Key,
    at: ?At,
    own: ?*Own,
    team: Team,
    depth: check.Depth,
    pause: ?check.Pause,
    also: ?reuse.Also,
) !check.Report {
    if (own) |o| {
        if (o.edit) |edit| {
            std.debug.assert(also == null);
            return check.edited(a, backing, db, roots, team, edit, depth);
        }
    }
    const place = at orelse {
        const found = try check.program(a, backing, db, roots, team, null, depth, pause);
        if (also) |x| try x.run(x.of, db, null);
        return found;
    };
    const stored = try Verdicts.open(io, place.home);
    defer stored.close();
    const all = try keys(a, plan, plan_keys, place, team);
    const asked = try a.dupe(check.Root, roots);
    const units = try a.alloc(usize, roots.len);
    var n: usize = 0;
    for (plan.built, 0..) |crate, i| {
        if (crate != null) {
            units[n] = i;
            n += 1;
        }
    }
    var texts: ?[]const Key = null;
    for (asked, units) |*root, i| {
        root.known = try stored.has(checkedKey(all[i])) or (try stored.has(placedKey(all[i])) and known: {
            if (texts == null) texts = try exact(a, plan, all, place);
            break :known try stored.has(checkedKey(texts.?[i]));
        });
    }
    if (also) |extra| {
        if (extra.exact) |out| {
            if (texts == null) texts = try exact(a, plan, all, place);
            out.* = texts.?;
        }
    }
    var bodies: Bodies = try .open(a, io, place, db, plan, all, also != null or for (asked) |root| {
        if (!root.known) break true;
    } else false);
    if (bodies.past) |*past| {
        past.also = also;
        // A program image needs the reads of every body above its base.
        // A whole-crate verdict cannot supply them. Reuse by body instead.
        if (own != null) {
            if (db.base) |base| {
                for (asked) |*root| {
                    if (@backingInt(root.crate.options.id) >= base.crates.unkept.len) root.known = false;
                }
            }
        }
    }
    const found = try check.program(a, backing, db, asked, team, if (bodies.past) |*past| past else null, depth, pause);
    const by_place = try placed(a, plan, place);
    for (units, asked, found.clean) |i, root, clean| {
        if (clean and !root.known) {
            if (by_place[i]) {
                if (texts == null) texts = try exact(a, plan, all, place);
                try stored.put(placedKey(all[i]));
            }
            try stored.put(checkedKey(if (by_place[i]) texts.?[i] else all[i]));
        }
    }
    try bodies.keep(io);
    if (own) |o| {
        o.past = bodies.past;
        o.place = bodies.place;
    }
    return found;
}

/// What the last check of this program left about each body, in one file for each program. Programs share a fixed
/// number of files, so they need no cleaning, and one that finds another's starts from nothing.
const Bodies = struct {
    path: []const u8 = "",
    place: Own.Place,
    past: ?reuse.Past = null,

    const slots = 1 << 10;

    fn open(
        a: A,
        io: Io,
        at: At,
        db: *const session.Database,
        plan: *const session.Plan,
        all: []const Key,
        asked: bool,
    ) !Bodies {
        var h = Blake3.init(.{});
        h.update("checked bodies 2");
        for (plan.units, plan.built) |unit, built| {
            if (built != null) {
                h.update(mem.asBytes(&@as(u64, unit.root.len)));
                h.update(unit.root);
            }
        }
        // What a script printed is not here: `reuse.zig` compares what the crates are made of.
        for (try plan.asked(a)) |*key| h.update(key);
        var name: Key = undefined;
        h.final(&name);
        // What is below the program's own crates is one with this check, and those are told apart piece by piece.
        h = .init(.{});
        h.update(&name);
        h.update(&sources.verdicts);
        h.update(&at.base);
        const below = if (db.base) |b| b.crates.unkept.len else 0;
        h.update(mem.asBytes(&@as(u64, below)));
        for (plan.built, all) |built, *key| if (built) |c| if (@backingInt(c.options.id) < below) h.update(key);
        var key: Key = undefined;
        h.final(&key);
        if (!asked) return .{ .place = .{ .name = name, .key = key } };
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/checked-bodies-1/{x:0>3}", .{
            at.home,
            mem.readInt(u16, name[0..2], .little) % slots,
        });
        const bytes: []align(16) const u8 = try publication.read(io, Io.Dir.cwd(), path, a, .@"16") orelse &.{};
        return .{ .path = path, .place = .{ .name = name, .key = key }, .past = .{ .key = key, .bytes = bytes } };
    }

    fn keep(b: *const Bodies, io: Io) !void {
        const past = b.past orelse return;
        try publication.write(io, Io.Dir.cwd(), b.path, &.{past.left orelse return}, .{
            .kind = .private,
            .make_path = true,
        });
    }
};

/// By unit, whether an answer about it can follow from where a token stands, which `keys` do not say: somebody asked
/// for a line of its text, or of one below it. The text of a published package never changes, so its lines do not
/// either.
fn placed(a: A, plan: *const session.Plan, at: At) ![]const bool {
    const out = try a.alloc(bool, plan.units.len);
    for (plan.units, plan.built, out, 0..) |unit, built, *yes, i| {
        yes.* = for (unit.dependencies) |dep| {
            if (out[dep.unit]) break true;
        } else false;
        if (at.published(i)) continue;
        const crate = built orelse continue;
        var texts = crate.texts.iterator();
        while (texts.next()) |x| {
            if (x.value_ptr.placed != null and crate.placed(x.key_ptr.*)) {
                yes.* = true;
            }
        }
    }
    return out;
}

/// `all` with the texts of what is not published, so with every line and column.
fn exact(a: A, plan: *const session.Plan, all: []const Key, at: At) ![]const Key {
    const out = try a.alloc(Key, plan.units.len);
    for (plan.units, plan.built, all, out, 0..) |unit, built, *key, *to, i| {
        var h = Blake3.init(.{});
        h.update("crate with its text 1");
        h.update(key);
        if (built) |c| {
            if (!at.published(i)) {
                for (c.sources(), 0..) |_, buffer| {
                    const x = c.texts.getPtr(@fromBackingInt(@intCast(buffer))) orelse continue;
                    for ([_][]const u8{ x.file, x.bytes orelse return error.CrateFromImage }) |bytes| {
                        h.update(mem.asBytes(&@as(u64, bytes.len)));
                        h.update(bytes);
                    }
                }
            }
        }
        for (unit.dependencies) |dep| h.update(&out[dep.unit]);
        h.final(to);
    }
    return out;
}

/// Says that the verdict on this crate is under the key of `exact`.
fn placedKey(key: Key) Key {
    return verdictKey("checked by place 1", key);
}

/// `keys` name what is checked, and this who checked it: that is more than what the library is made with.
pub fn checkedKey(key: Key) Key {
    return verdictKey("checked crate 3", key);
}

fn verdictKey(domain: []const u8, key: Key) Key {
    var h = Blake3.init(.{});
    h.update(domain);
    h.update(&sources.verdicts);
    h.update(&key);
    var out: Key = undefined;
    h.final(&out);
    return out;
}

/// By unit: its crate and all below it. No compiler is named, so each store adds the digest of its own writer.
/// `plan_keys` are `plan.keys`, `at.base` names the library.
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
        h.update("crate 3");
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
    var h: Gathered = .{};
    h.put(&c.included);
    for (c.sources()) |source| {
        const t = source.tokens;
        h.put(mem.asBytes(&@as(u64, t.tags.len)));
        h.put(mem.sliceAsBytes(t.tags));
        for (0..t.text.len()) |i| {
            const symbol = t.text.at(i);
            if (symbol == .empty) continue;
            const text = c.symbols.get(symbol);
            h.put(mem.asBytes(&@as(u64, text.len)));
            h.put(text);
        }
    }
    return h.end();
}

/// Blake3 takes many bytes at once far faster than the same ones word by word.
const Gathered = struct {
    h: Blake3 = .init(.{}),
    held: [1 << 14]u8 = undefined,
    len: usize = 0,

    fn put(g: *Gathered, bytes: []const u8) void {
        if (bytes.len > g.held.len - g.len) {
            g.h.update(g.held[0..g.len]);
            g.len = 0;
            if (bytes.len > g.held.len) return g.h.update(bytes);
        }
        @memcpy(g.held[g.len..][0..bytes.len], bytes);
        g.len += bytes.len;
    }

    fn end(g: *Gathered) Key {
        g.h.update(g.held[0..g.len]);
        var out: Key = undefined;
        g.h.final(&out);
        return out;
    }
};

test "rust.check gathered bytes have the digest of the whole" {
    const t = std.testing;
    const all = try t.allocator.alloc(u8, 100_000);
    defer t.allocator.free(all);
    for (all, 0..) |*b, i| b.* = @truncate(i *% 31);
    var g: Gathered = .{};
    var at: usize = 0;
    for ([_]usize{ 0, 1, 16_383, 1, 16_384, 0, 40_000, 7, 20_000 }) |n| {
        g.put(all[at..][0..n]);
        at += n;
    }
    g.put(all[at..]);
    var want: Key = undefined;
    Blake3.hash(all, &want, .{});
    try t.expectEqual(want, g.end());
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

test "rust.reuse a script that prints something else still finds what the last check left" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Unit = @import("../rust/package/mod.zig").Unit;
    const Fixture = struct {
        const below = "#![no_core] " ++ @import("../rust/tests/programs.zig").items ++
            \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
            \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
            \\pub fn hash() -> &'static str { env!("HASH") } pub fn uses() -> &'static str { hash() } pub fn apart() -> i32 { 1 }
        ;

        fn read(_: A, file: []const u8) ![]const u8 {
            return if (mem.eql(u8, file, "app")) "pub fn above() -> &'static str { dep::uses() }" else below;
        }
    };
    const script: Unit = .{
        .package = .{ .dir = "dep", .name = "dep", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .crate_name = "build",
        .root = "build",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    };
    var dep = script;
    dep.target = .{ .kind = .lib, .name = "dep", .path = "lib.rs" };
    dep.crate_name = "dep";
    dep.root = "dep";
    dep.build_script = 0;
    var app = dep;
    app.crate_name = "app";
    app.root = "app";
    app.build_script = null;
    app.dependencies = &.{.{ .unit = 1, .extern_name = "dep" }};
    const units = [_]Unit{ script, dep, app };
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
    var last: ?struct { keys: []const session.Key, place: Own.Place } = null;
    // How many bodies are checked after the script printed this. None the second time: each crate has its verdict.
    for ([_]struct { []const u8, usize }{
        .{ "one", 4 },
        .{ "one", 0 },
        .{ "two", 1 },
        .{ "three", 1 },
        .{ "one", 0 },
    }, 0..) |case, n| {
        errdefer std.debug.print("step {d}\n", .{n});
        var plan = try session.Plan.init(a, &units, &.{2});
        var digest: Key = undefined;
        Blake3.hash(case[0], &digest, .{});
        plan.scripts = &.{.{
            .digest = digest,
            .out_dir = "/out",
            .ordered = &.{.{ .env = .{ .name = "HASH", .value = case[0] } }},
            .stdout = "",
            .stderr = "",
        }};
        var front = try session.Session.init(a, &.{});
        var roots: std.ArrayList(check.Root) = .empty;
        while (try plan.next(&front, Fixture.read)) |c| try roots.append(a, .{ .crate = c });
        var db = try front.queries(1);
        const plan_keys = try plan.keys(a);
        var own: Own = .{};
        const report = try judge(
            a,
            t.allocator,
            t.io,
            &db,
            roots.items,
            &plan,
            plan_keys,
            at,
            &own,
            .{},
            .flow,
            null,
            null,
        );
        try t.expectEqual(0, report.status());
        var checked: usize = 0;
        if (own.past) |past| {
            for (past.bodies) |d| {
                const c = db.crates.unkept[d.crate];
                if (c.column(d, .parent) != @import("../rust/ids.zig").Def.none) checked += 1;
            }
        }
        try t.expectEqual(case[1], checked);
        if (last) |l| {
            try t.expectEqual(mem.eql(u8, case[0], "one") and n == 1, std.meta.eql(l.keys[1], plan_keys[1]));
            try t.expectEqual(l.place, own.place.?);
        }
        last = .{ .keys = plan_keys, .place = own.place.? };
    }
}
