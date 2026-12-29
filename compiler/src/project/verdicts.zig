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
const ids = @import("../rust/ids.zig");
const format_mod = @import("../rust/names/format.zig");
const Team = @import("../fast/team.zig").Team;
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
const mem = std.mem;
const debug = std.debug;
const fs = std.fs;
const heap = std.heap;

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
    at: ?At,
    own: ?*Own,
    team: Team,
    depth: check.Depth,
    pause: ?check.Pause,
    also: ?reuse.Also,
) !check.Report {
    if (own) |o| {
        if (o.edit) |edit| {
            debug.assert(also == null);
            if (at) |place| {
                const asked_keys = try plan.asked(a);
                const below = if (db.base) |b| b.crates.unkept.len else 0;
                const all = try keysBelow(a, plan, asked_keys, place, below, team);
                const bodies: Bodies = try .open(a, io, place, db, plan, asked_keys, all, false);
                var past: reuse.Past = .{ .key = bodies.place.key };
                const found = try check.editedWith(a, backing, db, roots, team, edit, depth, &past);
                o.past = past;
                o.place = bodies.place;
                return found;
            }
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
    const asked_keys = try plan.asked(a);
    const all = try keysWith(a, plan, asked_keys, place, team);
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
        if (!root.whole or root.crate.faults().len != 0) {
            root.known = false;
            continue;
        }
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
    var bodies: Bodies = try .open(a, io, place, db, plan, asked_keys, all, also != null or for (asked) |root| {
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
        asked_keys: []const session.Key,
        all: []const Key,
        asked: bool,
    ) !Bodies {
        var h = Blake3.init(.{});
        h.update("checked bodies 3");
        for (plan.units, plan.built) |unit, built| {
            if (built != null) {
                const root = plan.portableRoot(unit);
                h.update(mem.asBytes(&@as(u64, root.len)));
                h.update(root);
            }
        }
        // What a script printed is not here: `reuse.zig` compares what the crates are made of.
        for (asked_keys) |*key| h.update(key);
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
    @memset(out, @splat(0));
    for (plan.units, plan.built, all, out, 0..) |unit, built, *key, *to, i| {
        var h = Blake3.init(.{});
        h.update("crate with its text 2");
        h.update(key);
        if (built) |c| {
            if (!at.published(i)) {
                for (c.sources(), 0..) |_, buffer| {
                    const x = c.texts.getPtr(@fromBackingInt(@intCast(buffer))) orelse continue;
                    const file = if (c.options.printed) |p| try p.file(a, x.file) else x.file;
                    for ([_][]const u8{ file, x.bytes orelse return error.CrateFromImage }) |bytes| {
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

/// By unit: its expanded crate, the configuration that this was expanded with and all below it, without absolute
/// worktree paths. No compiler is named, so each store adds the digest of its own writer. `at.base` names the library.
pub fn keys(a: A, plan: *const session.Plan, at: At, team: Team) ![]const Key {
    return keysWith(a, plan, try plan.asked(a), at, team);
}

fn keysWith(a: A, plan: *const session.Plan, asked_keys: []const session.Key, at: At, team: Team) ![]const Key {
    return keysBelow(a, plan, asked_keys, at, std.math.maxInt(usize), team);
}

fn keysBelow(
    a: A,
    plan: *const session.Plan,
    asked_keys: []const session.Key,
    at: At,
    below: usize,
    team: Team,
) ![]const Key {
    const out = try a.alloc(Key, plan.units.len);
    @memset(out, @splat(0));
    const Hashing = struct {
        built: []const ?*const Crate,
        contents: []const ?Key,
        below: usize,
        out: []Key,

        fn one(s: @This(), _: usize, i: usize) void {
            if (s.built[i]) |c| {
                if (@backingInt(c.options.id) < s.below) {
                    s.out[i] = (if (i < s.contents.len) s.contents[i] else null) orelse content(c);
                }
            }
        }
    };
    team.each(
        out.len,
        Hashing{ .built = plan.built, .contents = at.contents, .below = below, .out = out },
        Hashing.one,
    );
    for (plan.units, plan.built, out, 0..) |unit, built, *key, i| {
        if (built) |c| if (@backingInt(c.options.id) >= below) continue;
        var h = Blake3.init(.{});
        h.update("crate 5");
        h.update(&at.base);
        if (built) |c| {
            h.update(&asked_keys[i]);
            c.options.hash(&h);
            // `cfg` and `cfg_attr` leave the same tokens whatever they decide. `plan.asked` leaves out what a script
            // printed, for the bodies that do not read it.
            std.hash.autoHashStrat(&h, c.unkeyed.cfg, .DeepRecursive);
            h.update(&.{ @intFromBool(c.quotes), @intFromBool(c.procedural) });
            const faults = c.faults();
            h.update(mem.asBytes(&@as(u64, faults.len)));
            for (faults) |f| {
                h.update(mem.asBytes(&[2]u32{ @backingInt(f.code), @intCast(f.text.len) }));
                h.update(f.text);
            }
            h.update(key);
        }
        // `plan.asked` has the order and the names of the dependencies, but not what is in their files.
        for (unit.dependencies) |dep| h.update(&out[dep.unit]);
        h.final(key);
    }
    return out;
}

/// The crate after all macros, without its comments and spaces.
pub fn content(c: *const Crate) Key {
    var h: Gathered = .{};
    h.put(&c.unseen_digest);
    const has_inputs = c.builtins.inputs.count() != 0;
    for (c.sources(), 0..) |source, buf_idx| {
        const t = source.tokens;
        h.put(mem.asBytes(&@as(u64, t.tags.len)));
        h.put(mem.sliceAsBytes(t.tags));
        for (0..t.text.len()) |i| {
            const symbol = t.text.at(i);
            if (symbol != .empty) {
                const text = c.symbols.get(symbol);
                h.put(mem.asBytes(&@as(u64, text.len)));
                h.put(text);
            }
            if (has_inputs) {
                if (c.builtins.inputs.get(.{
                    .buffer = @fromBackingInt(@intCast(buf_idx)),
                    .token = @intCast(i),
                })) |in| {
                    h.put(&.{1});
                    hashValue(&h, c, in);
                }
            }
        }
    }
    return h.end();
}

/// Hashes decoded builtin macro inputs (`format!`, `asm!`) whose evaluated strings live outside token text.
fn hashValue(h: *Gathered, c: *const Crate, v: anytype) void {
    const V = @TypeOf(v);
    if (V == ids.Symbol) {
        const text = c.symbols.get(v);
        h.put(mem.asBytes(&@as(u64, text.len)));
        h.put(text);
        return;
    }
    if (V == @FieldType(format_mod.Input, "bindings")) return;
    switch (@typeInfo(V)) {
        .pointer => |x| {
            if (x.child == u8) {
                h.put(mem.asBytes(&@as(u64, v.len)));
                h.put(v);
                return;
            }
            h.put(mem.asBytes(&@as(u64, v.len)));
            for (v) |one| hashValue(h, c, one);
        },
        .optional => {
            h.put(&.{@intFromBool(v != null)});
            if (v) |one| hashValue(h, c, one);
        },
        .@"struct" => |x| {
            if (x.layout == .@"packed") {
                const raw: x.backing_integer.? = @bitCast(v);
                h.put(mem.asBytes(&raw));
                return;
            }
            inline for (comptime std.meta.fieldNames(V)) |name| {
                if (comptime V == format_mod.Input and mem.eql(u8, name, "literal")) continue;
                hashValue(h, c, @field(v, name));
            }
        },
        .@"union" => {
            h.put(mem.asBytes(&@as(u32, @backingInt(std.meta.activeTag(v)))));
            switch (v) {
                inline else => |one| hashValue(h, c, one),
            }
        },
        .@"enum" => h.put(mem.asBytes(&@as(u64, @backingInt(v)))),
        .int => h.put(mem.asBytes(&v)),
        .bool => h.put(&.{@intFromBool(v)}),
        .void => {},
        else => @compileError("no verdict digest for " ++ @typeName(V)),
    }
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

const Unit = @import("../rust/package/mod.zig").Unit;

/// For tests: a build script, and the library that is unit 1 of a plan where the script is unit 0.
const script_unit: Unit = .{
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
const built_by_script: Unit = unit: {
    var unit = script_unit;
    unit.target = .{ .kind = .lib, .name = "dep", .path = "lib.rs" };
    unit.crate_name = "dep";
    unit.root = "dep";
    unit.build_script = 0;
    break :unit unit;
};

test "rust.reuse a script that prints something else still finds what the last check left" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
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
    const dep = built_by_script;
    var app = dep;
    app.crate_name = "app";
    app.root = "app";
    app.build_script = null;
    app.dependencies = &.{.{ .unit = 1, .extern_name = "dep" }};
    const units = [_]Unit{ script_unit, dep, app };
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
        errdefer debug.print("step {d}\n", .{n});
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
                if (c.column(d, .parent) != ids.Def.none) checked += 1;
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

test "rust.reuse a verdict counts only while the build script gives the crate the same" {
    const t = std.testing;
    const Directive = @import("../rust/host/directives.zig").Directive;
    const Fixture = struct {
        threadlocal var source: []const u8 = "";
        threadlocal var made: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            return if (mem.endsWith(u8, file, "made.rs")) made else source;
        }

        const Run = struct { key: Key, status: u8, known: bool };

        /// Checks the crate of `worktree` after its script printed `printed` and wrote `made`.
        fn run(a: A, at: At, worktree: []const u8, printed: []const Directive) !Run {
            const package: @FieldType(Unit, "package") = .{
                .dir = worktree,
                .workspace = worktree,
                .name = "dep",
                .version = "1.0.0",
            };
            var units = [_]Unit{ script_unit, built_by_script };
            for (&units) |*unit| unit.package = package;
            units[1].root = try fs.path.join(a, &.{ worktree, "lib.rs" });
            var plan = try session.Plan.init(a, &units, &.{1});
            plan.printed = .{ .dir = worktree, .as = "" };
            plan.scripts = &.{.{
                .digest = @splat(0),
                .out_dir = try fs.path.join(a, &.{ worktree, "out" }),
                .ordered = printed,
                .stdout = "",
                .stderr = "",
            }};
            var front = try session.Session.init(a, &.{});
            const root: check.Root = .{ .crate = (try plan.next(&front, read)).? };
            try t.expectEqual(null, try plan.next(&front, read));
            // An error of the expansion is in the key as it is, so it would hide what this test is about.
            for (root.crate.faults()) |f| debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
            try t.expectEqual(0, root.crate.faults().len);
            var db = try front.queries(1);
            const all = try keys(a, &plan, at, .{});
            var own: Own = .{};
            const found = try judge(a, t.allocator, t.io, &db, &.{root}, &plan, at, &own, .{}, .flow, null, null);
            return .{ .key = all[1], .status = found.status(), .known = own.past == null };
        }
    };
    const head = "#![no_core] " ++ @import("../rust/tests/programs.zig").items ++
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! concat {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! include {()=>{}}
        \\
    ;
    const copy = "#[lang=\"copy\"] pub trait Copy {} ";
    const Given = struct { printed: []const Directive, made: []const u8 = "" };
    var wrong: usize = 0;
    for ([_]struct { source: []const u8, right: Given, wrong: Given }{
        .{
            .source = copy ++ "#[cfg_attr(relaxed, allow(overflowing_literals))] pub fn f() -> u8 { 256 }",
            .right = .{ .printed = &.{.{ .cfg = "relaxed" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "strict" }} },
        },
        .{
            .source = copy ++ "#[cfg(strict)] pub fn f() -> u8 { true }",
            .right = .{ .printed = &.{.{ .cfg = "relaxed" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "strict" }} },
        },
        .{
            .source = copy ++ "#[cfg(level=\"2\")] pub fn f() -> u8 { true }",
            .right = .{ .printed = &.{.{ .cfg = "level=\"1\"" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "level=\"2\"" }} },
        },
        .{
            .source = "#[lang=\"drop\"] pub trait Drop { fn drop(&mut self); } " ++
                "#[lang=env!(\"ONE\")] pub trait One {} #[lang=env!(\"TWO\")] pub trait Two {} " ++
                "pub struct S; impl One for S {} " ++
                "pub fn f(x: S) -> (S, S) { (x, x) }",
            .right = .{ .printed = &.{
                .{ .env = .{ .name = "ONE", .value = "copy" } },
                .{ .env = .{ .name = "TWO", .value = "freeze" } },
            } },
            .wrong = .{ .printed = &.{
                .{ .env = .{ .name = "ONE", .value = "freeze" } },
                .{ .env = .{ .name = "TWO", .value = "copy" } },
            } },
        },
        .{
            .source = copy ++ "pub fn f() -> u8 { include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\")) }",
            .right = .{ .printed = &.{.{ .cfg = "same" }}, .made = "1" },
            .wrong = .{ .printed = &.{.{ .cfg = "same" }}, .made = "true" },
        },
        .{
            .source = copy ++ "pub fn f() -> u8 { include!(env!(\"MADE\")) }",
            .right = .{ .printed = &.{.{ .env = .{ .name = "MADE", .value = "/one/made.rs" } }}, .made = "1" },
            .wrong = .{ .printed = &.{.{ .env = .{ .name = "MADE", .value = "/two/made.rs" } }}, .made = "true" },
        },
    }) |case| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s}\n", .{case.source});
        const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
        Fixture.source = try mem.concat(a, u8, &.{ head, case.source });
        var first: ?Key = null;
        // Another worktree and an unchanged script find the verdict. The other output is judged each time it comes.
        for ([_]struct { []const u8, Given, u8, bool }{
            .{ "/tmp/wt-a", case.right, 0, false },
            .{ "/tmp/wt-a", case.right, 0, true },
            .{ "/tmp/wt-b", case.right, 0, true },
            .{ "/tmp/wt-b", case.wrong, 1, false },
            .{ "/tmp/wt-a", case.wrong, 1, false },
            .{ "/tmp/wt-b", case.right, 0, true },
        }, 0..) |step, n| {
            const worktree, const given, const status, const known = step;
            Fixture.made = given.made;
            const run = try Fixture.run(a, at, worktree, given.printed);
            const same = mem.eql(u8, &run.key, &(first orelse run.key));
            if (first == null) first = run.key;
            if (run.status == status and run.known == known and same == (status == 0)) continue;
            debug.print("{s}\nstep {d}: status {d}, known {}, the key of the first {}\n", .{
                case.source, n, run.status, run.known, same,
            });
            wrong += 1;
        }
    }
    try t.expectEqual(0, wrong);
}

test "rust.reuse two worktrees share checked-crates-1 and checked-bodies-1 while isolating CARGO_MANIFEST_DIR" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        threadlocal var source: []const u8 = "";

        fn read(_: A, _: []const u8) ![]const u8 {
            return source;
        }
    };
    const common = "#![no_core] " ++ @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! file {()=>{}}
        \\pub fn alpha() -> i32 { 1 }
        \\pub fn beta() -> i32 { 2 }
        \\pub fn where_from() -> &'static str { file!() }
    ;
    const edited = "#![no_core] " ++ @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! file {()=>{}}
        \\pub fn alpha() -> i32 { 1 }
        \\pub fn beta() -> i32 { 3 }
        \\pub fn where_from() -> &'static str { file!() }
    ;
    const with_dir = common ++ "\npub fn manifest() -> &'static str { env!(\"CARGO_MANIFEST_DIR\") }";
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(2) };

    const Run = struct {
        fn go(
            alloc: A,
            io: Io,
            store_at: At,
            worktree: []const u8,
            src: []const u8,
        ) !struct { checked: usize, place: Own.Place, key: Key } {
            const root_file = try fs.path.join(alloc, &.{ worktree, "src", "lib.rs" });
            const manifest_path = try fs.path.join(alloc, &.{ worktree, "Cargo.toml" });
            const units = [_]Unit{.{
                .package = .{ .dir = worktree, .workspace = worktree, .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = root_file,
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{
                    .{ .name = "CARGO_MANIFEST_DIR", .value = worktree },
                    .{ .name = "CARGO_MANIFEST_PATH", .value = manifest_path },
                },
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            }};
            var plan = try session.Plan.init(alloc, &units, &.{0});
            plan.printed = .{ .dir = worktree, .as = "" };
            State.source = src;
            var front = try session.Session.init(alloc, &.{});
            var roots: std.ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(alloc, .{ .crate = c });
            var db = try front.queries(1);
            const all_keys = try keys(alloc, &plan, store_at, .{});
            var own: Own = .{};
            const report = try judge(
                alloc,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                store_at,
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
                    if (c.column(d, .parent) != ids.Def.none) checked += 1;
                }
            }
            return .{ .checked = checked, .place = own.place.?, .key = all_keys[0] };
        }
    };

    // Identical crate across two worktrees: WT-A checks 3 bodies, WT-B hits checked-crates-1 (0 bodies).
    const wt_a = try Run.go(a, t.io, at, "/tmp/wt-a", common);
    const wt_b = try Run.go(a, t.io, at, "/tmp/wt-b", common);
    try t.expectEqual(3, wt_a.checked);
    try t.expectEqual(0, wt_b.checked);
    try t.expectEqual(wt_a.place, wt_b.place);
    try t.expectEqual(wt_a.key, wt_b.key);

    // A 1-line edit in WT-B misses checked-crates-1 and reuses untouched bodies via WT-A's checked-bodies-1.
    const wt_b_edit = try Run.go(a, t.io, at, "/tmp/wt-b", edited);
    try t.expectEqual(1, wt_b_edit.checked);
    try t.expectEqual(wt_a.place, wt_b_edit.place);
    try t.expect(!mem.eql(u8, &wt_a.key, &wt_b_edit.key));

    // Expanding env!("CARGO_MANIFEST_DIR") produces distinct keys across worktrees and re-checks only that body.
    const dir_a = try Run.go(a, t.io, at, "/tmp/wt-a", with_dir);
    const dir_b = try Run.go(a, t.io, at, "/tmp/wt-b", with_dir);
    try t.expectEqual(wt_a.place, dir_a.place);
    try t.expectEqual(dir_a.place, dir_b.place);
    try t.expect(!mem.eql(u8, &dir_a.key, &dir_b.key));
    try t.expectEqual(1, dir_b.checked);
}

test "rust.reuse verdict content distinguishes decoded format_args builtin inputs across worktrees" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const names = @import("../rust/names/crate.zig");
    const State = struct {
        fn read(_: A, _: []const u8) ![]const u8 {
            return
            \\#![no_core]
            \\#[rustc_builtin_macro(env)] macro_rules! env {()=>{}}
            \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
            \\pub fn msg() { let _ = render!(env!("CARGO_MANIFEST_DIR")); }
            ;
        }
    };
    var digests: [2]Key = undefined;
    for ([_][]const u8{ "/tmp/wt-a", "/tmp/wt-b" }, &digests) |wt, *out| {
        var symbols: names.Symbols = undefined;
        try symbols.init(a);
        const c = try names.build(a, .{
            .symbols = &symbols,
            .id = @fromBackingInt(0),
            .name = "demo",
            .file = try fs.path.join(a, &.{ wt, "src", "lib.rs" }),
            .printed = .{ .dir = wt, .as = "" },
            .read = State.read,
            .edition = .rust2024,
            .env = &.{.{ .key = "CARGO_MANIFEST_DIR", .value = wt }},
        });
        try t.expectEqual(1, c.builtins.inputs.count());
        out.* = content(&c);
    }
    try t.expect(!mem.eql(u8, &digests[0], &digests[1]));
}
