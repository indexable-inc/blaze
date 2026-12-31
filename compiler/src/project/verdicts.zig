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
const fmt = std.fmt;
const heap = std.heap;
const ArrayList = std.ArrayList;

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
    /// Per-leaf-crate identity digest indexed by `crate_id - place.?.shared.?.end`, isolating each leaf target's
    /// `instances-1` key from unrelated sibling targets when `place.?.shared != null`.
    shared_targets: []const Key = &.{},

    pub const Shared = struct {
        /// Exclusive upper crate index (`below .. end`) of the shared library prefix.
        end: usize,
        name: Key,
        key: Key,
    };

    pub const Place = struct {
        name: Key,
        key: Key,
        shared: ?Shared = null,
    };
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
            std.debug.assert(also == null);
            if (at) |place| {
                const asked_keys = try plan.asked(a);
                const below = if (db.base) |b| b.crates.unkept.len else 0;
                const all = try keysBelow(a, plan, asked_keys, place, below, team);
                const bodies: Bodies = try .open(a, io, place, db, plan, asked_keys, all, false);
                var past: reuse.Past = .{ .key = bodies.place.key };
                const found = try check.editedWith(a, backing, db, roots, team, edit, depth, &past);
                o.past = past;
                o.place = bodies.place;
                o.shared_targets = bodies.shared_targets;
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
        o.shared_targets = bodies.shared_targets;
    }
    return found;
}

/// What the last check of this program left about each body, in one file for each program. Programs share a fixed
/// number of files, so they need no cleaning, and one that finds another's starts from nothing.
const Bodies = struct {
    path: []const u8 = "",
    shared_path: []const u8 = "",
    place: Own.Place,
    shared_targets: []const Key = &.{},
    past: ?reuse.Past = null,

    const slots = 1 << 10;

    fn leafTargetKeys(
        a: A,
        db: *const session.Database,
        plan: *const session.Plan,
        asked_keys: []const session.Key,
        end: usize,
    ) A.Error![]const Key {
        const total = db.crates.unkept.len;
        const targets = try a.alloc(Key, total - end);
        @memset(targets, @splat(0));
        for (plan.built, 0..) |built, ui| {
            const c = built orelse continue;
            const cid = @backingInt(c.options.id);
            if (cid < end or cid >= total) continue;
            if (db.crates.unkept[cid] != c) continue;
            var th = Blake3.init(.{});
            th.update("isolated target 1");
            const root = plan.portableRoot(plan.units[ui]);
            th.update(mem.asBytes(&@as(u64, root.len)));
            th.update(root);
            th.update(&asked_keys[ui]);
            th.final(&targets[cid - end]);
        }
        return targets;
    }

    /// Finds the contiguous workspace library prefix `below .. end` above `db.base` when safe to share across leaf
    /// targets. Returns null if there is no strict prefix or any leaf crate defines global hooks or has name faults.
    fn sharedPrefix(
        a: A,
        db: *const session.Database,
        plan: *const session.Plan,
        asked_keys: []const session.Key,
        all: []const Key,
        at: At,
    ) A.Error!?Own.Shared {
        const below = if (db.base) |b| b.crates.unkept.len else 0;
        const total = db.crates.unkept.len;
        if (total <= below + 1) return null;
        const unit_of = try a.alloc(?usize, total);
        @memset(unit_of, null);
        for (plan.built, 0..) |built, ui| {
            if (built) |c| {
                const cid = @backingInt(c.options.id);
                if (cid < total) unit_of[cid] = ui;
            }
        }
        var end = below;
        while (end < total) : (end += 1) {
            const ui = unit_of[end] orelse break;
            const unit = plan.units[ui];
            if (unit.harness or unit.target.kind != .lib) break;
            if (db.crates.unkept[end] != plan.built[ui].?) break;
        }
        if (end <= below or end >= total) return null;
        // Soundness: no crate in `below .. end` may reference any crate at or above `end`.
        for (db.crates.unkept[below..end]) |c| {
            for (c.options.deps) |dep| if (@backingInt(dep.crate.options.id) >= end) return null;
            for (c.options.libraries) |lib| if (@backingInt(lib.options.id) >= end) return null;
            for (c.foreign.items) |other| if (other) |x| if (@backingInt(x.options.id) >= end) return null;
        }
        // Soundness: no leaf crate at or above `end` may define lang items, teardowns, foreign hooks, panic/allocator
        // handlers, or carry name-resolution faults that could alter answers in `below .. end`.
        for (db.crates.unkept[end..total]) |c| {
            if (c.langItems().len != 0 or c.faults().len != 0) return null;
            if (c.builtins.attributes.allocator != null or c.builtins.attributes.alloc_error != null) return null;
            for (c.metadata.items) |m| {
                if (m.asked.contains(.panic_handler) or m.asked.contains(.panic_runtime)) return null;
            }
        }
        var sh = Blake3.init(.{});
        sh.update("shared checked bodies 1");
        sh.update(&.{ @intFromBool(db.obligations), @intFromBool(db.quotes) });
        for (0..end) |cid| {
            const ui = unit_of[cid] orelse continue;
            const root = plan.portableRoot(plan.units[ui]);
            sh.update(mem.asBytes(&@as(u64, cid)));
            sh.update(mem.asBytes(&@as(u64, root.len)));
            sh.update(root);
            sh.update(&asked_keys[ui]);
        }
        var shared_name: Key = undefined;
        sh.final(&shared_name);
        sh = .init(.{});
        sh.update(&shared_name);
        sh.update(&sources.verdicts);
        sh.update(&at.base);
        sh.update(mem.asBytes(&@as(u64, below)));
        sh.update(mem.asBytes(&@as(u64, end)));
        for (0..below) |cid| {
            const ui = unit_of[cid] orelse continue;
            sh.update(mem.asBytes(&@as(u64, cid)));
            sh.update(&all[ui]);
        }
        var shared_key: Key = undefined;
        sh.final(&shared_key);
        return .{ .end = end, .name = shared_name, .key = shared_key };
    }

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
        const shared_place = try sharedPrefix(a, db, plan, asked_keys, all, at);
        const shared_targets: []const Key = if (shared_place) |sp|
            try leafTargetKeys(a, db, plan, asked_keys, sp.end)
        else
            &.{};
        if (!asked) return .{
            .place = .{ .name = name, .key = key, .shared = shared_place },
            .shared_targets = shared_targets,
        };
        const path = try fmt.allocPrint(a, "{s}/.blaze/store/checked-bodies-1/{x:0>3}", .{
            at.home,
            mem.readInt(u16, name[0..2], .little) % slots,
        });
        const bytes: []align(16) const u8 = try publication.read(io, Io.Dir.cwd(), path, a, .@"16") orelse &.{};
        var shared_path: []const u8 = "";
        var seed: ?reuse.Seed = null;
        if (shared_place) |sp| {
            shared_path = try fmt.allocPrint(a, "{s}/.blaze/store/checked-bodies-1/lib-{x:0>3}", .{
                at.home,
                mem.readInt(u16, sp.name[0..2], .little) % slots,
            });
            const shared_bytes: []align(16) const u8 =
                try publication.read(io, Io.Dir.cwd(), shared_path, a, .@"16") orelse &.{};
            seed = .{ .key = sp.key, .bytes = shared_bytes, .limit = sp.end };
        }
        return .{
            .path = path,
            .shared_path = shared_path,
            .place = .{ .name = name, .key = key, .shared = shared_place },
            .shared_targets = shared_targets,
            .past = .{ .key = key, .bytes = bytes, .shared = seed },
        };
    }

    fn keep(b: *const Bodies, io: Io) !void {
        const past = b.past orelse return;
        if (past.shared_left) |bytes| {
            std.debug.assert(b.shared_path.len != 0);
            try publication.write(io, Io.Dir.cwd(), b.shared_path, &.{bytes}, .{
                .kind = .private,
                .make_path = true,
            });
        }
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

/// By unit: its expanded crate and all below it, without absolute worktree paths. No compiler is named, so each store
/// adds the digest of its own writer. `at.base` names the library.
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
        h.update("crate 4");
        h.update(&at.base);
        if (built) |c| {
            h.update(&asked_keys[i]);
            c.options.hash(&h);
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
    h.put(&c.included);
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

test "rust.reuse a script that prints something else still finds what the last check left" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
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
        var roots: ArrayList(check.Root) = .empty;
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

test "rust.reuse two worktrees share checked-crates-1 and checked-bodies-1 while isolating CARGO_MANIFEST_DIR" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Unit = @import("../rust/package/mod.zig").Unit;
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
            const root_file = try std.fs.path.join(alloc, &.{ worktree, "src", "lib.rs" });
            const manifest_path = try std.fs.path.join(alloc, &.{ worktree, "Cargo.toml" });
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
            var roots: ArrayList(check.Root) = .empty;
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
            .file = try std.fs.path.join(a, &.{ wt, "src", "lib.rs" }),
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

test "rust.reuse shared library prefix reuses checked-bodies-1 across binaries and guards global hooks" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Unit = @import("../rust/package/mod.zig").Unit;
    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_v1 =
        \\pub fn alpha(x: i32) -> i32 { x + 1 }
        \\pub fn beta(x: i32) -> i32 { x + 2 }
        \\pub fn gamma(x: i32) -> i32 { alpha(x) + beta(x) }
    ;
    const lib_v2 =
        \\pub fn alpha(x: i32) -> i32 { x + 1 }
        \\pub fn beta(x: i32) -> i32 { x + 20 }
        \\pub fn gamma(x: i32) -> i32 { alpha(x) + beta(x) }
    ;
    const State = struct {
        threadlocal var lib: []const u8 = "";
        threadlocal var bin: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib;
            return bin;
        }
    };
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const at: At = .{ .home = home, .base = @splat(5) };

    const Run = struct {
        fn checkTarget(
            alloc: A,
            io: Io,
            store_at: At,
            bin_name: []const u8,
            lib_src: []const u8,
            bin_src: []const u8,
        ) !struct { checked_lib: usize, checked_bin: usize, place: Own.Place } {
            var base_s = try session.Session.init(alloc, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(1);
            var base_q = base_db.worker(alloc, 0);
            try base_q.buildIndex();

            const bin_path = try fmt.allocPrint(alloc, "src/bin/{s}.rs", .{bin_name});
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            var bin_unit = lib_unit;
            bin_unit.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
            bin_unit.crate_name = bin_name;
            bin_unit.root = try fmt.allocPrint(alloc, "/ws/{s}", .{bin_path});
            bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
            const units = [_]Unit{ lib_unit, bin_unit };

            var plan = try session.Plan.init(alloc, &units, &.{1});
            plan.printed = .{ .dir = "/ws", .as = "" };
            State.lib = lib_src;
            State.bin = bin_src;
            var front = try session.Session.init(alloc, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(alloc, .{ .crate = c });
            var db = try front.queries(1);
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
            if (report.status() != 0) {
                for (report.faults) |f| {
                    std.debug.print("verdicts test fault ({s}): {t} {s}\n", .{ bin_name, f.cause, f.reason });
                }
            }
            try t.expectEqual(0, report.status());
            var checked_lib: usize = 0;
            var checked_bin: usize = 0;
            if (own.past) |past| {
                for (past.bodies) |d| {
                    const c = db.crates.unkept[d.crate];
                    if (c.column(d, .parent) == ids.Def.none) continue;
                    if (d.crate == 1) checked_lib += 1 else checked_bin += 1;
                }
            }
            return .{ .checked_lib = checked_lib, .checked_bin = checked_bin, .place = own.place.? };
        }
    };

    const bin_a_src = "pub fn main() { let _ = demo::gamma(1); }";
    const bin_b_src = "pub fn main() { let _ = demo::gamma(2); }";
    const bin_c_src = "pub fn main() { let _ = demo::gamma(3); }";

    // Cold build of bin_a checks all 3 library bodies + bin_a's main, populating shared checked-bodies-1.
    const first = try Run.checkTarget(a, t.io, at, "bin_a", lib_v1, bin_a_src);
    try t.expectEqual(@as(usize, 3), first.checked_lib);
    try t.expectEqual(@as(usize, 1), first.checked_bin);
    try t.expect(first.place.shared != null);
    try t.expectEqual(@as(usize, 2), first.place.shared.?.end);

    // Switching to bin_b (no edits) seeds from shared checked-bodies-1: 0 library bodies re-checked.
    const second = try Run.checkTarget(a, t.io, at, "bin_b", lib_v1, bin_b_src);
    try t.expectEqual(@as(usize, 0), second.checked_lib);
    try t.expectEqual(@as(usize, 1), second.checked_bin);
    try t.expectEqual(first.place.shared, second.place.shared);

    // 1-line edit in demo::beta invalidates only beta (1 library body) when seeding a brand-new binary bin_c.
    const edited_lib = try Run.checkTarget(a, t.io, at, "bin_c", lib_v2, bin_c_src);
    try t.expectEqual(@as(usize, 1), edited_lib.checked_lib);
    try t.expectEqual(@as(usize, 1), edited_lib.checked_bin);

    // Negative controls: leaf binaries defining lang items, panic_handler, or global_allocator disable sharing.
    const bin_lang = try Run.checkTarget(
        a,
        t.io,
        at,
        "bin_lang",
        lib_v1,
        "#![feature(lang_items)] #[lang=\"blaze_auto_copy\"] pub trait L {} pub fn main() {}",
    );
    try t.expectEqual(@as(?Own.Shared, null), bin_lang.place.shared);

    const bin_panic = try Run.checkTarget(
        a,
        t.io,
        at,
        "bin_panic",
        lib_v1,
        "#[panic_handler] fn stop() -> ! { loop {} } pub fn main() {}",
    );
    try t.expectEqual(@as(?Own.Shared, null), bin_panic.place.shared);

    const bin_foreign_hook = try Run.checkTarget(
        a,
        t.io,
        at,
        "bin_hook",
        lib_v1,
        "#![feature(lang_items)] unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn hook(); } pub fn main() {}",
    );
    try t.expectEqual(@as(?Own.Shared, null), bin_foreign_hook.place.shared);

    const bin_teardown = try Run.checkTarget(
        a,
        t.io,
        at,
        "bin_teardown",
        lib_v1,
        "#![feature(lang_items)] #[lang=\"drop_with\"] pub trait Cleanup {} pub fn main() {}",
    );
    try t.expectEqual(@as(?Own.Shared, null), bin_teardown.place.shared);

    // Regression: a target with its own partial/type-only cache must not clobber a larger shared checked-bodies-1.
    {
        var base_s = try session.Session.init(a, &.{});
        const base_c = try base_s.add(.{
            .symbols = base_s.symbols,
            .id = @fromBackingInt(0),
            .name = "base",
            .file = "base",
            .read = State.read,
            .edition = .rust2024,
        });
        var base_db = try base_s.queries(1);
        var base_q = base_db.worker(a, 0);
        try base_q.buildIndex();
        const lib_unit: Unit = .{
            .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
            .primary = true,
            .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
            .crate_name = "demo",
            .root = "/ws/src/lib.rs",
            .edition = .rust2024,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = false,
            .harness = false,
        };
        var bin_unit = lib_unit;
        bin_unit.target = .{ .kind = .bin, .name = "bin_partial", .path = "src/bin/bin_partial.rs" };
        bin_unit.crate_name = "bin_partial";
        bin_unit.root = "/ws/src/bin/bin_partial.rs";
        bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
        const units = [_]Unit{ lib_unit, bin_unit };
        var plan = try session.Plan.init(a, &units, &.{1});
        plan.printed = .{ .dir = "/ws", .as = "" };
        State.lib = lib_v2;
        State.bin = "pub fn main() { let _ = demo::gamma(4); }";
        var front = try session.Session.init(a, &.{base_c});
        front.base = &base_db;
        var roots: ArrayList(check.Root) = .empty;
        while (try plan.next(&front, State.read)) |c| try roots.append(a, .{ .crate = c });
        var db = try front.queries(1);
        var own: Own = .{};
        // Check with `own = null` (so lib stays `known` in checked-crates-1 after `bin_c`, skipping lib units),
        // then verify a brand-new binary `bin_d` still reuses all 3 library bodies from shared checked-bodies-1.
        const report = try judge(a, t.allocator, t.io, &db, roots.items, &plan, at, &own, .{}, .types, null, null);
        try t.expectEqual(0, report.status());
        const after_partial = try Run.checkTarget(
            a,
            t.io,
            at,
            "bin_d",
            lib_v2,
            "pub fn main() { let _ = demo::gamma(5); }",
        );
        try t.expectEqual(@as(usize, 0), after_partial.checked_lib);
    }

    // Global allocator attribute on a leaf binary also disables sharing (verified directly via Crate attribute).
    {
        var base_s = try session.Session.init(a, &.{});
        const base_c = try base_s.add(.{
            .symbols = base_s.symbols,
            .id = @fromBackingInt(0),
            .name = "base",
            .file = "base",
            .read = State.read,
            .edition = .rust2024,
        });
        var base_db = try base_s.queries(1);
        var base_q = base_db.worker(a, 0);
        try base_q.buildIndex();
        const lib_unit: Unit = .{
            .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
            .primary = true,
            .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
            .crate_name = "demo",
            .root = "/ws/src/lib.rs",
            .edition = .rust2024,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = false,
            .harness = false,
        };
        var bin_unit = lib_unit;
        bin_unit.target = .{ .kind = .bin, .name = "bin_alloc", .path = "src/bin/bin_alloc.rs" };
        bin_unit.crate_name = "bin_alloc";
        bin_unit.root = "/ws/src/bin/bin_alloc.rs";
        bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
        const units = [_]Unit{ lib_unit, bin_unit };
        var plan = try session.Plan.init(a, &units, &.{1});
        plan.printed = .{ .dir = "/ws", .as = "" };
        State.lib = lib_v1;
        State.bin =
            \\#![feature(decl_macro, rustc_attrs)]
            \\#[rustc_builtin_macro(global_allocator)] pub macro pool($t:tt) {}
            \\struct S;
            \\#[pool] static G: S = S;
            \\pub fn main() {}
        ;
        var front = try session.Session.init(a, &.{base_c});
        front.base = &base_db;
        while (try plan.next(&front, State.read)) |_| {}
        const bin_c = plan.built[1].?;
        try t.expect(bin_c.builtins.attributes.allocator != null);
        var db = try front.queries(1);
        const asked_keys = try plan.asked(a);
        const all = try keysWith(a, &plan, asked_keys, at, .{});
        try t.expectEqual(@as(?Own.Shared, null), try Bodies.sharedPrefix(a, &db, &plan, asked_keys, all, at));
    }
}
