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
const add = @import("../store/file_hash.zig").add;
const number = @import("../store/file_hash.zig").number;
const mem = std.mem;
const debug = std.debug;
const meta = std.meta;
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
/// `contents` has, by unit, `publishedContent` of the published crates that `Dependencies` gave, whether or not their
/// image could be written: hashing a crate costs as much as reading it. Without that, a published crate counts as one
/// that can change.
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
    var exact: Exact = .{ .a = a, .plan = plan, .all = all, .at = place };
    const found_by_place = try a.alloc(bool, plan.units.len);
    @memset(found_by_place, false);
    for (asked, units) |*root, i| {
        if (!root.whole or root.crate.faults().len != 0) {
            root.known = false;
            continue;
        }
        root.known = try stored.has(checkedKey(all[i]));
        if (root.known or !try stored.has(placedKey(all[i]))) continue;
        root.known = try stored.has(checkedKey((try exact.keys())[i]));
        found_by_place[i] = root.known;
    }
    if (also) |extra| {
        if (extra.exact) |out| out.* = try exact.keys();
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
    // What was checked after all has asked for its places again.
    for (units, asked) |i, root| found_by_place[i] = found_by_place[i] and root.known;
    const by_place = try placed(a, plan, place, found_by_place);
    notePlaces(plan, found_by_place);
    for (units, asked, found.clean) |i, root, clean| {
        if (clean and !root.known) {
            if (by_place[i]) try stored.put(placedKey(all[i]));
            try stored.put(checkedKey(if (by_place[i]) (try exact.keys())[i] else all[i]));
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
    shared_path: []const u8 = "",
    place: Own.Place,
    past: ?reuse.Past = null,

    const slots = 1 << 10;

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
            number(&sh, cid);
            add(&sh, root);
            sh.update(&asked_keys[ui]);
        }
        var shared_name: Key = undefined;
        sh.final(&shared_name);
        sh = .init(.{});
        sh.update(&shared_name);
        sh.update(&sources.verdicts);
        sh.update(&at.base);
        number(&sh, below);
        number(&sh, end);
        for (0..below) |cid| {
            const ui = unit_of[cid] orelse continue;
            number(&sh, cid);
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
                add(&h, root);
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
        number(&h, below);
        for (plan.built, all) |built, *key| if (built) |c| if (@backingInt(c.options.id) < below) h.update(key);
        var key: Key = undefined;
        h.final(&key);
        const shared_place = try sharedPrefix(a, db, plan, asked_keys, all, at);
        if (!asked) return .{ .place = .{ .name = name, .key = key, .shared = shared_place } };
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
            .past = .{ .key = key, .bytes = bytes, .shared = seed },
        };
    }

    fn keep(b: *const Bodies, io: Io) !void {
        const past = b.past orelse return;
        if (past.shared_left) |bytes| {
            debug.assert(b.shared_path.len != 0);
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
/// for a line or for the spaces of its text, or of the text of a crate below it. `keys` has the lines of a published
/// package. The places of `found` count too, for a verdict was found by them.
fn placed(a: A, plan: *const session.Plan, at: At, found: []const bool) ![]const bool {
    const out = try a.alloc(bool, plan.units.len);
    for (plan.units, plan.built, out, 0..) |unit, built, *yes, i| {
        yes.* = found[i] or for (unit.dependencies) |dep| {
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

/// Says of the crates of `found`, and of those below them, that an answer follows from where their tokens stand. Nobody
/// asks for a line where a verdict was found, and `settled.zig` and `splice.zig` have to know. `found` has those below
/// as well then, so `placed` comes before.
fn notePlaces(plan: *const session.Plan, found: []bool) void {
    var i = found.len;
    while (i != 0) {
        i -= 1;
        if (!found[i]) continue;
        for (plan.units[i].dependencies) |dep| found[dep.unit] = true;
        const crate = plan.built[i] orelse continue;
        var texts = crate.texts.valueIterator();
        while (texts.next()) |text| text.notePlaces();
    }
}

/// `all`, and for what is not published the names and lines of its files, so every line and column.
const Exact = struct {
    a: A,
    plan: *const session.Plan,
    all: []const Key,
    at: At,
    /// Made when it is first needed.
    made: ?[]const Key = null,

    fn keys(e: *Exact) ![]const Key {
        if (e.made) |made| return made;
        const out = try e.a.alloc(Key, e.plan.units.len);
        @memset(out, @splat(0));
        for (e.plan.units, e.plan.built, e.all, out, 0..) |unit, built, *key, *to, i| {
            var h: Gathered = .{};
            h.update("crate with its lines 1");
            h.update(key);
            if (built) |c| if (!e.at.published(i)) c.hashFiles(.names_and_lines, &h);
            for (unit.dependencies) |dep| h.update(&out[dep.unit]);
            to.* = h.end();
        }
        e.made = out;
        return out;
    }
};

/// Says that the verdict on this crate is under a key of `Exact`.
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
            h.update(&.{ @intFromBool(c.quotes), @intFromBool(c.procedural) });
            c.hashFaults(&h);
            h.update(key);
        }
        // `plan.asked` has the order and the names of the dependencies, but not what is in their files.
        for (unit.dependencies) |dep| h.update(&out[dep.unit]);
        h.final(key);
    }
    return out;
}

/// The crate after all macros, and what decided about it and stands in no token. Comments do not count, nor spaces but
/// those in the arguments of a macro and those that the parser decides by. `Plan.asked` leaves all this out, for the
/// bodies that do not read it.
pub fn content(c: *const Crate) Key {
    var h: Gathered = .{};
    c.expansion_only.hash(&h);
    for (c.metadata.items, 0..) |m, d| {
        for (m.names(), 0..) |name, i| {
            const symbol = name orelse continue;
            number(&h, d);
            number(&h, i);
            add(&h, c.symbols.get(symbol));
        }
    }
    // Ends the names, as no definition has this number.
    number(&h, std.math.maxInt(u64));
    const has_inputs = c.builtins.inputs.count() != 0;
    for (c.sources(), 0..) |source, buf_idx| {
        const t = source.tokens;
        add(&h, t.tags);
        // What a macro gave can have the same text and another meaning.
        t.origin.hash(&h);
        // So can the tokens of a file: `fail.a` is a field, and `fail .a` fails with a variant.
        source.tree.hashTags(&h);
        for (0..t.text.len()) |i| {
            const symbol = t.text.at(i);
            if (symbol != .empty) add(&h, c.symbols.get(symbol));
            if (has_inputs) {
                if (c.builtins.inputs.get(.{
                    .buffer = @fromBackingInt(@intCast(buf_idx)),
                    .token = @intCast(i),
                })) |in| {
                    h.update(&.{1});
                    hashValue(&h, c, in);
                }
            }
        }
    }
    return h.end();
}

/// `content`, and the name and the lines of each file. A published crate has these in its key, for `Exact` leaves it
/// out. Its own files never change, but its build script picks which ones it reads, and can write some.
pub fn publishedContent(c: *const Crate) Key {
    var h: Gathered = .{};
    h.update(&content(c));
    c.hashFiles(.names_and_lines, &h);
    return h.end();
}

/// Hashes decoded builtin macro inputs (`format!`, `asm!`) whose evaluated strings live outside token text.
fn hashValue(h: *Gathered, c: *const Crate, v: anytype) void {
    const V = @TypeOf(v);
    if (V == ids.Symbol) return add(h, c.symbols.get(v));
    if (V == @FieldType(format_mod.Input, "bindings")) return;
    switch (@typeInfo(V)) {
        .pointer => |x| {
            if (x.child == u8) return add(h, v);
            number(h, v.len);
            for (v) |one| hashValue(h, c, one);
        },
        .optional => {
            h.update(&.{@intFromBool(v != null)});
            if (v) |one| hashValue(h, c, one);
        },
        .@"struct" => |x| {
            if (x.layout == .@"packed") return number(h, @as(x.backing_integer.?, @bitCast(v)));
            inline for (comptime meta.fieldNames(V)) |name| {
                if (comptime V == format_mod.Input and mem.eql(u8, name, "literal")) continue;
                hashValue(h, c, @field(v, name));
            }
        },
        .@"union" => {
            number(h, @backingInt(meta.activeTag(v)));
            switch (v) {
                inline else => |one| hashValue(h, c, one),
            }
        },
        .@"enum" => number(h, @backingInt(v)),
        .int => number(h, v),
        .bool => h.update(&.{@intFromBool(v)}),
        .void => {},
        else => @compileError("no verdict digest for " ++ @typeName(V)),
    }
}

/// Blake3 takes many bytes at once far faster than the same ones word by word.
const Gathered = struct {
    h: Blake3 = .init(.{}),
    held: [1 << 14]u8 = undefined,
    len: usize = 0,

    pub fn update(g: *Gathered, bytes: []const u8) void {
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
        g.update(all[at..][0..n]);
        at += n;
    }
    g.update(all[at..]);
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
                    debug.print("verdicts test fault ({s}): {t} {s}\n", .{ bin_name, f.cause, f.reason });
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
