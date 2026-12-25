//! The checked bodies, graphs and contract evidence of each crate below a program, in separate files for each key of `verdicts.keys`,
//! which any program with that crate maps. The name of a file has the digest of the stage that made what is in it. What
//! that stage asked of later ones is in the file, and a compiler with other later stages asks again
//! (`types/asked.zig`). The file is written whole beside the old one and put in its place, so a reader has the old one
//! or the new one, whoever dies. A file that is lost, damaged or of another key costs the check of its bodies.
const std = @import("std");
const session = @import("../rust/session.zig");
const portable = @import("../rust/types/portable.zig");
const checked = @import("../rust/body/stored.zig");
const contracts = @import("../rust/flow/contracts.zig");
const flow = @import("../rust/flow/stored.zig");
const heap_image = @import("../store/heap_image.zig");
const publication = @import("../store/publication.zig");
const gc = @import("../store/gc.zig");
const asked = @import("../rust/types/asked.zig");
const Verdicts = @import("verdicts.zig").Verdicts;
const sources = @import("sources");
const Part = portable.Part;
const ids = @import("../rust/ids.zig");
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const parts = std.enums.values(Part);
const Def = ids.Def;
const Team = @import("../fast/team.zig").Team;
const Io = std.Io;
const A = std.mem.Allocator;
const Key = portable.Key;
const Blake3 = std.crypto.hash.Blake3;

/// Read the same evidence after checking or restoring a body. Null means
/// this definition supplied no law evidence, including an unsupported domain.
pub fn law(q: *session.Database.Worker, d: Def) !?@import("../base/laws.zig").Evidence {
    for ((try contracts.ask(q, d)).findings) |finding| {
        if (finding.law) return finding.evidence();
    }
    return null;
}

pub const Bodies = struct {
    io: Io,
    dir: Io.Dir,
    db: *session.Database,
    /// The first crate that has a file. Those below are the library's.
    first: usize,
    /// By crate, of the whole program. Two crates with one key have none.
    keys: []const ?Key,
    /// By file: those of crate `i` are at `place(i, _)`.
    maps: []?Io.File.MemoryMap,
    /// By file, why it was not used.
    refused: []?anyerror,
    records: []portable.Records,
    /// Whether files of a compiler with other later stages can be used, because someone asks for their answers again.
    lasting: bool,
    numbers: *const std.AutoHashMapUnmanaged(Key, u11),
    past: *Past,

    /// What the database reads beside `maps`.
    const Past = struct {
        /// Lives as long as the database.
        a: A,
        backing: A,
        /// Bodies and graphs that no file has yet, by crate.
        fresh: []heap.ArenaAllocator,
        /// Files that a newer one replaced while something was read from them.
        maps: ArrayList(Io.File.MemoryMap) = .empty,
        /// Since the files were last pruned.
        written: Kept = .{},
    };

    /// Puts the files of the crates of `db` in their place. `keys` are those of the crates from `first` on, by their
    /// number, and `base` names the library. `a` lives as long as the database, and so does what `backing` gives until `close`.
    /// Threads use both. `front` made `db` and can make another one, in which the answers of later stages are asked for
    /// again. Without it a file serves only the compiler that made it.
    pub fn open(
        a: A,
        backing: A,
        io: Io,
        home: []const u8,
        db: *session.Database,
        first: usize,
        base: Key,
        own: []const ?Key,
        team: Team,
        front: ?*session.Session,
    ) !Bodies {
        const parent = try Io.Dir.openDirAbsolute(io, home, .{});
        defer parent.close(io);
        const n = db.crates.unkept.len;
        const keys = try a.alloc(?Key, n);
        @memset(keys, null);
        for (keys[0..first], 0..) |*to, i| to.* = digest(&.{ "library crate", &base, mem.asBytes(&@as(u64, i)) });
        for (keys[first..][0..own.len], own) |*to, key| to.* = key;
        const numbers = try a.create(std.AutoHashMapUnmanaged(Key, u11));
        numbers.* = .empty;
        for (keys, 0..) |key, i| {
            const slot = try numbers.getOrPut(a, key orelse continue);
            if (slot.found_existing) keys[slot.value_ptr.*] = null else slot.value_ptr.* = @intCast(i);
        }
        for (keys) |*key| {
            if (key.*) |x| {
                if (keys[numbers.get(x).?] == null) {
                    key.* = null;
                }
            }
        }
        var it = numbers.iterator();
        while (it.next()) |x| {
            if (keys[x.value_ptr.*] == null) {
                x.value_ptr.* = nobody;
            }
        }
        const records = try a.alloc(portable.Records, n);
        @memset(records, @splat(null));
        const past = try a.create(Past);
        past.* = .{ .a = a, .backing = backing, .fresh = try a.alloc(heap.ArenaAllocator, n) };
        for (past.fresh) |*x| x.* = .init(backing);
        const out: Bodies = .{
            .records = records,
            .numbers = numbers,
            .past = past,
            .io = io,
            .dir = try parent.createDirPathOpen(io, ".blaze/store/bodies-1", .{}),
            .db = db,
            .first = first,
            .keys = keys,
            .maps = try a.alloc(?Io.File.MemoryMap, n * parts.len),
            .refused = try a.alloc(?anyerror, n * parts.len),
            .lasting = front != null,
        };
        @memset(out.maps, null);
        @memset(out.refused, null);
        const Opening = struct {
            b: *const Bodies,
            a: A,

            fn one(s: @This(), _: usize, i: usize) void {
                s.b.records[i / parts.len][i % parts.len] = s.b.map(
                    s.a,
                    i / parts.len,
                    parts[i % parts.len],
                ) catch |err| none: {
                    s.b.refused[i] = err;
                    break :none null;
                };
            }
        };
        team.each(n * parts.len, Opening{ .b = &out, .a = a }, Opening.one);
        const known = try out.answers(a, backing, front);
        for (known) |x| try asked.Asked.note(db, x);
        db.records = records;
        db.passing = .{ .until = .{ .file = past.fresh } };
        return out;
    }

    /// No question runs any more.
    pub fn close(b: *Bodies) void {
        b.db.records = &.{};
        b.db.passing = null;
        for (b.past.maps.items) |*m| m.destroy(b.io);
        b.past.maps.deinit(b.past.backing);
        for (b.past.fresh) |*x| x.deinit();
        for (b.maps) |*m| if (m.*) |*x| x.destroy(b.io);
        b.dir.close(b.io);
        b.* = undefined;
    }

    fn place(i: usize, part: Part) usize {
        return i * parts.len + @backingInt(part);
    }

    const Asks = []const asked.Ask;

    /// What the files say that later stages answered. Those of which this compiler says something else are refused.
    fn answers(b: *const Bodies, a: A, backing: A, front: ?*session.Session) ![]const asked.Ask {
        const asks = try a.alloc(?Asks, b.maps.len);
        @memset(asks, null);
        var other = false;
        const stored: ?Verdicts = if (front != null)
            .{ .io = b.io, .file = try b.dir.createFile(b.io, "answered", .{ .read = true, .truncate = false }) }
        else
            null;
        defer if (stored) |s| s.close();
        const proven = try a.alloc(bool, b.maps.len);
        for (b.records, 0..) |*records, i| {
            for (records, parts) |*record, part| {
                if (record.*) |r| {
                    const at = place(i, part);
                    asks[at] = read: {
                        const found = r.find(0, .asked) orelse break :read null;
                        break :read r.one(a, Asks, found.front) catch |err| switch (err) {
                            error.OutOfMemory, error.GapTermSpace => return err,
                            error.TornRecord, error.OutOfStep => null,
                        };
                    } orelse {
                        b.refused[at] = error.TornRecord;
                        record.* = null;
                        continue;
                    };
                    proven[at] = asks[at].?.len == 0 or
                        mem.eql(u8, &r.head.above, &sources.verdicts) or
                        (if (stored) |s| try s.has(answered(r)) else false);
                    other = other or !proven[at];
                }
            }
        }
        // A file is right if the answers in it are. An answer is evaluated from bodies below what asked for it, so the
        // first wrong one is found from right files. The others may come from what it spoilt, and are asked for again.
        while (other) {
            other = false;
            var arena = heap.ArenaAllocator.init(backing);
            defer arena.deinit();
            // Nothing that is found out here may be seen later: neither a fault nor what a refused file said.
            var db = try front.?.queries(1);
            db.records = b.records;
            const memory = try arena.allocator().alloc(heap.ArenaAllocator, b.keys.len);
            for (memory) |*x| x.* = .init(arena.allocator());
            db.passing = .{ .until = .{ .file = memory } };
            var q = db.worker(arena.allocator(), 0);
            q.query_scratch = backing;
            defer {
                checked.release(&q);
                checked.dismiss(&db);
            }
            try q.buildIndex();
            var same: std.AutoHashMapUnmanaged(asked.Ask, bool) = .empty;
            const wrong = try arena.allocator().alloc(bool, asks.len);
            for (asks, proven, wrong) |list, known, *bad| {
                bad.* = false;
                if (list != null and !known) {
                    for (list.?) |x| {
                        const slot = try same.getOrPut(arena.allocator(), x);
                        if (!slot.found_existing) slot.value_ptr.* = try holds(&q, x);
                        bad.* = bad.* or !slot.value_ptr.*;
                    }
                }
            }
            for (wrong, 0..) |bad, at| {
                if (bad) {
                    b.refused[at] = error.OtherAnswer;
                    b.records[at / parts.len][at % parts.len] = null;
                    asks[at] = null;
                    other = true;
                }
            }
            if (!other) {
                for (b.records, 0..) |records, i| {
                    for (records, parts) |record, part| {
                        if (record) |r| {
                            if (!proven[place(i, part)]) try stored.?.put(answered(r));
                        }
                    }
                }
            }
        }
        var out: std.AutoArrayHashMapUnmanaged(asked.Ask, void) = .empty;
        for (asks) |list| for (list orelse continue) |x| try out.put(a, x, {});
        return out.keys();
    }

    /// Whether `q` gets the same answer. An answer that cannot be had is another one.
    fn holds(q: *session.Database.Worker, x: asked.Ask) A.Error!bool {
        const constant = @import("../rust/types/solve/constant.zig");
        const now: ?asked.Ask = switch (x.what) {
            .written => .constant(
                .written,
                x.def,
                .no_args,
                constant.written(q, x.def) catch |err|
                    return if (err == error.OutOfMemory) error.OutOfMemory else false,
            ),
            .applied => .constant(
                .applied,
                x.def,
                x.args,
                (q.db.above orelse return false).constant(q, x.def, x.args) catch |err|
                    return if (err == error.OutOfMemory) error.OutOfMemory else false,
            ),
            .left => left: {
                const answer = @import("../rust/body/passes/patterns.zig").Constants.left(
                    q,
                    x.def,
                    x.args,
                    x.owner,
                ) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else false;
                var again = asked.Ask.constant(.left, x.def, x.args, answer orelse return false) orelse
                    break :left null;
                again.owner = x.owner;
                break :left again;
            },
            .held => if (@import("../rust/items/signature.zig").held(q, x.def)) |list|
                .{ .what = .held, .def = x.def, .outcome = .value, .value = list }
            else |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.Cycle => null,
                else => .{ .what = .held, .def = x.def, .outcome = .fault },
            },
        };
        return std.meta.eql(now, @as(?asked.Ask, x));
    }

    /// The row which says that this compiler gives the answers in `r`.
    fn answered(r: *const portable.Record) Key {
        return digest(&.{ "answered 1", &r.head.key, mem.asBytes(&r.head.sum), &sources.verdicts });
    }

    fn map(b: *const Bodies, a: A, i: usize, part: Part) !?*portable.Record {
        if (i < b.first) return null;
        const key = b.named(i, part) orelse return null;
        const file = b.dir.openFile(b.io, &name(key), .{}) catch |err|
            return if (err == error.FileNotFound) null else err;
        defer file.close(b.io);
        const size = std.math.cast(usize, try file.length(b.io)) orelse return error.TornRecord;
        if (size == 0) return error.TornRecord;
        var m = try file.createMemoryMap(b.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
        errdefer m.destroy(b.io);
        // `prune` takes what was not used for longest. A store that cannot be written is still read.
        const now = Io.Clock.real.now(b.io).nanoseconds;
        if (now - (try file.stat(b.io)).mtime.nanoseconds > @as(
            i96,
            if (b.lasting) std.time.ns_per_min else std.time.ns_per_day,
        )) {
            setTime(b.io, b.dir, &name(key), .now) catch |err| switch (err) {
                error.AccessDenied,
                error.PermissionDenied,
                error.ReadOnlyFileSystem,
                error.FileBusy,
                error.FileNotFound,
                => {},
                else => return err,
            };
        }
        const record = try portable.Record.open(a, @alignCast(m.memory), key, b.db.types, b.db.symbols, b.numbers);
        b.maps[place(i, part)] = m;
        return record;
    }

    /// Through an open file: Zig 0.17.1 panics on Windows when a time is set by path.
    fn setTime(io: Io, dir: Io.Dir, path: []const u8, time: Io.File.SetTimestamp) !void {
        const file = try dir.openFile(io, path, .{ .mode = .read_write });
        defer file.close(io);
        try file.setTimestamps(io, .{ .modify_timestamp = time });
    }

    /// The key of a file of crate `i`: everything that decides its bytes but for the answers in it.
    fn named(b: *const Bodies, i: usize, part: Part) ?Key {
        const key = b.keys[i] orelse return null;
        return digest(&.{
            "bodies 2",
            heap_image.layout_rules,
            mem.asBytes(if (part == .contracts) &contract_shape else &shaped),
            &key,
            &.{ @intFromBool(b.db.obligations), @backingInt(part) },
            switch (part) {
                .checked => &sources.checked,
                .graph => &sources.graphs,
                .contracts => &sources.contracts,
            },
            if (b.lasting) "" else &sources.verdicts,
        });
    }

    /// All files together. Those of 300 popular crates take a tenth.
    pub const room = 8 << 30;

    /// Removes files that were not used for longest until the rest fits into `limit` and leaves the disk 10 GiB, and
    /// what killed writers left. One used after `since` stays. A program that has one mapped keeps its bytes. Returns
    /// the size of the rest.
    pub fn prune(io: Io, store: Io.Dir, backing: A, now: i96, since: i96, disk: gc.Volume, limit: u64) !u64 {
        var arena = heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        const a = arena.allocator();
        const dir = try store.openDir(io, ".", .{ .iterate = true });
        defer dir.close(io);
        var names: ArrayList([]const u8) = .empty;
        var entries: ArrayList(gc.Entry) = .empty;
        var it = dir.iterate();
        while (try it.next(io)) |x| {
            // Another program can remove it first.
            const stat = dir.statFile(io, x.name, .{}) catch |err|
                if (err == error.FileNotFound) continue else return err;
            if (mem.eql(u8, x.name, "answered")) continue;
            if (@import("image_room.zig").temporary(x.name)) {
                // A younger one can belong to a program that still writes it.
                if (now - stat.mtime.nanoseconds > std.time.ns_per_hour) try remove(io, dir, x.name);
                continue;
            }
            const time: u64 = @intCast(@divFloor(@max(0, stat.mtime.nanoseconds), std.time.ns_per_s));
            // To check a crate again costs what its bodies are long, so only the time of use counts.
            try entries.append(a, .{
                .key = @splat(0),
                .size_bytes = stat.size,
                .rebuild_cost_us = @max(4096, stat.size),
                .last_access_sec = time,
                .created_sec = time,
            });
            try names.append(a, try a.dupe(u8, x.name));
        }
        const plan = try gc.plan(a, entries.items, @intCast(@divFloor(now, std.time.ns_per_s)), disk, .{
            .max_bytes = limit,
            .reserve_free = 10 << 30,
        });
        var rest: u64 = 0;
        for (entries.items) |x| rest += x.size_bytes;
        for (plan.victims) |i| {
            if (entries.items[i].last_access_sec * std.time.ns_per_s < since) {
                try remove(io, dir, names.items[i]);
                rest -= entries.items[i].size_bytes;
            }
        }
        return rest;
    }

    fn remove(io: Io, dir: Io.Dir, path: []const u8) !void {
        dir.deleteFile(io, path) catch |err| switch (err) {
            // Gone already, or on Windows mapped by a program.
            error.FileNotFound, error.AccessDenied, error.FileBusy => {},
            else => return err,
        };
    }

    pub const Kept = struct { files: usize = 0, bytes: usize = 0 };

    /// Writes the files of the crates about which this program found out more than they have. No question runs
    /// meanwhile.
    pub fn keep(b: *const Bodies, backing: A, team: Team) !Kept {
        return b.put(backing, team, null);
    }

    /// With `only`, no other crates than those that it has.
    fn put(b: *const Bodies, backing: A, team: Team, only: ?[]const bool) !Kept {
        debug.assert(b.db.passing.?.until == .file);
        const Writing = struct {
            b: *const Bodies,
            backing: A,
            asks: []const Listed,
            sizes: []usize,
            errors: []?anyerror,
            only: ?[]const bool,

            fn one(s: @This(), _: usize, i: usize) void {
                if (s.only) |list| if (!list[i / parts.len]) return;
                s.sizes[i] = s.b.write(s.backing, s.asks, i / parts.len, parts[i % parts.len]) catch |err| {
                    s.errors[i] = err;
                    return;
                };
            }
        };
        var arena = heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        const asks = try b.listed(arena.allocator()) orelse return .{};
        const n = b.maps.len;
        const sizes = try backing.alloc(usize, n);
        defer backing.free(sizes);
        @memset(sizes, 0);
        const errors = try backing.alloc(?anyerror, n);
        defer backing.free(errors);
        @memset(errors, null);
        team.each(
            n,
            Writing{ .b = b, .backing = backing, .asks = asks, .sizes = sizes, .errors = errors, .only = only },
            Writing.one,
        );
        var out: Kept = .{};
        for (sizes) |size| {
            out.files += @intFromBool(size != 0);
            out.bytes += size;
        }
        b.past.written.files += out.files;
        b.past.written.bytes += out.bytes;
        for (errors) |err| if (err) |e| return e;
        return out;
    }

    /// Writes the files as `keep` does, and has the database read from them what it holds itself so far, so that memory
    /// has only what no file can have. No question runs meanwhile. After an error everything is still in memory.
    pub fn settle(b: *const Bodies, backing: A, team: Team) !Kept {
        return b.pass(backing, team, null);
    }

    fn pass(b: *const Bodies, backing: A, team: Team, only: ?[]const bool) !Kept {
        const out = try b.put(backing, team, only);
        const past = b.past;
        try past.maps.ensureUnusedCapacity(past.backing, b.maps.len);
        const Moving = struct {
            b: *const Bodies,
            backing: A,
            errors: []?anyerror,
            only: ?[]const bool,

            fn one(s: @This(), _: usize, i: usize) void {
                if (s.only) |list| if (!list[i]) return;
                if (s.b.past.fresh[i].queryCapacity() == 0) return;
                s.b.move(s.backing, i) catch |err| {
                    s.errors[i] = err;
                };
            }
        };
        const n = b.keys.len;
        const before = try backing.dupe(?Io.File.MemoryMap, b.maps);
        defer backing.free(before);
        const errors = try backing.alloc(?anyerror, n);
        defer backing.free(errors);
        @memset(errors, null);
        team.each(n, Moving{ .b = b, .backing = backing, .errors = errors, .only = only }, Moving.one);
        for (before, b.maps) |old, new| {
            if (old) |m| if (m.memory.ptr != new.?.memory.ptr) past.maps.appendAssumeCapacity(m);
        }
        for (errors, past.fresh, 0..) |err, *x, i| {
            if (err == null and (only == null or only.?[i])) {
                // Nothing points into it any more.
                _ = x.reset(.free_all);
            }
        }
        for (errors) |err| if (err) |e| return e;
        return out;
    }

    /// For the pauses of a check: `settle` of the crates that it is done with, once that frees a good deal. The others
    /// would be written again.
    pub const Relief = struct {
        b: *const Bodies,
        backing: A,
        team: Team,
        /// By crate that has files. The program's own come after them.
        done: []bool,
        /// Then the rest stays in memory until the last `settle`, which says so.
        failed: bool = false,

        /// `settle` looks at each item of these crates, so it is not worth less.
        const worth = 32 << 20;

        /// `a` lives as long as the check.
        pub fn init(b: *const Bodies, a: A, backing: A, team: Team) !Relief {
            const done = try a.alloc(bool, b.keys.len);
            @memset(done, false);
            return .{ .b = b, .backing = backing, .team = team, .done = done };
        }

        pub fn pause(r: *Relief) @import("../rust/check.zig").Pause {
            return .{ .of = r, .call = call };
        }

        fn call(of: *anyopaque, checked_: []const ids.Def) void {
            const r: *Relief = @ptrCast(@alignCast(of));
            for (checked_) |d| {
                if (d.crate < r.done.len) {
                    r.done[d.crate] = true;
                }
            }
            var waiting: usize = 0;
            for (r.done, r.b.past.fresh) |done, *x| waiting += if (done) x.queryCapacity() else 0;
            if (r.failed or waiting < worth) return;
            _ = r.b.pass(r.backing, r.team, r.done) catch {
                r.failed = true;
            };
        }
    };

    /// Takes everything of crate `i` that is in `Past.fresh` out of it.
    fn move(b: *const Bodies, backing: A, i: usize) !void {
        const db = b.db;
        if (i < if (db.base) |x| x.crates.unkept.len else 0) return;
        const id: ids.Crate = @fromBackingInt(@as(u32, @intCast(i)));
        const count = db.crates.unkept[i].rows.len;
        var some: [parts.len]bool = @splat(false);
        for (0..count) |j| {
            const x = (kept(db.position(try .init(id, @intCast(j))), db) orelse continue).fresh() orelse continue;
            for (&some, parts) |*any, part| any.* = any.* or x.has(part);
        }
        // Another program can have removed the file. Then its answers stay in memory.
        var record: portable.Records = @splat(null);
        for (&record, some, parts) |*to, any, part| {
            if (any) {
                to.* = try b.map(b.past.a, i, part);
            }
        }
        var scratch = heap.ArenaAllocator.init(backing);
        defer scratch.deinit();
        for (0..count) |j| {
            defer _ = scratch.reset(.{ .retain_with_limit = 1 << 20 });
            const item: u32 = @intCast(j);
            const at = db.position(try .init(id, item));
            try checked.settle(
                b.past.a,
                db,
                at,
                record[0],
                if (record[0]) |r| if (r.find(item, .checked)) |found| found.rest else null else null,
            );
            inline for (.{ .graph, .graphInConst }, [_]bool{ false, true }) |topic, in_const| {
                if (db.memo.found(topic, at)) |x| {
                    switch (@as(*flow.Graph, @ptrCast(@alignCast(@constCast(x.body)))).*) {
                        .family => |*f| {
                            const file = if (record[1]) |r|
                                try flow.Family.read(r, scratch.allocator(), item, in_const)
                            else
                                null;
                            try f.settle(b.past.a, if (file) |*y| y else null);
                        },
                        .fault, .refused => {},
                    }
                }
            }
        }
        for (record, &b.records[i]) |new, *to| {
            if (new) |r| {
                to.* = r;
            }
        }
    }

    /// A question to a later stage, for the files of the crates that can have asked it.
    const Listed = struct {
        ask: asked.Ask,
        /// All that it names.
        crates: []const u11,
        /// The same in every program.
        order: u64,

        fn before(_: void, x: Listed, y: Listed) bool {
            return x.order < y.order;
        }
    };

    /// Null where one can have no name in a file.
    fn listed(b: *const Bodies, a: A) !?[]const Listed {
        const all = try asked.Asked.all(b.db, a) orelse return null;
        const keys = try a.alloc(Key, b.keys.len);
        for (keys, b.keys) |*to, k| to.* = k orelse @splat(0);
        const out = try a.alloc(Listed, all.len);
        for (all, out) |x, *to| {
            var w: portable.Writer = .{ .a = a, .ts = b.db.types, .text = b.db.symbols };
            if (!try whole(&w, writeAsks(&w, a, &.{x}))) return null;
            to.* = .{
                .ask = x,
                .crates = w.crates.items,
                .order = portable.Sum.hash(0, try w.finish(@splat(0), keys)),
            };
        }
        mem.sortUnstable(Listed, out, {}, Listed.before);
        return out;
    }

    fn writeAsks(w: *portable.Writer, scratch: A, list: Asks) !void {
        var bytes = w.bytes(scratch);
        try bytes.one(Asks, &list);
        try w.row(0, .asked, &.{bytes.bytes.items});
    }

    /// By crate, whether crate `i` can name it. The library's are below every crate.
    fn below(b: *const Bodies, a: A, i: usize) ![]const bool {
        const out = try a.alloc(bool, b.keys.len);
        for (out, 0..) |*to, c| to.* = c < b.first;
        var open_crates: ArrayList(*const @import("../rust/names/crate.zig").Crate) = .empty;
        try open_crates.append(a, b.db.crates.unkept[i]);
        while (open_crates.pop()) |c| {
            const n = @backingInt(c.options.id);
            if (n >= b.first and out[n]) continue;
            out[n] = true;
            if (n >= b.first) for (c.options.deps) |dep| try open_crates.append(a, dep.crate);
        }
        return out;
    }

    // The plain fixture has no contract clauses.
    const plain_parts = [_]Part{ .checked, .graph };

    fn paths(b: *const Bodies, i: usize) [plain_parts.len][32]u8 {
        var out: [plain_parts.len][32]u8 = undefined;
        for (&out, plain_parts) |*to, part| to.* = name(b.named(i, part).?);
        return out;
    }

    /// Why a file of crate `i` was not used.
    pub fn refusal(b: *const Bodies, i: usize) ?anyerror {
        for (parts) |part| if (b.refused[place(i, part)]) |err| return err;
        return null;
    }

    fn write(b: *const Bodies, backing: A, asks: []const Listed, i: usize, part: Part) !usize {
        var at: [32]u8 = undefined;
        var tmp = try b.stage(backing, asks, i, part, &at) orelse return 0;
        defer tmp.deinit(b.io);
        const size = try tmp.file.length(b.io);
        try publication.replace(b.io, &tmp, false);
        return @intCast(size);
    }

    /// The file of crate `i` beside its place, or null where the one in place has it all.
    /// `path` gets its name and outlives the result.
    fn stage(b: *const Bodies, backing: A, asks: []const Listed, i: usize, part: Part, path: *[32]u8) !?Io.File.Atomic {
        if (i < b.first) return null;
        const key = b.named(i, part) orelse return null;
        const db = b.db;
        const count = db.crates.unkept[i].rows.len;
        const old = db.records[i][@backingInt(part)];
        var arena = heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        var scratch = heap.ArenaAllocator.init(backing);
        defer scratch.deinit();
        const s = scratch.allocator();
        // What this program made can all name functions that have no name in a file.
        const more = found: for (0..count) |j| {
            defer _ = scratch.reset(.{ .retain_with_limit = 1 << 20 });
            const item: u32 = @intCast(j);
            const x = ((kept(db.position(try .init(@fromBackingInt(@as(u32, @intCast(i))), item)), db) orelse
                continue).fresh() orelse continue).of(part);
            var trial: portable.Writer = .{ .a = s, .ts = db.types, .text = db.symbols };
            if (x.evidence) |y| if (try whole(&trial, y.write(&trial, s, item))) break :found true;
            if (x.checked) |y| if (try whole(&trial, y.write(&trial, s, item))) break :found true;
            for ([_]?flow.Family{ x.graph, x.graph_in_const }, [_]bool{ false, true }) |f, in_const| {
                if (f) |y| if (try whole(&trial, y.write(&trial, s, item, in_const))) break :found true;
            }
        } else false;
        if (!more) return null;
        var w: portable.Writer = .{ .a = arena.allocator(), .ts = db.types, .text = db.symbols };
        for (0..count) |j| {
            defer _ = scratch.reset(.{ .retain_with_limit = 1 << 20 });
            const item: u32 = @intCast(j);
            const found = (kept(db.position(try .init(@fromBackingInt(@as(u32, @intCast(i))), item)), db) orelse
                All{}).of(part);
            if (part == .checked) {
                if (found.checked orelse
                    if (old) |r| try r.miss(?checked.Checked.Kept, checked.Checked.Kept.read(r, s, item)) else null) |x|
                {
                    _ = try whole(&w, x.write(&w, s, item));
                }
            } else if (part == .contracts) {
                if (found.evidence orelse
                    if (old) |r| try r.miss(?contracts.Answer, contracts.Answer.read(r, s, item)) else null) |x|
                {
                    _ = try whole(&w, x.write(&w, s, item));
                }
            } else for ([_]?flow.Family{ found.graph, found.graph_in_const }, [_]bool{ false, true }) |f, in_const| {
                if (f orelse
                    if (old) |r| try r.miss(?flow.Family, flow.Family.read(r, s, item, in_const)) else null) |x|
                {
                    _ = try whole(&w, x.write(&w, s, item, in_const));
                }
            }
        }
        const can = try b.below(arena.allocator(), i);
        var mine: ArrayList(asked.Ask) = .empty;
        for (asks) |x| if (for (x.crates) |c| {
            if (!can[c]) break false;
        } else true) try mine.append(arena.allocator(), x.ask);
        if (!try whole(&w, writeAsks(&w, arena.allocator(), mine.items))) return null;
        w.above = sources.verdicts;
        const keys = try arena.allocator().alloc(Key, b.keys.len);
        for (keys, b.keys) |*to, k| to.* = k orelse @splat(0);
        for (w.crates.items) |c| if (b.keys[c] == null) return null;
        const bytes = try w.finish(key, keys);
        path.* = name(key);
        return try publication.stage(b.io, b.dir, path, &.{bytes}, .{ .kind = .private });
    }

    /// False for what names a function that the compiler made: it has no name for another program.
    fn whole(w: *portable.Writer, result: anyerror!void) !bool {
        result catch |err| {
            if (err != error.GapMadeItem) return err;
            w.failed = null;
            return false;
        };
        return true;
    }
};

const contract_shape = @import("../fast/shape.zig").all(&.{
    contracts.Answer,  portable.Row,                         portable.Header,
    []const asked.Ask, @import("../rust/types/ty.zig").Kind,
});
const shaped = @import("../fast/shape.zig").all(&(checked.Checked.Kept.squeezed ++
    flow.Family.squeezed ++
    .{ portable.Row, portable.Header, []const asked.Ask, @import("../rust/types/ty.zig").Kind }));

/// The number of no crate, so that a record which names it is refused.
const nobody = @backingInt(ids.Crate.made);

const All = struct {
    evidence: ?contracts.Answer = null,
    mapped: bool = false,
    checked: ?checked.Checked.Kept = null,
    graph: ?flow.Family = null,
    graph_in_const: ?flow.Family = null,

    fn has(x: All, part: Part) bool {
        return switch (part) {
            .checked => x.checked != null,
            .contracts => x.evidence != null,
            .graph => x.graph != null or x.graph_in_const != null,
        };
    }

    fn of(x: All, part: Part) All {
        return switch (part) {
            .checked => .{ .checked = x.checked },
            .contracts => .{ .evidence = x.evidence },
            .graph => .{ .graph = x.graph, .graph_in_const = x.graph_in_const },
        };
    }

    /// What this program made of it.
    fn fresh(x: All) ?All {
        var out: All = .{};
        if (!x.mapped) out.evidence = x.evidence;
        if (x.checked) |k| {
            if (k.from == null) {
                out.checked = k;
            }
        }
        inline for (.{ "graph", "graph_in_const" }) |field| {
            if (@field(x, field)) |f| {
                if (f.body.from == null) {
                    @field(out, field) = f;
                }
            }
        }
        return if (out.evidence == null and out.checked == null and out.graph == null and out.graph_in_const == null)
            null
        else
            out;
    }
};

/// The answers that nothing was refused for. `at` is the place of the item in `db`.
fn kept(at: usize, db: *const session.Database) ?All {
    var out: All = .{};
    if (db.memo.clean(.contracts, at)) |answer| {
        const evidence: *const contracts.Answer = @ptrCast(@alignCast(answer.body));
        if (evidence.findings.len != 0) out.evidence = evidence.*;
        out.mapped = answer.mapped;
    }
    inline for (.{ .checked, .graph, .graphInConst }, .{ "checked", "graph", "graph_in_const" }) |topic, field| {
        const answer = db.memo.clean(topic, at);
        if (answer) |x| {
            if (topic == .checked) switch (@as(*const checked.Checked, @ptrCast(@alignCast(x.body))).*) {
                .body => |b| out.checked = b,
                .faults, .refused => {},
            } else switch (@as(*const flow.Graph, @ptrCast(@alignCast(x.body))).*) {
                .family => |f| @field(out, field) = f,
                .fault, .refused => {},
            }
        }
    }
    return if (out.evidence == null and out.checked == null and out.graph == null and out.graph_in_const == null)
        null
    else
        out;
}

fn digest(pieces: []const []const u8) Key {
    var h = Blake3.init(.{});
    for (pieces) |x| {
        h.update(mem.asBytes(&@as(u64, x.len)));
        h.update(x);
    }
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn name(key: Key) [32]u8 {
    return std.fmt.bytesToHex(key[0..16].*, .lower);
}

/// The files in `home` for a program of the tests.
fn shelf(a: A, p: *@import("../rust/tests/portable.zig").Program, home: []const u8) !Bodies {
    const own = try a.alloc(?Key, p.keys.len - 1);
    for (own, p.keys[1..]) |*to, k| to.* = k;
    return .open(a, std.testing.allocator, std.testing.io, home, &p.db, 1, @splat(9), own, .{}, &p.front);
}

test "rust.portable a file on disk gives the bodies back, and a flipped byte costs only the check" {
    const t = std.testing;
    const Program = @import("../rust/tests/portable.zig").Program;
    const filler = @import("../rust/tests/portable.zig").filler;
    const plain = @import("../rust/tests/portable.zig").plain;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Once = struct {
        bytes: []const u8,
        made: u32,
        wrote: Bodies.Kept,
        refused: ?anyerror,
        missed: u32,
        names: [Bodies.plain_parts.len][32]u8,
    };
    const once = struct {
        fn run(x: A, at: []const u8, before: ?[]const u8) !Once {
            const p: *Program = try .init(x, before, plain);
            var b = try shelf(x, p, at);
            defer b.close();
            const i = @backingInt(p.middle.options.id);
            const bytes = try p.file(x);
            const made = p.db.memo.bodies.load(.monotonic);
            var missed: u32 = 0;
            for (p.db.records[i]) |record| {
                if (record) |r| {
                    missed += r.missed.load(.monotonic);
                }
            }
            return .{
                .bytes = bytes,
                .made = made,
                .missed = missed,
                .wrote = try b.keep(t.allocator, .{}),
                .refused = b.refusal(i),
                .names = b.paths(i),
            };
        }
    }.run;
    const first = try once(a, home, null);
    try t.expect(first.made != 0 and first.wrote.files == 2);
    // Another program, where the crate has another number.
    const again = try once(a, home, filler);
    try t.expectEqualSlices(u8, first.bytes, again.bytes);
    try t.expectEqual(0, again.made);
    try t.expectEqual(0, again.wrote.files);

    const dir = try tmp.dir.openDir(t.io, ".blaze/store/bodies-1", .{});
    defer dir.close(t.io);
    for (&first.names) |*path| {
        const sound = try dir.readFileAlloc(t.io, path, a, .unlimited);
        var tables: usize = 0;
        var inside: usize = 0;
        for (0..24) |n| {
            const torn = try a.dupe(u8, sound);
            const at = n * (sound.len - 1) / 23;
            torn[at] ^= 0x10;
            try dir.writeFile(t.io, .{ .sub_path = path, .data = torn });
            errdefer debug.print("byte {d} of {d} in {s}\n", .{ at, sound.len, path });
            const got = try once(a, home, filler);
            try t.expectEqualSlices(u8, first.bytes, got.bytes);
            // Whoever finds the damage makes what it hit, and writes the file whole again.
            try t.expect(got.made != 0 and got.wrote.files == 1);
            try t.expect(got.refused != null or got.made < first.made);
            if (got.refused != null) tables += 1 else inside += 1;
            const healed = try once(a, home, null);
            try t.expectEqual(0, healed.made);
            try t.expectEqualSlices(u8, first.bytes, healed.bytes);
        }
        try t.expect(tables != 0 and inside != 0);

        // What a compiler with other types would write under this name: every sum is right and nothing fits.
        if (!@import("../fast/squeeze.zig").marked) continue;
        const strange = try a.alignedAlloc(u8, .@"8", sound.len);
        @memcpy(strange, sound);
        const head: *portable.Header = @ptrCast(strange.ptr);
        const at = head.plan();
        const rows: []portable.Row = @ptrCast(@alignCast(strange[at[5]..][0 .. head.rows * @sizeOf(portable.Row)]));
        for (rows, 0..) |*x, n| {
            if (x.topic != .asked) {
                const bytes = strange[at[6]..][@intCast(x.at)..][0..x.len];
                // The mark of what is read at once, and in every other row that of what its readers open later.
                bytes[if (n % 2 == 0) 0 else x.front] ^= 0x10;
                x.sum = portable.Sum.hash(x.at, bytes);
            }
        }
        head.sum = portable.Sum.hash(0, strange[8..at[6]]);
        try dir.writeFile(t.io, .{ .sub_path = path, .data = strange });
        const got = try once(a, home, filler);
        try t.expectEqualSlices(u8, first.bytes, got.bytes);
        try t.expectEqual(null, got.refused);
        try t.expect(got.missed != 0);
        try t.expect(got.made != 0 and got.made < first.made);
        try t.expectEqual(1, got.wrote.files);
        const healed = try once(a, home, null);
        try t.expectEqual(0, healed.made + healed.missed);
        try t.expectEqualSlices(u8, first.bytes, healed.bytes);
    }
}

test "rust.portable a file whose bytes did not reach the disk before its name is refused and made again" {
    const t = std.testing;
    const fixture = @import("../rust/tests/portable.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Once = struct {
        refused: ?anyerror,
        made: u32,
        files: usize,
        names: [Bodies.plain_parts.len][32]u8,
        bytes: []const u8,
    };
    const once = struct {
        fn run(x: A, at: []const u8) !Once {
            const p: *fixture.Program = try .init(x, null, fixture.plain);
            var b = try shelf(x, p, at);
            defer b.close();
            const i = @backingInt(p.middle.options.id);
            const bytes = try p.file(x);
            const made = p.db.memo.bodies.load(.monotonic);
            return .{
                .refused = b.refusal(i),
                .made = made,
                .files = (try b.keep(t.allocator, .{})).files,
                .names = b.paths(i),
                .bytes = bytes,
            };
        }
    }.run;
    const first = try once(a, home);
    const dir = try tmp.dir.openDir(t.io, ".blaze/store/bodies-1", .{});
    defer dir.close(t.io);
    for (&first.names) |*path| {
        const sound = try dir.readFileAlloc(t.io, path, a, .unlimited);
        // After the power comes back the rename can be there with none of the bytes, with the first ones, or with the
        // whole length and zeros where blocks were not written.
        const Lost = struct { len: usize, zeros: usize };
        const n = sound.len;
        for ([_]Lost{
            .{ .len = 0, .zeros = 0 },         .{ .len = 7, .zeros = 7 }, .{ .len = n / 2, .zeros = n / 2 },
            .{ .len = n - 1, .zeros = n - 1 }, .{ .len = n, .zeros = 0 }, .{ .len = n, .zeros = n / 2 },
            .{ .len = n, .zeros = n - 64 },
        }) |lost| {
            errdefer debug.print("{d} bytes, zeros from {d}, of {d}\n", .{ lost.len, lost.zeros, n });
            const torn = try a.dupe(u8, sound[0..lost.len]);
            @memset(torn[lost.zeros..], 0);
            try dir.writeFile(t.io, .{ .sub_path = path, .data = torn });
            const got = try once(a, home);
            // Zeros after the tables cost only the bodies that they hit.
            if (lost.zeros < n / 4 or lost.len < n) {
                try t.expectEqual(error.TornRecord, got.refused orelse error.NotRefused);
                try t.expect(got.made != 0 and got.made < first.made);
            } else try t.expect(got.made != 0);
            try t.expectEqual(1, got.files);
            try t.expectEqualSlices(u8, first.bytes, got.bytes);
            const healed = try once(a, home);
            try t.expect(healed.refused == null and healed.made == 0 and healed.files == 0);
            try t.expectEqualSlices(u8, first.bytes, healed.bytes);
        }
    }
}

test "rust.portable a mapped file can be replaced and removed, and its reader keeps the old bytes" {
    const t = std.testing;
    const fixture = @import("../rust/tests/portable.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    // A file with half of the bodies.
    const one: *fixture.Program = try .init(a, null, fixture.plain);
    var first = try shelf(a, one, home);
    defer first.close();
    try one.check(a, 0);
    try t.expectEqual(2, (try first.keep(t.allocator, .{})).files);
    const i = @backingInt(one.middle.options.id);
    const path = first.paths(i)[0];
    // Two programs map it. One finds the rest and writes over the file that both have open.
    const reader: *fixture.Program = try .init(a, null, fixture.plain);
    var old = try shelf(a, reader, home);
    defer old.close();
    const mapped = old.maps[Bodies.place(i, .checked)].?.memory;
    const before = try a.dupe(u8, mapped);
    const writer: *fixture.Program = try .init(a, null, fixture.plain);
    {
        var b = try shelf(a, writer, home);
        defer b.close();
        try t.expect(b.maps[Bodies.place(i, .checked)] != null);
        _ = try writer.file(a);
        try t.expectEqual(2, (try b.keep(t.allocator, .{})).files);
    }
    const after = try old.dir.readFileAlloc(t.io, &path, a, .unlimited);
    try t.expect(!mem.eql(u8, before, after));
    try t.expectEqualSlices(u8, before, mapped);
    // The new one goes while a third program has it mapped.
    const last: *fixture.Program = try .init(a, null, fixture.plain);
    var new = try shelf(a, last, home);
    defer new.close();
    try Bodies.remove(t.io, new.dir, &path);
    // Windows may keep it until nobody maps it.
    if (@import("builtin").os.tag != .windows) try t.expectError(error.FileNotFound, new.dir.access(t.io, &path, .{}));
    try t.expectEqualSlices(u8, after, new.maps[Bodies.place(i, .checked)].?.memory);
    // Both still give what they had.
    const whole = try (try fixture.Program.init(a, null, fixture.plain)).file(a);
    try t.expectEqualSlices(u8, whole, try reader.file(a));
    try t.expectEqualSlices(u8, whole, try last.file(a));
    try t.expectEqual(0, last.db.memo.bodies.load(.monotonic));
}

test "rust.portable two writers and a killed one leave a whole file at every step" {
    const t = std.testing;
    const fixture = @import("../rust/tests/portable.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Step = enum { stage, replace, die };
    const Move = struct { who: u1, step: Step };
    const orders = [_][]const Move{
        &.{
            .{ .who = 0, .step = .stage },   .{ .who = 0, .step = .replace }, .{ .who = 1, .step = .stage },
            .{ .who = 1, .step = .replace },
        },
        &.{
            .{ .who = 0, .step = .stage },   .{ .who = 1, .step = .stage }, .{ .who = 0, .step = .replace },
            .{ .who = 1, .step = .replace },
        },
        &.{
            .{ .who = 0, .step = .stage },   .{ .who = 1, .step = .stage }, .{ .who = 1, .step = .replace },
            .{ .who = 0, .step = .replace },
        },
        &.{
            .{ .who = 0, .step = .stage },   .{ .who = 0, .step = .die }, .{ .who = 1, .step = .stage },
            .{ .who = 1, .step = .replace },
        },
        &.{
            .{ .who = 0, .step = .stage }, .{ .who = 1, .step = .stage }, .{ .who = 1, .step = .replace },
            .{ .who = 0, .step = .die },
        },
        &.{ .{ .who = 0, .step = .stage }, .{ .who = 0, .step = .die } },
    };
    for (orders) |order| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        // Both start before there is a file, and each checks other bodies.
        var programs: [2]*fixture.Program = undefined;
        var stores: [2]Bodies = undefined;
        var made: [2][]const u8 = undefined;
        for (&programs, &stores, 0..) |*p, *b, half| {
            p.* = try .init(a, if (half == 0) null else fixture.filler, fixture.plain);
            b.* = try shelf(a, p.*, home);
            try p.*.check(a, @intCast(half));
        }
        defer for (&stores) |*b| b.close();
        var tmps: [2]Io.File.Atomic = undefined;
        var places: [2][32]u8 = undefined;
        var last: ?[]const u8 = null;
        const path = stores[0].paths(@backingInt(programs[0].middle.options.id))[0];
        for (order) |move| {
            const b = &stores[move.who];
            switch (move.step) {
                .stage => {
                    tmps[move.who] = (try b.stage(
                        t.allocator,
                        (try b.listed(a)).?,
                        @backingInt(programs[move.who].middle.options.id),
                        .checked,
                        &places[move.who],
                    )).?;
                    made[move.who] = try b.dir.readFileAlloc(
                        t.io,
                        &std.fmt.hex(tmps[move.who].file_basename_hex),
                        a,
                        .unlimited,
                    );
                },
                .replace => {
                    try publication.replace(t.io, &tmps[move.who], false);
                    tmps[move.who].deinit(t.io);
                    last = made[move.who];
                },
                // Its file stays, as nobody runs `deinit`.
                .die => tmps[move.who].file.close(t.io),
            }
            const now = b.dir.readFileAlloc(t.io, &path, a, .unlimited) catch |err|
                if (err == error.FileNotFound) null else return err;
            if (last) |bytes| try t.expectEqualSlices(u8, bytes, now.?) else try t.expect(now == null);
        }
        const p: *fixture.Program = try .init(a, null, fixture.plain);
        var b = try shelf(a, p, home);
        defer b.close();
        for (b.refused) |err| try t.expect(err == null);
        try t.expectEqualSlices(u8, try (try fixture.Program.init(a, null, fixture.plain)).file(a), try p.file(a));
        try t.expect(p.db.memo.bodies.load(.monotonic) != 0);
        try t.expectEqual(2, (try b.keep(t.allocator, .{})).files);
    }
}

test "rust.portable the store drops what was not used for longest and what killed writers left" {
    const t = std.testing;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const second = std.time.ns_per_s;
    const now: i96 = 1_000_000 * second;
    const files = [_]struct { name: []const u8, size: usize, age: i96, stays: bool }{
        .{ .name = "00000000000000000000000000000001", .size = 4 << 20, .age = 90_000, .stays = false },
        .{ .name = "00000000000000000000000000000002", .size = 1 << 20, .age = 80_000, .stays = false },
        .{ .name = "00000000000000000000000000000003", .size = 3 << 20, .age = 7_000, .stays = true },
        .{ .name = "00000000000000000000000000000004", .size = 2 << 20, .age = 600, .stays = true },
        .{ .name = "00000000000000aa", .size = 10, .age = 4000, .stays = false },
        .{ .name = "00000000000000bb", .size = 10, .age = 60, .stays = true },
    };
    const zeros = try t.allocator.alloc(u8, 4 << 20);
    defer t.allocator.free(zeros);
    @memset(zeros, 0);
    for (files) |f| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = f.name, .data = zeros[0..f.size] });
        try Bodies.setTime(t.io, tmp.dir, f.name, .{ .new = .{ .nanoseconds = now - f.age * second } });
    }
    const disk: gc.Volume = .{ .total = 1 << 40, .free = 1 << 39 };
    // It fits, so only the old rest of a writer goes.
    try t.expectEqual(10 << 20, try Bodies.prune(t.io, tmp.dir, t.allocator, now, now, disk, 1 << 30));
    for (files) |f| {
        const there = if (tmp.dir.access(t.io, f.name, .{})) true else |_| false;
        try t.expectEqual(f.name.len == 32 or f.stays, there);
    }
    // Nor what the run that asks has used.
    try t.expectEqual(
        10 << 20,
        try Bodies.prune(t.io, tmp.dir, t.allocator, now, now - 100_000 * second, disk, 7 << 20),
    );
    try t.expectEqual(5 << 20, try Bodies.prune(t.io, tmp.dir, t.allocator, now, now, disk, 7 << 20));
    for (files) |f| {
        errdefer debug.print("{s}\n", .{f.name});
        const there = if (tmp.dir.access(t.io, f.name, .{})) true else |_| false;
        try t.expectEqual(f.stays, there);
    }
}

test "rust.portable a program that reads its own bodies from the files goes on with the same answers" {
    const t = std.testing;
    const fixture = @import("../rust/tests/portable.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const whole = try (try fixture.Program.init(a, null, fixture.plain)).file(a);
    // Without a key there is no file, so everything stays in memory.
    for ([_]bool{ true, false }) |named| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        const p: *fixture.Program = try .init(a, fixture.filler, fixture.plain);
        var b: Bodies = if (named)
            try shelf(a, p, home)
        else
            try .open(a, t.allocator, t.io, home, &p.db, 1, @splat(9), &.{}, .{}, null);
        defer b.close();
        try p.check(a, 0);
        // The check is not done with this crate.
        const none = try a.alloc(bool, b.keys.len);
        @memset(none, false);
        try t.expectEqual(0, (try b.pass(t.allocator, .{}, none)).files);
        var waits: usize = 0;
        for (b.past.fresh) |*x| waits += x.queryCapacity();
        try t.expect(waits != 0);
        // Nor does a pause after the first of a program's own crates say so.
        var relief: Bodies.Relief = try .init(&b, a, t.allocator, .{});
        relief.pause().call(&relief, &.{try .init(@fromBackingInt(@as(u32, @intCast(b.keys.len))), 0)});
        for (relief.done) |done| try t.expect(!done);
        try t.expectEqual(if (named) Bodies.plain_parts.len else 0, (try b.settle(t.allocator, .{})).files);
        for (b.past.fresh) |*x| try t.expectEqual(0, x.queryCapacity());
        const made = p.db.memo.bodies.load(.monotonic);
        try p.check(a, 0);
        try t.expectEqual(made, p.db.memo.bodies.load(.monotonic));
        // The rest comes while the first half is mapped, and the file that has both replaces it.
        try t.expectEqualSlices(u8, whole, try p.file(a));
        try t.expectEqual(if (named) Bodies.plain_parts.len else 0, (try b.settle(t.allocator, .{})).files);
        for (b.past.fresh) |*x| try t.expectEqual(0, x.queryCapacity());
        try t.expectEqualSlices(u8, whole, try p.file(a));
        try t.expectEqual(0, (try b.settle(t.allocator, .{})).files);
    }
}

test "rust.portable a compiler with other later stages asks them again, and refuses a file with another answer" {
    const t = std.testing;
    const fixture = @import("../rust/tests/portable.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |wrong| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        const first: *fixture.Program = try .init(a, null, fixture.plain);
        const i = @backingInt(first.middle.options.id);
        var made: Bodies = try shelf(a, first, home);
        defer made.close();
        const whole = try first.file(a);
        const asks = first.db.asked.list.items;
        // A body asks for the length of an array.
        const at = for (asks, 0..) |x, n| {
            if (x.outcome == .value and x.what != .held) break n;
        } else return error.NothingAsked;
        if (wrong) asks[at] = .{ .what = asks[at].what, .def = asks[at].def, .args = asks[at].args, .outcome = .open };
        try t.expectEqual(Bodies.plain_parts.len, (try made.keep(t.allocator, .{})).files);
        // From here on the files are those of another compiler.
        for (made.paths(i)) |path| {
            const bytes = try made.dir.readFileAllocOptions(t.io, &path, a, .unlimited, .@"8", null);
            const head: *portable.Header = @ptrCast(bytes.ptr);
            head.above = @splat(7);
            head.sum = portable.Sum.hash(0, bytes[8..head.plan()[6]]);
            try made.dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes });
        }
        // The second time nothing is asked.
        for (0..2) |n| {
            const p: *fixture.Program = try .init(a, fixture.filler, fixture.plain);
            var b = try shelf(a, p, home);
            defer b.close();
            const again = wrong and n == 0;
            const c = @backingInt(p.middle.options.id);
            errdefer debug.print("wrong {}, time {d}, made {d}\n", .{ wrong, n, p.db.memo.bodies.load(.monotonic) });
            try t.expectEqual(if (again) @as(?anyerror, error.OtherAnswer) else null, b.refusal(c));
            for (b.records[c][0..Bodies.plain_parts.len]) |r| try t.expectEqual(again, r == null);
            try t.expect(again or p.db.asked.list.items.len != 0);
            try t.expectEqualSlices(u8, whole, try p.file(a));
            try t.expectEqual(again, p.db.memo.bodies.load(.monotonic) != 0);
            try t.expectEqual(if (again) Bodies.plain_parts.len else 0, (try b.keep(t.allocator, .{})).files);
        }
    }
}

test "rust.portable a second check gets the value of a constant argument before it knows the body around it" {
    const t = std.testing;
    const Program = @import("../rust/tests/portable.zig").Program;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    // Only the check of `edges` says what type the argument has, and it needs the value.
    const source =
        \\#![no_core] use entry::*;
        \\struct Square; impl Square { const EDGES: usize = 4; fn filled<const N: usize>(n: i32) -> [i32; N] { [n; N] } }
        \\fn edges(n: i32) -> [i32; 4] { Square::filled::<{ Square::EDGES }>(n) }
    ;
    for (0..2) |step| {
        const p = try Program.init(a, null, source);
        var b = try shelf(a, p, home);
        defer b.close();
        var q = p.db.worker(a, 0);
        q.query_scratch = t.allocator;
        defer checked.release(&q);
        errdefer for (q.faults.items) |f| debug.print("{t} {s}\n", .{ f.state, p.front.symbols.get(f.reason) });
        try q.buildIndex();
        const own = p.front.crates.items[p.keys.len - 1];
        if (step == 0) {
            for (0..own.rows.len) |i| {
                const d: Def = try .init(own.options.id, @intCast(i));
                if (@import("../rust/check.zig").hasBody(own, d, q.kind(d))) {
                    try t.expect((try checked.checked(&q, d)).* == .body);
                }
            }
            _ = try b.keep(t.allocator, .{});
            continue;
        }
        // What was asked is known from the file, and the bodies are not.
        b.records[@backingInt(own.options.id)] = @splat(null);
        var arguments: usize = 0;
        for (try a.dupe(asked.Ask, p.db.asked.list.items)) |x| {
            if (q.kind(x.def) == .anon_const and q.column(x.def, .const_context) == .argument) arguments += 1;
            errdefer debug.print("{t} of {t} {d} was {t}\n", .{ x.what, q.kind(x.def), x.def.index, x.outcome });
            try t.expect(try Bodies.holds(&q, x));
        }
        try t.expect(arguments != 0);
        try t.expectEqual(0, q.faults.items.len);
    }
}

test "rust.portable losing law evidence leaves the checked body reusable" {
    const t = std.testing;
    const Program = @import("../rust/tests/portable.zig").Program;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for (0..3) |step| {
        const p = try Program.init(a, null, "#![no_core] #[blaze::law] fn identity(x: i32) -> bool { x != 7 }");
        var b = try shelf(a, p, home);
        defer b.close();
        var q = p.db.worker(a, 0);
        defer checked.release(&q);
        try q.buildIndex();
        const own = p.front.crates.items[p.keys.len - 1];
        const d = for (own.children(own.table.root)) |child| {
            if (q.kind(child) == .fn_) break child;
        } else return error.MissingItem;
        if (step == 2) b.records[d.crate][@backingInt(Part.contracts)] = null;
        const evidence = (try law(&q, d)) orelse return error.MissingEvidence;
        try t.expectEqualStrings("identity(7)", evidence.broken);
        const at = p.db.position(d);
        try t.expectEqual(step != 0, p.db.memo.clean(.checked, at).?.mapped);
        try t.expectEqual(step == 1, p.db.memo.clean(.contracts, at).?.mapped);
        if (step == 0) _ = try b.keep(t.allocator, .{});
    }
}
