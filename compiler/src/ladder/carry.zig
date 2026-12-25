//! Takes the code rows of a crate over from an earlier score, where a compiler with another `body/` or `flow/` gives
//! the code rung the same input. That rung is nine tenths of a score, and reads no more of those two than what goes
//! through `Database.Above`. So a `Watch` stands there and keeps the digest of every answer, by a name of the crate
//! that holds in every program. A crate keeps its rows when
//! - the sources of the code rung and all below it, but for `body/` and `flow/`, are the same (`Answers.id`);
//! - it is built from the same (`Watch.token`);
//! - every answer that its old rows can rest on is there again with the same digest.
//! What cannot be told is asked again, and a crate that cannot be told is scored again.
const std = @import("std");
const builtin = @import("builtin");
const rust = @import("../rust/mod.zig");
const ledger = @import("ledger.zig");
const verdicts = @import("../project/verdicts.zig");
const portable = @import("../rust/types/portable.zig");
const query = @import("../rust/types/query.zig");
const ty = @import("../rust/types/ty.zig");
const graphs = @import("../rust/flow/stored.zig");
const bodies = @import("../rust/body/stored.zig");
const sources = @import("sources");
const Keys = @import("keys.zig").Keys;
const Result = @import("names.zig").Result;
const Lock = @import("../fast/sync.zig").Lock;
const Database = @import("../rust/session.zig").Database;
const Above = Database.Above;
const Worker = Database.Worker;
const Def = rust.ids.Def;
const Blake3 = std.crypto.hash.Blake3;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
pub const Key = verdicts.Key;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const heap = std.heap;
const mem = std.mem;

/// `keeps` and `constant` follow from these.
pub const Topic = enum(u3) { checked, graph, graph_in_const, revealed, closures, opaques, held, errors };

/// One answer about one item of a crate.
pub const What = packed struct(u32) {
    topic: Topic,
    _: u8 = 0,
    item: u21,
};

/// Never the digest of an answer: two programs disagree, or it was not final. It is equal to nothing.
const unknown: u64 = 0;

/// One answer in the file that the workers of a score leave for their parent.
const Row = extern struct { crate: Key, what: u32, _: u32 = 0, digest: u64 };

/// What all programs of a process were told, and the answers of an earlier score.
pub const Answers = struct {
    a: A,
    io: Io,
    file: ?Io.File,
    end: u64 = 0,
    /// Names all that the code rung reads besides the answers and the crates.
    id: Key,
    /// The base of the names of the library's crates.
    library: Key,
    old: ?Old,
    lock: Lock = .{},
    crates: AutoHashMapUnmanaged(Key, u32) = .empty,
    known: AutoHashMapUnmanaged(packed struct(u64) { what: What, crate: u32 }, u64) = .empty,
    /// Not in the file yet.
    fresh: std.ArrayList(Row) = .empty,
    /// The name of a build, by its key in a plan.
    names: AutoHashMapUnmanaged([16]u8, Key) = .empty,

    /// `at`: where the answers go. An earlier worker of the same score can have left some there.
    pub fn init(a: A, io: Io, at: ?S, library: []const *const rust.names.Crate, target: S, old: ?Old) !Answers {
        var h = Blake3.init(.{});
        for (library) |c| h.update(&verdicts.content(c));
        const base = end(&h);
        h = .init(.{});
        h.update(&sources.code);
        h.update(&base);
        h.update(builtin.zig_version_string);
        h.update(target);
        const id = end(&h);
        var out: Answers = .{
            .a = a,
            .io = io,
            .file = null,
            .id = id,
            .library = base,
            .old = if (old) |x| if (mem.eql(u8, &x.id, &id)) x else null else null,
        };
        if (at) |path| {
            const file = try Io.Dir.cwd().createFile(io, path, .{ .read = true, .truncate = false });
            const len = try file.length(io);
            // A worker can have died in the middle of a row.
            out.end = if (len < @sizeOf(Key)) @sizeOf(Key) else len - (len - @sizeOf(Key)) % @sizeOf(Row);
            try file.writePositionalAll(io, &id, 0);
            out.file = file;
        }
        return out;
    }

    pub fn close(s: *Answers) void {
        if (s.file) |f| f.close(s.io);
    }

    fn put(s: *Answers, crate: Key, what: What, digest: u64) A.Error!void {
        s.lock.lock();
        defer s.lock.unlock();
        const number = try s.crates.getOrPutValue(s.a, crate, s.crates.count());
        const slot = try s.known.getOrPut(s.a, .{ .what = what, .crate = number.value_ptr.* });
        if (slot.found_existing and (slot.value_ptr.* == digest or slot.value_ptr.* == unknown)) return;
        const now = if (slot.found_existing) unknown else digest;
        slot.value_ptr.* = now;
        try s.fresh.append(s.a, .{ .crate = crate, .what = @bitCast(what), .digest = now });
    }

    fn get(s: *Answers, crate: Key, what: What) ?u64 {
        s.lock.lock();
        defer s.lock.unlock();
        return s.known.get(.{ .what = what, .crate = s.crates.get(crate) orelse return null });
    }

    /// Before the rows of a crate that rests on them are kept.
    pub fn flush(s: *Answers) !void {
        const file = s.file orelse return;
        s.lock.lock();
        defer s.lock.unlock();
        const bytes = mem.sliceAsBytes(s.fresh.items);
        try file.writePositionalAll(s.io, bytes, s.end);
        s.end += bytes.len;
        s.fresh.clearRetainingCapacity();
    }

    /// By number: a name of each crate that says what it was built from, down to what its macros gave.
    fn nameAll(
        s: *Answers,
        a: A,
        plan: *const rust.session.Plan,
        keys: []const rust.session.Key,
        crates: []const *const rust.names.Crate,
        first: usize,
    ) ![]const Key {
        const out = try a.alloc(Key, crates.len);
        // A session can have numbers that stand for no crate of this plan. Nobody asks about those.
        @memset(out, @splat(0));
        for (out[0..first], 0..) |*to, i| to.* = s.libraryName(i);
        const by_unit = try a.alloc(Key, plan.units.len);
        for (plan.built, keys, by_unit, plan.units) |built, key, *mine, unit| {
            const c = built orelse {
                // Nobody who is built has it either.
                mine.* = @splat(0);
                continue;
            };
            mine.* = blk: {
                {
                    s.lock.lock();
                    defer s.lock.unlock();
                    if (s.names.get(key)) |known| break :blk known;
                }
                var h = Blake3.init(.{});
                h.update(&key);
                h.update(&verdicts.content(c));
                for (unit.dependencies) |dep| h.update(&by_unit[dep.unit]);
                const made = end(&h);
                s.lock.lock();
                defer s.lock.unlock();
                try s.names.put(s.a, key, made);
                break :blk made;
            };
            const n = @backingInt(c.options.id);
            if (n >= first) out[n] = mine.*;
        }
        return out;
    }

    fn libraryName(s: *const Answers, i: usize) Key {
        var h = Blake3.init(.{});
        h.update(&s.library);
        h.update(mem.asBytes(&mem.nativeToLittle(u64, i)));
        return end(&h);
    }

    /// Of the library itself, whose crates are `n`.
    pub fn watchLibrary(s: *Answers, a: A, n: usize) !*Watch {
        const names = try a.alloc(Key, n);
        for (names, 0..) |*to, i| to.* = s.libraryName(i);
        return s.stand(a, names);
    }

    pub fn watch(
        s: *Answers,
        a: A,
        plan: *const rust.session.Plan,
        keys: []const rust.session.Key,
        crates: []const *const rust.names.Crate,
        first: usize,
    ) !*Watch {
        return s.stand(a, try s.nameAll(a, plan, keys, crates, first));
    }

    fn stand(s: *Answers, a: A, names: []const Key) !*Watch {
        const w = try a.create(Watch);
        w.* = .{ .answers = s, .names = names };
        return w;
    }
};

fn end(h: *Blake3) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

/// The answers of a finished score, as its ledger holds them.
pub const Old = struct {
    id: Key,
    of: AutoHashMapUnmanaged(Key, []const One),

    const One = extern struct { what: u32, low: u32, high: u32 };
    const Head = extern struct { id: Key, crates: u64 };
    const Crate = extern struct { name: Key, rows: u64 };

    /// Null for a ledger without answers. `bytes` stay.
    pub fn open(a: A, bytes: S) !?Old {
        if (bytes.len == 0) return null;
        if (bytes.len < @sizeOf(Head)) return error.InvalidLedger;
        const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
        var rest = bytes[@sizeOf(Head)..];
        if (head.crates > rest.len / @sizeOf(Crate)) return error.InvalidLedger;
        const crates = rest[0 .. @as(usize, @intCast(head.crates)) * @sizeOf(Crate)];
        rest = rest[crates.len..];
        var out: Old = .{ .id = head.id, .of = .empty };
        var at: usize = 0;
        while (at != crates.len) : (at += @sizeOf(Crate)) {
            const crate = mem.bytesToValue(Crate, crates[at..][0..@sizeOf(Crate)]);
            if (crate.rows > rest.len / @sizeOf(One)) return error.InvalidLedger;
            const rows = try a.alloc(One, @intCast(crate.rows));
            const part = rest[0 .. rows.len * @sizeOf(One)];
            @memcpy(mem.sliceAsBytes(rows), part);
            rest = rest[part.len..];
            const slot = try out.of.getOrPut(a, crate.name);
            if (slot.found_existing) return error.InvalidLedger;
            slot.value_ptr.* = rows;
        }
        if (rest.len != 0) return error.InvalidLedger;
        return out;
    }

    /// For the ledger: what the workers of a score left in their file.
    pub fn pack(a: A, file: S) !S {
        if (file.len < @sizeOf(Key)) return "";
        var known: std.AutoArrayHashMapUnmanaged(Key, std.AutoArrayHashMapUnmanaged(u32, u64)) = .empty;
        var at: usize = @sizeOf(Key);
        while (at + @sizeOf(Row) <= file.len) : (at += @sizeOf(Row)) {
            const row = mem.bytesToValue(Row, file[at..][0..@sizeOf(Row)]);
            const crate = try known.getOrPutValue(a, row.crate, .empty);
            const slot = try crate.value_ptr.getOrPut(a, row.what);
            slot.value_ptr.* = if (slot.found_existing and slot.value_ptr.* != row.digest) unknown else row.digest;
        }
        var out: std.ArrayList(u8) = .empty;
        const head: Head = .{ .id = file[0..@sizeOf(Key)].*, .crates = known.count() };
        try out.appendSlice(a, mem.asBytes(&head));
        for (known.keys(), known.values()) |name, *rows| {
            const crate: Crate = .{ .name = name, .rows = rows.count() };
            try out.appendSlice(a, mem.asBytes(&crate));
        }
        for (known.values()) |*rows| {
            for (rows.keys(), rows.values()) |what, digest| {
                const one: One = .{ .what = what, .low = @truncate(digest), .high = @truncate(digest >> 32) };
                try out.appendSlice(a, mem.asBytes(&one));
            }
        }
        return out.items;
    }

    /// Whether the score that left `file` can take anything over from the ledger with `bytes`.
    pub fn serves(bytes: S, file: S) bool {
        return bytes.len >= @sizeOf(Key) and
            file.len >= @sizeOf(Key) and
            mem.eql(u8, bytes[0..@sizeOf(Key)], file[0..@sizeOf(Key)]);
    }
};

/// Stands between one database and `mono.above`.
pub const Watch = struct {
    // Forward every query except the answers this ledger watches.
    above: Above = blk: {
        var hooks = real;
        hooks.checked = &checked;
        hooks.graph = &graph;
        hooks.closures = &closures;
        hooks.opaques = &opaques;
        hooks.held = &held;
        hooks.revealed = &revealed;
        hooks.errors = &errors;
        break :blk hooks;
    },
    answers: *Answers,
    /// By the number of the crate.
    names: []const Key,

    const real = @import("../rust/mono/mod.zig").above;

    fn of(q: *Worker) *Watch {
        const at: *const Watch = @fieldParentPtr("above", q.db.above.?);
        return @constCast(at);
    }

    fn checked(q: *Worker, d: Def) query.Error!query.Stored {
        const out = real.checked(q, d) catch |err| return refuse(q, d, .checked, err);
        try note(q, d, .checked, out);
        return out;
    }

    fn graph(q: *Worker, d: Def, in_const: bool) query.Error!query.Stored {
        const topic: Topic = if (in_const) .graph_in_const else .graph;
        const out = real.graph(q, d, in_const) catch |err| return refuse(q, d, topic, err);
        try note(q, d, topic, out);
        return out;
    }

    fn closures(q: *Worker, d: Def) query.Error![]const query.Closure {
        const out = real.closures(q, d) catch |err| return refuse(q, d, .closures, err);
        try note(q, d, .closures, out);
        return out;
    }

    fn opaques(q: *Worker, d: Def) query.Error![]const Def {
        const out = real.opaques(q, d) catch |err| return refuse(q, d, .opaques, err);
        try note(q, d, .opaques, out);
        return out;
    }

    fn held(q: *Worker, d: Def) query.Error![]const query.Held {
        const out = real.held(q, d) catch |err| return refuse(q, d, .held, err);
        try note(q, d, .held, out);
        return out;
    }

    fn revealed(q: *Worker, d: Def) query.Error!ty.Ty {
        const out = real.revealed(q, d) catch |err| return refuse(q, d, .revealed, err);
        try note(q, d, .revealed, out);
        return out;
    }

    fn errors(q: *Worker, d: Def) query.Error!ty.Ty {
        const out = real.errors(q, d) catch |err| return refuse(q, d, .errors, err);
        try note(q, d, .errors, out);
        return out;
    }

    /// The reader learns of the fault itself.
    const Why = struct { def: Def, state: rust.state.State, reason: rust.ids.Symbol };

    fn why(f: anytype) ?Why {
        const x = f orelse return null;
        return .{ .def = x.def, .state = x.state, .reason = x.reason };
    }

    fn refuse(q: *Worker, d: Def, topic: Topic, err: query.Error) query.Error {
        if (err == error.OutOfMemory) return err;
        // Whether there is a cycle depends on who asks first.
        try note(
            q,
            d,
            topic,
            if (err == error.Cycle) null else Refusal{ .err = @errorName(err), .cause = null, .why = why(q.why) },
        );
        return err;
    }

    const Refusal = struct { err: S, cause: ?Why, why: ?Why };

    /// `answer`: null when it can be another one the next time.
    fn note(q: *Worker, d: Def, topic: Topic, answer: anytype) A.Error!void {
        const w = of(q);
        const what: What = .{ .topic = topic, .item = d.index };
        const digest = if (@TypeOf(answer) == @TypeOf(null))
            unknown
        else
            digestOf(q, answer, w.names) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                // It names something that has no name outside this program, or cannot be read again.
                else => unknown,
            };
        try w.answers.put(w.names[d.crate], what, digest);
    }

    fn digestOf(q: *Worker, answer: anytype, names: []const Key) anyerror!u64 {
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var w: portable.Writer = .{ .a = a, .ts = q.db.types, .text = q.db.symbols };
        const T = @TypeOf(answer);
        if (T == query.Stored) {
            if (!answer.final) return unknown;
            switch (answer.kind) {
                .checked => switch (@as(*const bodies.Checked, @ptrCast(@alignCast(answer.body))).*) {
                    .body => |*b| {
                        // Such a body gets a graph for each instance, and that work of `flow/` leaves no answer here.
                        if (b.unrolled != 0) return unknown;
                        try value(&w, a, b.outside());
                    },
                    .faults => |f| try value(&w, a, f),
                    .refused => |r| try value(&w, a, refusal(r)),
                },
                .contracts => try value(
                    &w,
                    a,
                    @as(*const @import("../rust/flow/contracts.zig").Answer, @ptrCast(@alignCast(answer.body))).*,
                ),
                .graph => switch (@as(*const graphs.Graph, @ptrCast(@alignCast(answer.body))).*) {
                    .family => |*f| try (try plain(a, f)).write(&w, a, 0, false),
                    .fault => |f| try value(&w, a, f),
                    .refused => |r| try value(&w, a, refusal(r)),
                },
            }
        } else if (T == ?Refusal or T == Refusal) {
            try value(&w, a, answer);
        } else if (T == ty.Ty) {
            try value(&w, a, answer);
        } else for (answer) |one| try value(&w, a, one);
        // An answer with a cause: who reads it can fail and name that.
        if (why(q.why)) |x| try value(&w, a, x);
        const h = std.hash.Wyhash.hash(0, try w.finish(@splat(0), names));
        return if (h == unknown) 1 else h;
    }

    fn refusal(r: bodies.Checked.Refused) Refusal {
        return .{ .err = @errorName(r.err), .cause = why(r.cause), .why = why(r.why) };
    }

    fn value(w: *portable.Writer, a: A, x: anytype) !void {
        var b = w.bytes(a);
        // The type too: a fault is no body that has the same bytes.
        try b.bytes.appendSlice(a, @typeName(@TypeOf(x)));
        try b.one(@TypeOf(x), &x);
        try w.row(@intCast(w.rows.items.len), .asked, &.{b.bytes.items});
    }

    /// Without the stored questions. They follow from the columns, by code that is in `Answers.id`, and only a body
    /// with more than one instance has them.
    fn plain(a: A, f: *const graphs.Family) !graphs.Family {
        const children = try a.alloc(graphs.Stored, f.children.len);
        for (children, f.children) |*to, *from| to.* = try unasked(a, from);
        return .{ .body = try unasked(a, &f.body), .children = children, .sure = f.sure };
    }

    fn unasked(a: A, s: *const graphs.Stored) !graphs.Stored {
        const promoted = try a.alloc(*const graphs.Stored, s.promoted.len);
        for (promoted, s.promoted) |*to, from| {
            const own = try a.create(graphs.Stored);
            own.* = from.*;
            own.questions = null;
            to.* = own;
        }
        var out = s.*;
        out.questions = null;
        out.promoted = promoted;
        return out;
    }

    /// Of what the crates of `r` are built. Never 0.
    pub fn token(w: *const Watch, targets: []const ?*Result, r: *const Result) u64 {
        var h = std.hash.Wyhash.init(0);
        for (targets, w.names) |target, name| if (target == r) h.update(&name);
        return @max(1, h.final());
    }

    /// Gives `r` the code rows of `r.before`, unless one of them can be another now. After the rungs before that one.
    pub fn carry(w: *Watch, q: *Worker, keep: A, r: *Result, keys: *Keys) !bool {
        const before = r.before orelse return false;
        const old = &(w.answers.old orelse return false);
        const cell = before.cells.get(.code);
        if (before.built == 0 or
            before.built != r.built or
            before.age != 0 or
            before.system.len != 0 or
            !cell.measured)
        {
            return false;
        }
        // Flow makes graphs for the instances of such a program.
        if (q.db.obligations) return false;
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var made: AutoHashMapUnmanaged(u64, void) = .empty;
        for (before.rows.ok.getPtrConst(.code).items) |key| try made.put(a, key, {});
        for (before.rows.bad.items) |row| if (row.rung == .code) try made.put(a, row.key, {});
        const current = q.current;
        defer q.current = current;
        for (w.names, 0..) |name, n| {
            const rows = old.of.get(name) orelse continue;
            // Whose closures have code, which is made from the graph of their owner.
            var owners: ?std.DynamicBitSetUnmanaged = null;
            for (rows) |row| {
                const was = @as(u64, row.high) << 32 | row.low;
                const what: What = @bitCast(row.what);
                if (what.item >= q.db.crates.unkept[n].rows.len or @backingInt(what.topic) > @backingInt(Topic.held)) {
                    return error.InvalidLedger;
                }
                if (was != unknown) if (w.answers.get(name, what)) |is| if (is == was) continue;
                const d = try Def.init(@fromBackingInt(@as(u32, @intCast(n))), what.item);
                if (what.topic == .graph and !everywhere(q, d) and !made.contains(try keys.of(d))) {
                    if (owners == null) owners = try ownersOf(a, q, @intCast(n), &made, keys);
                    if (!owners.?.isSet(what.item)) continue;
                }
                if (was == unknown) return false;
                try ask(q, d, what.topic);
                if (w.answers.get(name, what) != was) return false;
            }
        }
        const ok = r.rows.ok.getPtr(.code);
        try ok.appendSlice(keep, before.rows.ok.getPtrConst(.code).items);
        for (before.rows.bad.items) |row| if (row.rung == .code) try r.rows.bad.append(keep, row);
        for (before.costs.items) |cost| if (cost.rung == .code) try r.costs.append(keep, cost);
        r.code.add(.{
            .total = @intCast(cell.total),
            .ns = cell.ns,
            .instructions = cell.instructions,
            .stats = .{ .count = cell.done },
        });
        return true;
    }

    /// Whether code can rest on the graph of `d` without an instance of `d`: a constant's evaluation leaves no row, and
    /// a future can be dropped by who only knows its type.
    fn everywhere(q: *Worker, d: Def) bool {
        return switch (q.kind(d)) {
            .fn_, .assoc_fn => suspends(q, d) or graphs.constant(q, d) catch true,
            else => true,
        };
    }

    fn suspends(q: *Worker, d: Def) bool {
        return switch (q.node(d)) {
            .item_fn => |f| f.flags.is_async or f.flags.is_gen,
            .expr_closure => |f| f.flags.is_async or f.flags.is_gen,
            // An `async` or `gen` block, or something that is no source of a closure.
            else => true,
        };
    }

    /// By the item's index: whose closures have code of their own, or are futures.
    fn ownersOf(
        a: A,
        q: *Worker,
        n: u32,
        made: *const AutoHashMapUnmanaged(u64, void),
        keys: *Keys,
    ) !std.DynamicBitSetUnmanaged {
        const rows = q.db.crates.unkept[n].rows;
        var out: std.DynamicBitSetUnmanaged = try .initEmpty(a, rows.len);
        for (rows.items(.kind), 0..) |kind, i| {
            if (kind != .closure) continue;
            const d = try Def.init(@fromBackingInt(n), @intCast(i));
            if (!suspends(q, d) and !made.contains(try keys.of(d))) continue;
            var owner = d;
            while (q.kind(owner) == .closure) owner = q.parent(owner) orelse break;
            out.set(owner.index);
        }
        return out;
    }

    fn errorOf(answer: anytype) ?anyerror {
        return if (answer) |_| null else |err| err;
    }

    /// What it says is kept on the way.
    fn ask(q: *Worker, d: Def, topic: Topic) A.Error!void {
        q.current = d.owner();
        const refused: ?anyerror = switch (topic) {
            .checked => errorOf(q.checked(d)),
            .graph => errorOf(q.graph(d)),
            .graph_in_const => errorOf(q.graphInConst(d)),
            .revealed => errorOf(q.revealed(d)),
            .errors => errorOf(q.errorSet(d)),
            .closures => errorOf(q.closures(d)),
            .opaques => errorOf(q.opaques(d)),
            .held => errorOf(q.suspended(d)),
        };
        if (refused) |err| if (err == error.OutOfMemory) return error.OutOfMemory;
    }
};

test "rust.session code rows are taken over only while every answer behind them is the same" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const items = @import("items.zig");
    const source =
        "#[lang=\"sized\"] trait Sized {} #[lang=\"copy\"] trait Copy {} const N: i32 = 3; pub fn top() -> i32 { leaf(N) } fn leaf(x: i32) -> i32 { x } pub fn alone<T>(_: &T) {}";
    const Source = struct {
        fn read(_: A, file: S) !S {
            return if (mem.eql(u8, file, "lib")) source else error.FileNotFound;
        }
    };
    const names = [_]Key{@splat(7)};
    var id: ?Key = null;
    var kept: S = "";
    var full: ledger.Root = .{ .dir = "/x" };
    // The first makes what the others start from. Then nothing changed; the graph of an instance did; the graph of a
    // function without code did; a constant's did; an answer was not final; the code rung or the crate is another.
    for ([_]enum { made, same, instance, unused, constant, open, compiler, crate }{
        .made,
        .same,
        .instance,
        .unused,
        .constant,
        .open,
        .compiler,
        .crate,
    }) |case| {
        errdefer std.debug.print("{t}\n", .{case});
        var session = try rust.session.Session.init(a, &.{});
        _ = try session.add(.{
            .symbols = session.symbols,
            .id = @fromBackingInt(0),
            .name = "lib",
            .file = "lib",
            .read = Source.read,
            .edition = .rust2021,
            .deps = &.{},
        });
        var answers: Answers = try .init(a, t.io, null, &.{}, if (case == .compiler) "other" else "", null);
        if (id) |x| try t.expectEqual(case != .compiler, mem.eql(u8, &x, &answers.id)) else id = answers.id;
        const c = session.crates.items[0];
        const Changed = struct { S, Topic };
        if (case != .made) {
            const bytes = try a.dupe(u8, kept);
            const changed: ?Changed = switch (case) {
                .instance => .{ "leaf", .graph },
                .unused => .{ "alone", .graph },
                .constant, .open => .{ "N", .graph },
                .made, .same, .compiler, .crate => null,
            };
            answers.old = (try Old.open(a, bytes)).?;
            if (changed) |x| {
                var hits: usize = 0;
                for (@constCast(answers.old.?.of.get(names[0]).?)) |*one| {
                    const what: What = @bitCast(one.what);
                    if (what.topic != x[1] or !mem.eql(u8, c.text(c.rows.items(.name)[what.item]), x[0])) continue;
                    hits += 1;
                    if (case == .open) {
                        one.low = 0;
                        one.high = 0;
                    } else one.low ^= 1;
                }
                try t.expectEqual(1, hits);
            }
            if (case == .compiler) answers.old = null;
        }
        const watch = try answers.stand(a, &names);
        session.above = &watch.above;
        var db = try session.queries(1);
        var r: Result = .{ .before = if (case == .made) null else &full };
        const targets = [_]?*Result{&r};
        r.built = watch.token(&targets, &r) + @intFromBool(case == .crate);
        try items.score(&session, &db, a, t.allocator, &targets, .code, @import("mod.zig").here, .{}, &.{}, watch);
        try r.rows.settle(a);
        try t.expectEqual(case == .same or case == .unused, r.carried);
        if (case == .made) {
            try t.expect(r.rows.ok.getPtr(.code).items.len == 2);
            full = .{ .dir = "/x", .rows = r.rows, .built = r.built };
            full.cells.set(.code, .{ .measured = true, .done = r.code.stats.count, .total = r.code.total });
            var file: std.ArrayList(u8) = .empty;
            try file.appendSlice(a, &answers.id);
            try file.appendSlice(a, mem.sliceAsBytes(answers.fresh.items));
            kept = try Old.pack(a, file.items);
            try t.expect(Old.serves(kept, file.items));
            for (0..kept.len) |n| if (n != 0) try t.expectError(error.InvalidLedger, Old.open(a, kept[0..n]));
        } else try t.expectEqualSlices(u64, full.rows.ok.getPtr(.code).items, r.rows.ok.getPtr(.code).items);
    }
}

test "rust.session a number without a crate has a name that no answer has" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var answers: Answers = try .init(a, t.io, null, &.{}, "", null);
    // What the memory held before is the name of another crate.
    var room: [2 * @sizeOf(Key)]u8 align(8) = @splat(7);
    var fixed: heap.FixedBufferAllocator = .init(&room);
    const plan: rust.session.Plan = .{ .units = &.{}, .needed = &.{}, .built = &.{}, .ns = &.{}, .instructions = &.{} };
    const crates: [2]*const rust.names.Crate = undefined;
    for ((try answers.nameAll(fixed.allocator(), &plan, &.{}, &crates, 1))[1..]) |name| {
        try t.expectEqual(@as(Key, @splat(0)), name);
    }
}
