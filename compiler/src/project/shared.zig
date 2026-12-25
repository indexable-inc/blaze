//! Crates that the plans of many programs use, each built once. A crate keeps its number while it is here, so a
//! session on top has unused numbers, which hold an empty crate. What a crate is built from is its identity: sources
//! are published ones, which never change under one path.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const Reader = files.Reader;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const Budget = @import("../fast/budget.zig").Budget;
const Common = session.Common;
const Crate = names.Crate;
const Io = std.Io;
const A = std.mem.Allocator;
const files = @import("files.zig");

pub const Shared = struct {
    io: Io,
    /// Every thread allocates here.
    a: A,
    /// Bytes above which crates that no session uses are freed, the longest unused first.
    room: usize,
    used: std.atomic.Value(usize) = .init(0),
    lock: Io.Mutex = .init,
    done: Io.Condition = .init,
    entries: std.AutoHashMapUnmanaged(session.Key, *Entry) = .empty,
    /// By crate number.
    slots: std.ArrayList(Slot) = .empty,
    /// The numbers of freed crates that `common` names. The same crate gets its number back, and no other does.
    freed: std.AutoHashMapUnmanaged(session.Key, usize) = .empty,
    /// The numbers below belong to the library.
    first: usize,
    none: *const Crate,
    clock: u64 = 0,
    built: usize = 0,
    /// What new programs share about these crates. It names crates by number, so it ends when no number is left.
    common: ?*Common = null,
    /// Of every `Common` that some program still uses.
    budget: *Budget,
    common_room: usize,

    const Slot = union(enum) { empty, crate: *Entry, freed };

    const Entry = struct {
        key: session.Key,
        id: usize,
        crate: ?*const Crate = null,
        arena: @import("../fast/arena.zig"),
        deps: []const *Entry,
        /// Sessions, and crates here that depend on it.
        users: usize,
        /// `common` can name it.
        named: bool = false,
        last: u64 = 0,
        bytes: usize = 0,
        ns: u64 = 0,
        instructions: u64 = 0,
    };

    /// `a` lives as long as the result.
    pub fn init(a: A, io: Io, library: *const session.Session, rooms: Rooms) !Shared {
        const none = try a.create(Crate);
        none.* = try .empty(a, library.symbols);
        const budget = try a.create(Budget);
        budget.* = .init(general, std.math.maxInt(usize));
        return .{
            .io = io,
            .a = general,
            .room = rooms.crates,
            .first = library.crates.items.len,
            .none = none,
            .budget = budget,
            .common_room = rooms.common,
        };
    }

    pub fn deinit(s: *Shared) void {
        if (s.common) |c| {
            std.debug.assert(c.users == 1);
            c.destroy();
        }
        for (s.slots.items) |slot| switch (slot) {
            .crate => |e| s.free(e),
            .empty, .freed => {},
        };
        s.slots.deinit(s.a);
        s.freed.deinit(s.a);
        s.entries.deinit(s.a);
    }

    fn free(s: *Shared, e: *Entry) void {
        _ = s.used.fetchSub(e.bytes, .monotonic);
        e.arena.deinit();
        s.a.free(e.deps);
        s.a.destroy(e);
    }

    /// Bytes for the crates, and for what programs share about them.
    pub const Rooms = struct {
        crates: usize,
        common: usize,

        /// An eighth each of what the system can give now, since other programs run beside this one. A table that is
        /// too small for one large program starts again for each: with 1.5 GB for `common`, the crates of datafusion
        /// make most of their instances anew.
        pub fn within(available: u64) Rooms {
            const share = std.math.lossyCast(usize, available / 8);
            return .{ .crates = @min(share, 4_500_000_000), .common = @min(share, 6_000_000_000) };
        }
    };

    /// How long a lane waited for others. The lane writes it.
    pub const Wait = extern struct {
        on: u32 = 0,
        from: u64 = 0,
        ns: u64 = 0,

        fn begin(w: *Wait) void {
            w.from = now();
            @atomicStore(u32, &w.on, 1, .release);
        }

        fn end(w: *Wait) void {
            w.ns += now() - w.from;
            @atomicStore(u32, &w.on, 0, .release);
        }
    };

    /// What one lane uses. Another lane may be building a crate that it needs.
    pub const Held = struct {
        shared: *Shared,
        entries: std.ArrayList(*Entry) = .empty,
        wait: ?*Wait = null,
        common: ?*Common = null,

        pub fn release(h: *Held) void {
            const s = h.shared;
            const unused = h.change(null);
            defer if (unused) |c| c.destroy();
            s.lock.lockUncancelable(s.io);
            defer s.lock.unlock(s.io);
            s.clock += 1;
            for (h.entries.items) |e| {
                e.users -= 1;
                e.last = s.clock;
            }
            h.entries.clearRetainingCapacity();
        }

        /// The only place where a lane becomes a user of a table, or stops. The caller destroys the result.
        fn change(h: *Held, next: ?*Common) ?*Common {
            h.shared.lock.lockUncancelable(h.shared.io);
            defer h.shared.lock.unlock(h.shared.io);
            return h.changeLocked(next);
        }

        fn changeLocked(h: *Held, next: ?*Common) ?*Common {
            if (next) |c| c.users += 1;
            defer h.common = next;
            const c = h.common orelse return null;
            c.users -= 1;
            return if (c.users == 0) c else null;
        }

        pub fn deinit(h: *Held) void {
            h.release();
            h.entries.deinit(h.shared.a);
        }
    };

    /// Builds what `plan` needs into `front`, and what another program built is taken as it is.
    pub fn build(
        s: *Shared,
        plan: *session.Plan,
        keys: []const session.Key,
        front: *session.Session,
        reader: Reader,
        held: *Held,
    ) !void {
        const previous = files.enter(reader);
        defer _ = files.enter(previous);
        const mine = try front.a.alloc(?*Entry, plan.units.len);
        @memset(mine, null);
        for (plan.units, plan.needed, keys, 0..) |unit, need, key, i| {
            if (!need) continue;
            const e = try s.take(key, unit.dependencies, mine, held) orelse {
                const claimed = held.entries.getLast();
                _ = files.enter(reader.of(i));
                s.make(claimed, plan, front, i) catch |err| {
                    s.forget(claimed, held);
                    return err;
                };
                mine[i] = claimed;
                continue;
            };
            mine[i] = e;
            try plan.place(front, i, e.id, e.crate.?, s.none);
            plan.ns[i] = e.ns;
            plan.instructions[i] = e.instructions;
        }
        plan.cursor = plan.units.len;
        // Programs seldom have the crates that nobody here depends on.
        var own: session.Common.Numbers = .full;
        for (plan.units, plan.needed) |unit, need| {
            if (need) for (unit.dependencies) |dep| own.unset(mine[dep.unit].?.id);
        }
        // A lane builds a second program for a crate that needs other features. The first one has ended by then.
        if (try s.join(held, &own)) |unused| unused.destroy();
        front.common = .{ .of = held.common.?, .own = own };
    }

    /// The caller destroys the result.
    fn join(s: *Shared, held: *Held, own: *const Common.Numbers) !?*Common {
        s.lock.lockUncancelable(s.io);
        defer s.lock.unlock(s.io);
        if (s.common) |c| if (c.full()) s.retire();
        const c = s.common orelse try Common.create(s.budget, s.common_room);
        s.common = c;
        for (held.entries.items) |e| {
            if (!own.isSet(e.id)) {
                e.named = true;
            }
        }
        return held.changeLocked(c);
    }

    /// New programs get another one, and other crates the numbers that it named.
    fn retire(s: *Shared) void {
        var freed = s.freed.valueIterator();
        while (freed.next()) |id| s.slots.items[id.* - s.first] = .empty;
        s.freed.clearRetainingCapacity();
        const c = s.common orelse return;
        s.common = null;
        c.users -= 1;
        if (c.users == 0) c.destroy();
    }

    /// Null when the caller has to build it: its entry is then the last one held.
    fn take(s: *Shared, key: session.Key, uses: anytype, mine: []const ?*Entry, held: *Held) !?*Entry {
        s.lock.lockUncancelable(s.io);
        defer s.lock.unlock(s.io);
        try held.entries.ensureUnusedCapacity(s.a, 1);
        while (s.entries.get(key)) |e| {
            if (e.crate != null) {
                e.users += 1;
                held.entries.appendAssumeCapacity(e);
                return e;
            }
            // It may fail for the lane that builds it, and is then ours.
            if (held.wait) |w| w.begin();
            defer if (held.wait) |w| w.end();
            s.done.waitUncancelable(s.io, &s.lock);
        }
        s.trim();
        const id = s.freed.get(key) orelse try s.nameless();
        const deps = try s.a.alloc(*Entry, uses.len);
        errdefer s.a.free(deps);
        for (deps, uses) |*to, dep| to.* = mine[dep.unit] orelse return error.InvalidBuildOrder;
        const e = try s.a.create(Entry);
        errdefer s.a.destroy(e);
        // So that `drop` cannot fail.
        try s.freed.ensureTotalCapacity(s.a, s.freed.count() + s.entries.count() + 1);
        try s.entries.put(s.a, key, e);
        e.* = .{ .key = key, .id = id, .arena = .init(s.a), .deps = deps, .users = 1 };
        for (deps) |dep| dep.users += 1;
        _ = s.freed.remove(key);
        s.slots.items[id - s.first] = .{ .crate = e };
        held.entries.appendAssumeCapacity(e);
        return null;
    }

    /// A number that nothing names.
    fn nameless(s: *Shared) !usize {
        const none = std.math.maxInt(usize);
        for ([_]usize{ session.most_crates - s.first, none }) |most| {
            for (s.slots.items, s.first..) |slot, id| if (slot == .empty) return id;
            if (s.slots.items.len < most) {
                try s.slots.append(s.a, .empty);
                return s.first + s.slots.items.len - 1;
            }
            s.retire();
        }
        unreachable;
    }

    fn make(s: *Shared, e: *Entry, plan: *session.Plan, front: *session.Session, index: usize) !void {
        const start = now();
        const meter = Meter.start(.thread);
        const crate = try plan.apart(front, e.arena.allocator(), index, e.id, Reader.read);
        try plan.place(front, index, e.id, crate, s.none);
        e.ns = @max(1, now() - start);
        e.instructions = meter.spent();
        plan.ns[index] = e.ns;
        plan.instructions[index] = e.instructions;
        e.bytes = e.arena.capacity();
        _ = s.used.fetchAdd(e.bytes, .monotonic);
        s.lock.lockUncancelable(s.io);
        defer s.lock.unlock(s.io);
        e.crate = crate;
        s.built += 1;
        s.done.broadcast(s.io);
    }

    fn forget(s: *Shared, e: *Entry, held: *Held) void {
        s.lock.lockUncancelable(s.io);
        defer s.lock.unlock(s.io);
        std.debug.assert(held.entries.pop().? == e);
        s.drop(e);
        s.done.broadcast(s.io);
    }

    fn drop(s: *Shared, e: *Entry) void {
        for (e.deps) |dep| {
            dep.users -= 1;
            dep.last = @max(dep.last, e.last);
        }
        s.slots.items[e.id - s.first] = if (e.named) .freed else .empty;
        if (e.named) s.freed.putAssumeCapacityNoClobber(e.key, e.id);
        std.debug.assert(s.entries.remove(e.key));
        s.free(e);
    }

    /// Frees down to three quarters of the room, or what is unused. A crate goes after those that depend on it.
    fn trim(s: *Shared) void {
        const full = session.most_crates - s.first;
        const crowded = s.entries.count() + 1 >= full;
        if (!crowded and s.used.load(.monotonic) <= s.room) return;
        while (s.used.load(.monotonic) > s.room / 4 * 3 or s.entries.count() > full / 4 * 3) {
            var oldest: ?*Entry = null;
            for (s.slots.items) |slot| {
                const e = switch (slot) {
                    .crate => |e| e,
                    .empty, .freed => continue,
                };
                if (e.users == 0 and e.crate != null and (oldest == null or e.last < oldest.?.last)) oldest = e;
            }
            s.drop(oldest orelse return);
        }
    }
};

test "rust.session programs share the crates that they are built from" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2][]const u8{
        .{ "low.rs", "pub struct Low;" },
        .{ "mid.rs", "pub fn mid(x: low::Low) -> low::Low { x }" },
        .{ "top.rs", "pub fn top(x: low::Low) -> low::Low { mid::mid(x) }" },
        .{ "solo.rs", "" },
        .{ "other.rs", "pub fn other(x: low::Low) -> low::Low { x }" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Unit = @import("../rust/package/mod.zig").Unit;
    const make = struct {
        fn unit(m: A, dir: []const u8, name: []const u8, deps: @FieldType(Unit, "dependencies")) !Unit {
            return .{
                .package = .{ .name = name, .version = "1.0.0", .dir = dir },
                .target = .{ .kind = .lib, .name = name, .path = name },
                .crate_name = name,
                .root = try std.fmt.allocPrint(m, "{s}/{s}.rs", .{ dir, name }),
                .edition = .rust2021,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = deps,
                .build_script = null,
                .host = false,
                .harness = false,
            };
        }
    }.unit;
    const low = try make(a, base, "low", &.{});
    const on_low: @FieldType(Unit, "dependencies") = &.{.{ .extern_name = "low", .unit = 0 }};
    const units = [_][]const Unit{
        &.{
            low,
            try make(a, base, "mid", on_low),
            try make(a, base, "top", &.{ .{ .extern_name = "low", .unit = 0 }, .{ .extern_name = "mid", .unit = 1 } }),
        },
        &.{ low, try make(a, base, "other", on_low) },
        &.{ low, try make(a, base, "absent", on_low) },
        &.{ low, try make(a, base, "mid", on_low) },
        &.{
            try make(a, base, "solo", &.{}),
            low,
            try make(a, base, "mid", &.{ .{ .extern_name = "low", .unit = 1 }, .{ .extern_name = "solo", .unit = 0 } }),
        },
    };
    var library = try session.Session.init(a, &.{});
    // With no room, each program frees what it does not use.
    for ([_]usize{ 1 << 30, 0 }, [_]usize{ 6, 8 }) |room, built| {
        var s = try Shared.init(a, t.io, &library, .{ .crates = room, .common = room });
        defer s.deinit();
        var held: Shared.Held = .{ .shared = &s };
        defer held.deinit();
        var number: ?u32 = null;
        for (units, 0..) |list, i| {
            var plan = try session.Plan.init(a, list, &.{list.len - 1});
            var front: session.Session = .{ .a = a, .symbols = library.symbols, .libraries = &.{}, .lane = .init(a) };
            const result = s.build(&plan, try plan.keys(a), &front, .{ .io = t.io, .roots = &.{base} }, &held);
            defer held.release();
            if (i == 2) {
                try t.expectError(error.FileNotFound, result);
                continue;
            }
            try result;
            // One lane can build twice before it gives back what it holds.
            var again = try session.Plan.init(a, list, &.{list.len - 1});
            front = .{ .a = a, .symbols = library.symbols, .libraries = &.{}, .lane = .init(a) };
            try s.build(&again, try again.keys(a), &front, .{ .io = t.io, .roots = &.{base} }, &held);
            var db = try front.queries(1);
            var q = db.worker(a, 0);
            // A number that this program does not use has a crate without definitions.
            for (db.crates.unkept) |c| if (c.rootModule()) |d| try t.expectEqual(c.options.id, d.owner());
            try q.buildIndex();
            const root = plan.built[list.len - 1].?;
            const lowest = plan.built[if (i == 4) 1 else 0].?;
            // What programs share about a crate names its number, also when it was freed since.
            const id = @backingInt(lowest.options.id);
            try t.expectEqual(number orelse id, id);
            number = id;
            try t.expectEqual(0, root.faults().len);
            const sig = try q.signature(root.children(root.table.root)[0]);
            const input = q.types.items(q.types.get(sig.sig).sig.tys)[0].term();
            try t.expectEqual(lowest.children(lowest.table.root)[0], q.types.get(input).adt.def);
        }
        try t.expectEqual(built, s.built);
        try t.expect(s.entries.count() <= 6);
    }
}
