//! A lane runs one query stack. Only a blocked lane publishes its stack,
//! and removes it under the same lock before it can grow or unwind.
//!
//! A program's database holds answers about its own crates only. What it asks about the library
//! below goes to the library's database, on a worker that knows nothing else: no impl, definition or
//! term of the program can be part of the answer, and so one answer serves every program.
const std = @import("std");
const Lock = @import("../../fast/sync.zig").Lock;
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const parking = std.Io.Threaded.global_single_threaded.io();

pub const Topic = enum { generics, identity, param, predicates, superPredicates, itemBounds, typeOf, signature, callable, coroutine, suspended, revealed, adt, trait, impl, closures, scalar, unsizedTail, inert, objectSafe, checked, graph, graphInConst };
pub const Step = struct { def: Def, topic: Topic };
pub const Fault = struct { def: Def, state: @import("../state.zig").State, reason: []const u8, path: []const Step = &.{} };

const State = std.atomic.Value(u32);
const vacant = 0;
const ready = 1;
const reported = 2;
const cycle = 3;
/// An answer whose computation reported faults. A program that reads it reports them too.
const noisy = 4;
const first_owner = 5;
const parked: u32 = 1 << 31;
const Edge = struct {
    stack: []const Step,
    target: Step,
    state: *State,
    owner: u32,
};

pub const Table = struct {
    a: A,
    states: []State,
    views: []*const anyopaque,
    lock: Lock = .{},
    /// By lane, under `lock`.
    waiting: std.ArrayList(?Edge),

    const width = std.meta.fieldNames(Topic).len;
    const Slot = struct { state: *State, view: **const anyopaque };

    pub fn init(a: A, total: usize, lanes: u32) !Table {
        if (lanes > parked - first_owner) return error.OutOfMemory;
        const n = std.math.mul(usize, total, width) catch return error.OutOfMemory;
        const states = try a.alloc(State, n);
        @memset(states, .init(vacant));
        var waiting: std.ArrayList(?Edge) = .empty;
        try waiting.appendNTimes(a, null, lanes);
        return .{ .a = a, .states = states, .views = try a.alloc(*const anyopaque, n), .waiting = waiting };
    }

    /// The number of one more lane.
    pub fn join(t: *Table) A.Error!u32 {
        t.lock.lock();
        defer t.lock.unlock();
        const lane = std.math.cast(u32, t.waiting.items.len) orelse return error.OutOfMemory;
        if (lane >= parked - first_owner) return error.OutOfMemory;
        try t.waiting.append(t.a, null);
        return lane;
    }

    fn slot(t: *Table, index: usize, topic: Topic) Slot {
        const i = index * width + @backingInt(topic);
        return .{ .state = &t.states[i], .view = &t.views[i] };
    }

    fn connect(t: *Table, q: anytype, edge: Edge) query.Error!bool {
        t.lock.lock();
        defer t.lock.unlock();
        t.waiting.items[q.lane] = edge;
        var keep = false;
        defer if (!keep) {
            t.waiting.items[q.lane] = null;
        };
        var cursor = q.lane;
        while (t.waiting.items[cursor]) |e| {
            // An owner may finish before a woken waiter removes its edge.
            if (e.state.load(.acquire) & ~parked != e.owner) return false;
            cursor = e.owner - first_owner;
            if (cursor == q.lane) {
                var path: std.ArrayList(Step) = .empty;
                while (true) {
                    const link = t.waiting.items[cursor].?;
                    cursor = link.owner - first_owner;
                    const stack = t.waiting.items[cursor].?.stack;
                    for (stack, 0..) |step, i| {
                        if (step.def == link.target.def and step.topic == link.target.topic) {
                            try path.appendSlice(q.a, stack[i..]);
                            break;
                        }
                    }
                    if (cursor == q.lane) break;
                }
                try path.append(q.a, edge.target);
                try q.note(.{ .def = edge.target.def, .state = .wrong, .reason = "item query cycle", .path = path.items });
                return error.Cycle;
            }
        }
        keep = true;
        return true;
    }

    fn wait(t: *Table, q: anytype, edge: Edge) query.Error!void {
        if (!try t.connect(q, edge)) return;
        defer {
            t.lock.lock();
            t.waiting.items[q.lane] = null;
            t.lock.unlock();
        }
        const state = edge.state;
        const w = edge.owner | parked;
        const observed = state.cmpxchgStrong(edge.owner, w, .monotonic, .monotonic);
        if (observed != null and observed.? != w) return;
        while (state.load(.acquire) == w) parking.futexWaitUncancelable(u32, &state.raw, w);
    }
};

fn publish(state: *State, result: u32) void {
    if (state.swap(result, .release) & parked != 0) parking.futexWake(u32, &state.raw, std.math.maxInt(u32));
}

fn Noisy(comptime T: type) type {
    return struct { value: T, causes: []const Fault };
}

pub fn ask(q: anytype, d: Def, comptime topic: Topic, comptime T: type, comptime compute: anytype) query.Error!*const T {
    if (q.db.base) |base| if (d.crate < base.crates.len) return below(q, base, d, topic, T, compute);
    if (d.crate >= q.db.crates.len) {
        // That crate has no row here to report it at.
        return q.fail(if (q.stack.items.len != 0) q.stack.items[q.stack.items.len - 1].def else .{ .crate = @intCast(@backingInt(q.current)), .index = 0 }, "the library asks about a crate above it");
    }
    const table = &q.db.memo;
    const slot = table.slot(q.db.position(d), topic);
    const state = slot.state;
    const step: Step = .{ .def = d, .topic = topic };
    while (true) {
        const owner = state.load(.acquire) & ~parked;
        switch (owner) {
            ready => return @ptrCast(@alignCast(slot.view.*)),
            noisy => {
                const view: *const T = @ptrCast(@alignCast(slot.view.*));
                if (q.stack.items.len != 0) try q.hear(causes(T, view));
                return view;
            },
            reported, cycle => {
                const list = refusal(slot);
                if (q.db.base == null and q.stack.items.len != 0) try q.hear(list);
                q.why = if (list.len != 0) list[0] else null;
                return if (owner == cycle) error.Cycle else error.Reported;
            },
            vacant => {
                if (state.cmpxchgStrong(vacant, first_owner + q.lane, .acquire, .monotonic) != null) continue;
                var result: u32 = vacant;
                errdefer publish(state, result);
                const outer = q.begin();
                defer q.heard = outer;
                q.why = null;
                try q.stack.append(q.a, step);
                defer _ = q.stack.pop();
                const value = compute(q, d) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    const list = try q.a.create([]const Fault);
                    // A program reports a fault when it meets it, so only the cause is kept.
                    list.* = if (q.db.base == null) try q.said() else if (q.why) |f| try q.a.dupe(Fault, &.{f}) else &.{};
                    slot.view.* = @ptrCast(list);
                    result = if (err == error.Cycle) cycle else reported;
                    return err;
                };
                // A failure that the computation dealt with explains nothing later.
                q.why = null;
                const list = try q.said();
                const view: *T = if (list.len == 0) try q.a.create(T) else with: {
                    const pair = try q.a.create(Noisy(T));
                    pair.causes = list;
                    break :with &pair.value;
                };
                view.* = value;
                slot.view.* = @ptrCast(view);
                publish(state, if (T == query.Stored and !value.final) vacant else if (list.len == 0) ready else noisy);
                return view;
            },
            else => table.wait(q, .{ .stack = q.stack.items, .target = step, .state = state, .owner = owner }) catch |err| {
                if (err == error.Cycle) q.cycles += 1;
                return err;
            },
        }
    }
}

fn causes(comptime T: type, view: *const T) []const Fault {
    const pair: *const Noisy(T) = @alignCast(@fieldParentPtr("value", view));
    return pair.causes;
}

fn refusal(slot: Table.Slot) []const Fault {
    const list: *const []const Fault = @ptrCast(@alignCast(slot.view.*));
    return list.*;
}

/// What a program asks about the library `base`. The answer is the library's own, and its faults are
/// reported to the program as if it had computed the answer: each one once.
fn below(q: anytype, base: anytype, d: Def, comptime topic: Topic, comptime T: type, comptime compute: anytype) query.Error!*const T {
    const slot = base.memo.slot(base.position(d), topic);
    var asked: ?query.Error!*const T = null;
    while (true) {
        switch (slot.state.load(.acquire)) {
            ready => return @ptrCast(@alignCast(slot.view.*)),
            noisy => {
                const view: *const T = @ptrCast(@alignCast(slot.view.*));
                try q.tell(causes(T, view));
                return view;
            },
            reported => {
                try q.refuse(refusal(slot));
                return error.Reported;
            },
            cycle => {
                try q.refuse(refusal(slot));
                return error.Cycle;
            },
            else => {},
        }
        const w = try q.reader();
        // An answer that is not remembered is only known to who computed it.
        if (asked) |answer| {
            if (answer) |_| try q.tell(w.trail.items) else |_| try q.refuse(w.trail.items);
            return answer;
        }
        w.current = d.owner();
        w.faults.clearRetainingCapacity();
        w.trail.clearRetainingCapacity();
        asked = ask(w, d, topic, T, compute);
        if (asked.?) |_| {} else |err| if (err == error.OutOfMemory) return err;
    }
}

test "rust.items wait graph reconstructs nested stacks and ignores completed owners" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var memo = try Table.init(a, 2, 2);
    const Lane = struct {
        lane: u32,
        a: A,
        faults: std.ArrayList(Fault) = .empty,
        fn note(l: *@This(), f: Fault) A.Error!void {
            try l.faults.append(l.a, f);
        }
    };
    var x: Lane = .{ .lane = 0, .a = a };
    var y: Lane = .{ .lane = 1, .a = a };
    const s: Step = .{ .def = Def.fromRaw(0), .topic = .trait };
    const u: Step = .{ .def = Def.fromRaw(0), .topic = .generics };
    const v: Step = .{ .def = Def.fromRaw(1), .topic = .predicates };
    var left = State.init(first_owner);
    var right = State.init(first_owner + 1);
    const fwd: Edge = .{ .stack = &.{ s, u }, .target = v, .state = &right, .owner = first_owner + 1 };
    const back: Edge = .{ .stack = &.{v}, .target = s, .state = &left, .owner = first_owner };
    try t.expect(try memo.connect(&x, fwd));
    try t.expectError(error.Cycle, memo.connect(&y, back));
    try t.expectEqualSlices(Step, &.{ s, u, v, s }, y.faults.items[0].path);
    publish(&right, ready);
    try t.expect(!try memo.connect(&y, back));
    try t.expect(memo.waiting.items[1] == null);
    try t.expectEqual(1, y.faults.items.len);
}

// The API returns borrowed views. Persist only words and offsets. Term and
// symbol ids refer to the session's shared interners. The impl index is derived.
pub const Record = struct {
    words: []const u32,
    const width = std.meta.fieldNames(Topic).len;
    pub fn answer(r: Record, index: usize, topic: Topic) ?[]const u32 {
        const slot = index * width + @as(usize, @backingInt(topic));
        const start = r.words[slot];
        const end = r.words[slot + 1];
        return if (start == end) null else r.words[start..end];
    }

    const Writer = struct {
        a: A,
        words: std.ArrayList(u32) = .empty,
        fn put(w: *Writer, v: u32) A.Error!void {
            try w.words.append(w.a, v);
        }
        fn encode(w: *Writer, x: anytype) A.Error!void {
            const T = @TypeOf(x);
            if (T == Def) return w.put(x.raw());
            if (T == @import("ty.zig").Arg) return w.put(@bitCast(x));
            switch (@typeInfo(T)) {
                .void => {},
                .bool => try w.put(@intFromBool(x)),
                .int => try w.put(x),
                .@"enum" => try w.put(@backingInt(x)),
                .optional => {
                    try w.put(@intFromBool(x != null));
                    if (x) |v| try w.encode(v);
                },
                .pointer => |info| {
                    if (info.size != .slice) @compileError("item pointer needs an id");
                    try w.put(@intCast(x.len));
                    for (x) |elem| try w.encode(elem);
                },
                .@"struct" => inline for (comptime std.meta.fieldNames(T)) |field| {
                    try w.encode(@field(x, field));
                },
                .@"union" => switch (x) {
                    inline else => |payload, tag| {
                        try w.encode(tag);
                        try w.encode(payload);
                    },
                },
                else => @compileError("unhandled item field " ++ @typeName(T)),
            }
        }
    };

    // Call after the crate's workers join. Never persist an incomplete answer.
    pub fn freeze(q: anytype, a: A, crate: @import("../ids.zig").Crate) !Record {
        const i = @backingInt(crate);
        // The library's answers are its own database's to write.
        if (q.db.base) |b| if (i < b.crates.len) return error.IncompleteRecord;
        const base = q.db.offsets[i];
        const end = if (i + 1 < q.db.offsets.len) q.db.offsets[i + 1] else q.db.definitions.len;
        const size = (end - base) * width;
        var w: Writer = .{ .a = a };
        errdefer w.words.deinit(a);
        try w.words.resize(a, size + 1);
        for (q.db.definitions[base..end], 0..) |d, j| {
            inline for (comptime std.meta.fieldNames(Topic), 0..) |name, k| {
                const pos = j * width + k;
                w.words.items[pos] = std.math.cast(u32, w.words.items.len) orelse return error.RecordTooLarge;
                // Bodies hold memory that a record of words cannot name.
                if (comptime for ([_][]const u8{ "scalar", "checked", "graph", "graphInConst" }) |x| {
                    if (std.mem.eql(u8, name, x)) break true;
                } else false) continue;
                const state = q.db.memo.slot(q.db.position(d), @fromBackingInt(k)).state.load(.acquire);
                if (state != vacant) {
                    if (state != ready and state != noisy) return error.IncompleteRecord;
                    const value = try @field(@TypeOf(q.*), name)(q, d);
                    if (@TypeOf(value) == *const query.Generics) {
                        try w.encode(if (value.parent == null) Def.none else q.parent(d).?);
                        try w.encode(value.start);
                        try w.encode(value.own);
                        try w.encode(value.has_self);
                        try w.encode(value.late_regions);
                    } else if (@TypeOf(value) == *const query.Adt or @TypeOf(value) == *const query.Trait or @TypeOf(value) == *const query.Impl) {
                        try w.encode(value.*);
                    } else try w.encode(value);
                }
            }
        }
        w.words.items[size] = std.math.cast(u32, w.words.items.len) orelse return error.RecordTooLarge;
        return .{ .words = try w.words.toOwnedSlice(a) };
    }
};
