//! A lane runs one query stack. Only a blocked lane publishes its stack,
//! and removes it under the same lock before it can grow or unwind.
const std = @import("std");
const Lock = @import("../../fast/sync.zig").Lock;
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const parking = std.Io.Threaded.global_single_threaded.io();

pub const Topic = enum { generics, identity, param, predicates, superPredicates, itemBounds, typeOf, signature, callable, coroutine, adt, trait, impl, closures, scalar };
pub const Step = struct { def: Def, topic: Topic };
pub const Fault = struct { def: Def, reason: []const u8, path: []const Step = &.{} };

const State = std.atomic.Value(u32);
const vacant = 0;
const ready = 1;
const reported = 2;
const cycle = 3;
const first_owner = 4;
const parked: u32 = 1 << 31;
const Edge = struct {
    stack: []const Step,
    target: Step,
    state: *State,
    owner: u32,
};

pub const Table = struct {
    states: []State,
    views: []*const anyopaque,
    lock: Lock = .{},
    waiting: []?Edge,

    pub fn init(a: A, total: usize, lanes: u32) !Table {
        if (lanes > parked - first_owner) return error.OutOfMemory;
        const n = std.math.mul(usize, total, std.meta.fieldNames(Topic).len) catch return error.OutOfMemory;
        const states = try a.alloc(State, n);
        @memset(states, .init(vacant));
        const waiting = try a.alloc(?Edge, lanes);
        @memset(waiting, null);
        return .{ .states = states, .views = try a.alloc(*const anyopaque, n), .waiting = waiting };
    }

    fn connect(t: *Table, q: anytype, edge: Edge) query.Error!bool {
        t.lock.lock();
        defer t.lock.unlock();
        t.waiting[q.lane] = edge;
        var keep = false;
        defer if (!keep) {
            t.waiting[q.lane] = null;
        };
        var cursor = q.lane;
        while (t.waiting[cursor]) |e| {
            // An owner may finish before a woken waiter removes its edge.
            if (e.state.load(.acquire) & ~parked != e.owner) return false;
            cursor = e.owner - first_owner;
            if (cursor == q.lane) {
                var path: std.ArrayList(Step) = .empty;
                while (true) {
                    const link = t.waiting[cursor].?;
                    cursor = link.owner - first_owner;
                    const stack = t.waiting[cursor].?.stack;
                    for (stack, 0..) |step, i| {
                        if (step.def == link.target.def and step.topic == link.target.topic) {
                            try path.appendSlice(q.a, stack[i..]);
                            break;
                        }
                    }
                    if (cursor == q.lane) break;
                }
                try path.append(q.a, edge.target);
                try q.faults.append(q.a, .{ .def = edge.target.def, .reason = "item query cycle", .path = path.items });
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
            t.waiting[q.lane] = null;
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

pub fn ask(q: anytype, d: Def, comptime topic: Topic, comptime T: type, comptime compute: anytype) query.Error!*const T {
    const table = &q.db.memo;
    const index = (q.db.offsets[d.crate] + d.index) * std.meta.fieldNames(Topic).len + @as(usize, @backingInt(topic));
    const state = &table.states[index];
    const step: Step = .{ .def = d, .topic = topic };
    while (true) {
        const owner = state.load(.acquire) & ~parked;
        switch (owner) {
            ready => return @ptrCast(@alignCast(table.views[index])),
            reported => return error.Reported,
            cycle => return error.Cycle,
            vacant => {
                if (state.cmpxchgStrong(vacant, first_owner + q.lane, .acquire, .monotonic) != null) continue;
                var result: u32 = vacant;
                errdefer publish(state, result);
                try q.stack.append(q.a, step);
                defer _ = q.stack.pop();
                const value = compute(q, d) catch |err| {
                    result = switch (@as(query.Error, err)) {
                        error.Cycle => cycle,
                        error.Reported => reported,
                        error.OutOfMemory => vacant,
                    };
                    return err;
                };
                const view = try q.a.create(T);
                view.* = value;
                table.views[index] = @ptrCast(view);
                publish(state, ready);
                return view;
            },
            else => try table.wait(q, .{ .stack = q.stack.items, .target = step, .state = state, .owner = owner }),
        }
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
    try t.expect(memo.waiting[1] == null);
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
            if (T == @import("../types/ty.zig").Arg) return w.put(@bitCast(x));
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
                if (comptime std.mem.eql(u8, name, "scalar")) continue;
                const state = q.db.memo.states[base * width + pos].load(.acquire);
                if (state != vacant) {
                    if (state != ready) return error.IncompleteRecord;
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
