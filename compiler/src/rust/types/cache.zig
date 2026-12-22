//! A lane runs one query stack. Only a blocked lane publishes its stack,
//! and removes it under the same lock before it can grow or unwind.
const std = @import("std");
const Lock = @import("../../fast/sync.zig").Lock;
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const parking = std.Io.Threaded.global_single_threaded.io();

pub const Topic = enum { generics, identity, param, predicates, superPredicates, itemBounds, typeOf, signature, callable, coroutine, adt, trait, impl, closures, scalar, unsizedTail, inert, objectSafe, checked };
pub const Step = struct { def: Def, topic: Topic };
pub const Fault = struct { def: Def, state: @import("../state.zig").State, reason: []const u8, path: []const Step = &.{} };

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
    prefix: usize = 0,
    pages: []?*Page = &.{},

    const page_size = 512;
    const Page = struct {
        states: [page_size]State,
        views: [page_size]*const anyopaque,
    };
    const Slot = struct { state: *State, view: **const anyopaque };

    pub fn init(a: A, total: usize, lanes: u32) !Table {
        return withPrefix(a, total, lanes, 0);
    }

    // Corpus lanes each have a private type interner. Reserve answers for
    // the shared libraries only where this root actually asks a question.
    pub fn withPrefix(a: A, total: usize, lanes: u32, base: usize) !Table {
        if (lanes > parked - first_owner) return error.OutOfMemory;
        const n = std.math.mul(usize, total, std.meta.fieldNames(Topic).len) catch return error.OutOfMemory;
        if (base > total) return error.InvalidLibraryIndex;
        const prefix = if (lanes == 1) base * std.meta.fieldNames(Topic).len else 0;
        const pages = try a.alloc(?*Page, std.math.divCeil(usize, prefix, page_size) catch return error.OutOfMemory);
        @memset(pages, null);
        const states = try a.alloc(State, n - prefix);
        @memset(states, .init(vacant));
        const waiting = try a.alloc(?Edge, lanes);
        @memset(waiting, null);
        return .{ .states = states, .views = try a.alloc(*const anyopaque, n - prefix), .waiting = waiting, .pages = pages, .prefix = prefix };
    }

    fn slot(t: *Table, a: A, index: usize) A.Error!Slot {
        if (index >= t.prefix) {
            const i = index - t.prefix;
            return .{ .state = &t.states[i], .view = &t.views[i] };
        }
        const p = &t.pages[index / page_size];
        if (p.* == null) {
            const page = try a.create(Page);
            @memset(&page.states, .init(vacant));
            p.* = page;
        }
        const i = index % page_size;
        return .{ .state = &p.*.?.states[i], .view = &p.*.?.views[i] };
    }

    fn status(t: *const Table, index: usize) u32 {
        if (index >= t.prefix) return t.states[index - t.prefix].load(.acquire);
        const page = t.pages[index / page_size] orelse return vacant;
        return page.states[index % page_size].load(.acquire);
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
                try q.faults.append(q.a, .{ .def = edge.target.def, .state = .wrong, .reason = "item query cycle", .path = path.items });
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
    const slot = try table.slot(q.a, index);
    const state = slot.state;
    const step: Step = .{ .def = d, .topic = topic };
    while (true) {
        const owner = state.load(.acquire) & ~parked;
        switch (owner) {
            ready => return @ptrCast(@alignCast(slot.view.*)),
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
                slot.view.* = @ptrCast(view);
                publish(state, if (T != query.Stored or value.final) ready else vacant);
                return view;
            },
            else => table.wait(q, .{ .stack = q.stack.items, .target = step, .state = state, .owner = owner }) catch |err| {
                if (err == error.Cycle) q.cycles += 1;
                return err;
            },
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
                if (comptime std.mem.eql(u8, name, "scalar") or std.mem.eql(u8, name, "checked")) continue;
                const state = q.db.memo.status(base * width + pos);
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

test "rust.items one lane reserves library memo pages on demand" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table = try Table.withPrefix(a, 122301, 1, 122300);
    const width = std.meta.fieldNames(Topic).len;
    try t.expectEqual(width, table.states.len);
    try t.expectEqual(vacant, table.status(table.prefix - 1));
    for (table.pages) |p| try t.expect(p == null);
    const first = try table.slot(a, 0);
    const last = try table.slot(a, table.prefix - 1);
    const root = try table.slot(a, table.prefix);
    first.state.store(ready, .release);
    last.state.store(reported, .release);
    root.state.store(cycle, .release);
    try t.expectEqual(ready, table.status(0));
    try t.expectEqual(reported, table.status(table.prefix - 1));
    try t.expectEqual(cycle, table.status(table.prefix));
    var count: usize = 0;
    for (table.pages) |p| count += @intFromBool(p != null);
    try t.expectEqual(2, count);
    const shared = try Table.withPrefix(a, 3, 2, 2);
    try t.expectEqual(0, shared.pages.len);
    try t.expectEqual(3 * width, shared.states.len);
}
