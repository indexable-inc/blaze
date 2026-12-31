//! A lane runs one query stack. Only a blocked lane publishes its stack,
//! and removes it under the same lock before it can grow or unwind.
//!
//! A program's database holds answers about its own crates only. What it asks about the library
//! below goes to the library's database, on a worker that knows nothing else: no impl, definition or
//! term of the program can be part of the answer, and so one answer serves every program.
const std = @import("std");
const Lock = @import("../../fast/sync.zig").Lock;
const query = @import("query.zig");
const ty = @import("ty.zig");
const reads = @import("reads.zig");
const Def = @import("../ids.zig").Def;
const Symbol = @import("../ids.zig").Symbol;
const diagnostic = @import("../state.zig");
const A = std.mem.Allocator;
const atomic = std.atomic;
const math = std.math;
const parking = std.Io.Threaded.global_single_threaded.io();

pub const Topic = enum {
    generics,
    identity,
    param,
    predicates,
    superPredicates,
    itemBounds,
    typeOf,
    signature,
    outline,
    errorSet,
    callable,
    coroutine,
    suspended,
    revealed,
    adt,
    trait,
    impl,
    closures,
    opaques,
    scalar,
    inferredOutlives,
    superOutlives,
    resultOutlives,
    unsizedTail,
    keeps,
    objectSafe,
    valueless,
    checked,
    graph,
    graphInConst,
    contracts,
    declaredPredicates,
};

/// What the table holds for each topic.
pub fn Answer(comptime topic: Topic) type {
    return switch (topic) {
        .generics => query.Generics,
        .identity => ty.List,
        .param => ty.Term,
        .predicates => Predicates,
        .declaredPredicates, .superPredicates, .itemBounds, .inferredOutlives, .superOutlives => []const ty.Pred,
        .resultOutlives => []const @import("outlives.zig").Bound,
        .typeOf, .revealed, .errorSet => ty.Ty,
        .signature, .outline => query.Signature,
        .callable => query.Callable,
        .coroutine => query.Coroutine,
        .suspended => []const query.Held,
        .opaques => []const Def,
        .adt => query.Adt,
        .trait => query.Trait,
        .impl => query.Impl,
        .closures => []const query.Closure,
        .valueless => []const ty.Term,
        .scalar => query.Answer,
        .unsizedTail, .objectSafe => bool,
        .keeps => query.Keeps,
        .checked, .contracts, .graph, .graphInConst => query.Stored,
    };
}

pub const Predicates = struct {
    all: []const ty.Pred,
    /// One definition per predicate after the declared prefix.
    origins: []const Def = &.{},
};
pub const Step = struct { def: Def, topic: Topic };
/// Stays with answers that outlive whoever met it: see `Kept` in `state.zig`.
/// `node` is where in the source of `def`, if not at its name.
pub const Fault = struct {
    def: Def,
    state: diagnostic.State,
    reason: Symbol,
    within: ?diagnostic.Refusal = null,
    /// The definition whose fault this one repeats: another, or `def` for a fault in its body.
    from: Def = Def.none,
    path: []const Step = &.{},
    node: @import("../syntax/tree.zig").Index = .none,
    other_impl: Def = Def.none,

    /// Two faults with one key say the same.
    pub const Key = struct { def: Def, why: diagnostic.Kept };

    pub fn kept(f: Fault) diagnostic.Kept {
        return .{ .state = f.state, .reason = f.reason, .from = f.from, .within = f.within };
    }

    pub fn key(f: Fault) Key {
        return .{ .def = f.def, .why = f.kept() };
    }

    pub fn same(x: Fault, y: Fault) bool {
        return std.meta.eql(x.key(), y.key());
    }
};

const State = atomic.Value(u32);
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
    /// By part of the definitions and topic. A definition is asked about a tenth of the topics, and what is asked
    /// about one is asked about those beside it, so a page is made at the first question.
    pages: []atomic.Value(?*Page),
    /// How many definitions there are.
    rows: usize,
    lock: Lock = .{},
    /// By lane, under `lock`.
    waiting: std.ArrayList(?Edge) = .empty,
    /// Checked bodies and graphs that were computed here, not mapped with an image.
    bodies: atomic.Value(u32) = .init(0),
    /// Those that a file had.
    read: atomic.Value(u32) = .init(0),

    pub const width = std.meta.fieldNames(Topic).len;
    const Slot = struct { state: *State, view: **const anyopaque };
    /// The answers about one topic for `page` definitions in a row. All zeros is a page without answers.
    const Page = struct { states: [page]State, views: [page]*const anyopaque };
    const page = 16;

    pub fn init(a: A, total: usize, lanes: u32) !Table {
        if (lanes > parked - first_owner) return error.OutOfMemory;
        const n = math.mul(usize, math.divCeil(usize, total, page) catch unreachable, width) catch
            return error.OutOfMemory;
        const pages = try a.alloc(atomic.Value(?*Page), n);
        @memset(pages, .init(null));
        var t: Table = .{ .a = a, .pages = pages, .rows = total };
        try t.staff(lanes);
        return t;
    }

    /// For so many lanes. An image has none.
    pub fn staff(t: *Table, lanes: u32) A.Error!void {
        t.waiting = .empty;
        try t.waiting.appendNTimes(t.a, null, lanes);
    }

    /// The number of one more lane.
    pub fn join(t: *Table) A.Error!u32 {
        t.lock.lock();
        defer t.lock.unlock();
        const lane = math.cast(u32, t.waiting.items.len) orelse return error.OutOfMemory;
        if (lane >= parked - first_owner) return error.OutOfMemory;
        try t.waiting.append(t.a, null);
        return lane;
    }

    /// For `store/heap_image.zig`. No question runs meanwhile.
    pub fn imaged(t: *const Table, w: anytype, at: usize) @TypeOf(w.*).Error!void {
        try w.allocator(at + @offsetOf(Table, "a"));
        const pages = try w.room(t.pages.len * @sizeOf(usize), @alignOf(usize));
        for (t.pages, 0..) |*p, i| {
            if (p.load(.monotonic)) |from| {
                const copy = try w.room(@sizeOf(Page), @alignOf(Page));
                w.point(pages + i * @sizeOf(usize), copy);
                switch (@as(Topic, @fromBackingInt(@intCast(i % width)))) {
                    inline else => |topic| for (&from.states, from.views, 0..) |*state, view, k|
                        if (try answered(topic, w, state.load(.monotonic), view)) |x| {
                            w.view(Page, copy).states[k] = .init(state.load(.monotonic));
                            w.point(copy + @offsetOf(Page, "views") + k * @sizeOf(usize), x);
                        },
                }
            }
        }
        w.view(Table, at).lock = .{};
        w.view(Table, at).waiting = .empty;
        w.view(Table, at).bodies = .init(0);
        w.view(Table, at).read = .init(0);
        w.point(at + @offsetOf(Table, "pages"), pages);
    }

    /// Where the image has the answer in `view`, or null if it gets none.
    fn answered(comptime topic: Topic, w: anytype, state: u32, view: *const anyopaque) @TypeOf(w.*).Error!?usize {
        const T = Answer(topic);
        switch (state) {
            vacant => return null,
            ready => {
                const answer: *const T = @ptrCast(@alignCast(view));
                // Such a body has a file of its own.
                if (T == query.Stored) if (!w.above.keeps(answer.kind, answer.body)) return null;
                return try w.place(T, answer[0..1]);
            },
            noisy => {
                const pair: *const Noisy(T) = @alignCast(@fieldParentPtr(
                    "value",
                    @as(*const T, @ptrCast(@alignCast(view))),
                ));
                return try w.place(Noisy(T), pair[0..1]) + @offsetOf(Noisy(T), "value");
            },
            reported, cycle => return try w.place(
                []const Fault,
                @as([*]const []const Fault, @ptrCast(@alignCast(view)))[0..1],
            ),
            else => unreachable,
        }
    }

    /// The answer about the definition at `row`, once it is there, with or without faults.
    pub fn found(t: *const Table, comptime topic: Topic, row: usize) ?*const Answer(topic) {
        const at = t.peek(row, topic) orelse return null;
        const state = at.state.load(.acquire) & ~parked;
        return if (state == ready or state == noisy) @ptrCast(@alignCast(at.view.*)) else null;
    }

    /// The answer about the definition at `row`, once it is there and nothing was refused for it.
    pub fn clean(t: *const Table, comptime topic: Topic, row: usize) ?*const Answer(topic) {
        const at = t.peek(row, topic) orelse return null;
        return if (at.state.load(.acquire) == ready) @ptrCast(@alignCast(at.view.*)) else null;
    }

    fn pageOf(row: usize, topic: Topic) usize {
        return row / page * width + @backingInt(topic);
    }

    /// Null where nobody asked yet.
    fn peek(t: *const Table, row: usize, topic: Topic) ?Slot {
        const x = t.pages[pageOf(row, topic)].load(.acquire) orelse return null;
        return .{ .state = &x.states[row % page], .view = &x.views[row % page] };
    }

    /// `a` lives as long as the answers.
    fn slot(t: *Table, a: A, row: usize, topic: Topic) A.Error!Slot {
        if (t.peek(row, topic)) |known| return known;
        const new = try a.create(Page);
        new.states = @splat(.init(vacant));
        if (t.pages[pageOf(row, topic)].cmpxchgStrong(null, new, .release, .monotonic) != null) a.destroy(new);
        return t.peek(row, topic).?;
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
                try q.note(.{
                    .def = edge.target.def,
                    .state = .wrong,
                    .reason = try q.symbol("item query cycle"),
                    .path = path.items,
                });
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
    if (state.swap(result, .release) & parked != 0) parking.futexWake(u32, &state.raw, math.maxInt(u32));
}

fn Noisy(comptime T: type) type {
    return struct { value: T, causes: []const Fault };
}

pub fn ask(q: anytype, d: Def, comptime topic: Topic, comptime compute: anytype) query.Error!*const Answer(topic) {
    const T = Answer(topic);
    if (q.db.base) |base| if (d.crate < base.offsets.len) return below(q, base, d, topic, compute);
    if (d.crate >= q.db.offsets.len) {
        // That crate has no row here to report it at.
        return q.fail(
            if (q.stack.items.len != 0)
                q.stack.items[q.stack.items.len - 1].def
            else
                .{ .crate = @intCast(@backingInt(q.current)), .index = 0 },
            "the library asks about a crate above it",
        );
    }
    const table = &q.db.memo;
    const slot = try table.slot(q.a, q.db.position(d), topic);
    const state = slot.state;
    const step: Step = .{ .def = d, .topic = topic };
    const record = reads.from(q);
    if (record) |r| r.step(d, @backingInt(topic));
    while (true) {
        const owner = state.load(.acquire) & ~parked;
        if (record) |r| if (owner == noisy or owner == reported or owner == cycle) r.touch(.faulty);
        switch (owner) {
            ready => return @ptrCast(@alignCast(slot.view.*)),
            noisy => {
                const view: *const T = @ptrCast(@alignCast(slot.view.*));
                const list = causes(T, view);
                if (q.db.replays) try q.tell(list) else if (q.stack.items.len != 0) try q.hear(list);
                // Whoever asks can find the error type in the answer and fail without a fault of its own.
                if (list.len != 0) q.why = list[0];
                return view;
            },
            reported, cycle => {
                const list = refusal(slot);
                if (q.db.replays) try q.tell(list) else if (q.stack.items.len != 0) try q.hear(list);
                q.why = if (list.len != 0) list[0] else null;
                return if (owner == cycle) error.Cycle else error.Reported;
            },
            vacant => {
                switch (topic) {
                    .scalar, .checked, .graph, .graphInConst, .contracts => try q.typeFirst(d),
                    else => {},
                }
                if (state.cmpxchgStrong(vacant, first_owner + q.lane, .acquire, .monotonic) != null) continue;
                var result: u32 = vacant;
                errdefer publish(state, result);
                const outer = q.begin();
                defer q.heard = outer;
                const before = q.why;
                q.why = null;
                try q.stack.append(q.a, step);
                defer _ = q.stack.pop();
                var whole = false;
                if (record) |r| r.open();
                defer if (record) |r| {
                    const made = r.close();
                    if (!whole) {
                        r.touch(.faulty);
                    } else {
                        r.steps.append(r.a, .{
                            .slot = @intCast(q.db.position(d) * r.width + @backingInt(topic)),
                            .from = made,
                        }) catch {
                            r.broken = true;
                        };
                    }
                };
                const value = compute(q, d) catch |err| {
                    if (err == error.OutOfMemory) return err;
                    const list = try q.a.create([]const Fault);
                    // A program reports a fault when it meets it, so only the cause is kept.
                    list.* = if (q.db.hears()) try q.said() else if (q.why) |f| try q.a.dupe(Fault, &.{f}) else &.{};
                    slot.view.* = @ptrCast(list);
                    q.why = if (list.*.len != 0) list.*[0] else null;
                    result = if (err == error.Cycle) cycle else reported;
                    return err;
                };
                // A failure that the computation dealt with explains nothing later. An answer from before says nothing
                // either.
                const list: []const Fault = if (q.db.hears())
                    try q.said()
                else if (q.why) |f|
                    try q.a.dupe(Fault, &.{f})
                else
                    &.{};
                q.why = if (list.len != 0) list[0] else before;
                const view: *T = if (list.len == 0) try q.a.create(T) else with: {
                    const pair = try q.a.create(Noisy(T));
                    pair.causes = list;
                    break :with &pair.value;
                };
                view.* = value;
                slot.view.* = @ptrCast(view);
                if (T == query.Stored and value.final) {
                    _ = (if (value.mapped) &table.read else &table.bodies).fetchAdd(1, .monotonic);
                }
                whole = list.len == 0 and (T != query.Stored or value.final);
                publish(state, if (T == query.Stored and !value.final) vacant else if (list.len == 0) ready else noisy);
                return view;
            },
            else => table.wait(q, .{
                .stack = q.stack.items,
                .target = step,
                .state = state,
                .owner = owner,
            }) catch |err| {
                if (err == error.Cycle) q.cycles += 1;
                if (record) |r| r.touch(.faulty);
                return err;
            },
        }
    }
}

/// Makes what the type of `d` met the reason of a failure, for one who finds the error type in it.
pub fn explain(q: anytype, d: Def) void {
    const base = if (q.db.base) |base| if (d.crate < base.offsets.len) base else null else null;
    const table, const position = if (base) |b| .{ &b.memo, b.position(d) } else .{ &q.db.memo, q.db.position(d) };
    const slot = table.peek(position, .typeOf) orelse return;
    if (slot.state.load(.acquire) & ~parked != noisy) return;
    const list = causes(Answer(.typeOf), @ptrCast(@alignCast(slot.view.*)));
    if (list.len != 0) q.why = list[0];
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
fn below(
    q: anytype,
    base: anytype,
    d: Def,
    comptime topic: Topic,
    comptime compute: anytype,
) query.Error!*const Answer(topic) {
    const T = Answer(topic);
    const home = base.homeOf(d);
    var asked: ?query.Error!*const T = null;
    while (true) {
        if (home.memo.peek(home.position(d), topic)) |slot| switch (slot.state.load(.acquire)) {
            ready => return @ptrCast(@alignCast(slot.view.*)),
            noisy => {
                const view: *const T = @ptrCast(@alignCast(slot.view.*));
                try q.tell(causes(T, view));
                if (causes(T, view).len != 0) q.why = causes(T, view)[0];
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
        };
        const w = try q.reader();
        // An answer that is not remembered is only known to who computed it.
        if (asked) |answer| {
            if (answer) |_| try q.tell(w.trail.items) else |_| try q.refuse(w.trail.items);
            return answer;
        }
        w.current = d.owner();
        w.faults.clearRetainingCapacity();
        w.trail.clearRetainingCapacity();
        asked = ask(w, d, topic, compute);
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

        fn symbol(_: *@This(), _: []const u8) A.Error!Symbol {
            return .empty;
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
