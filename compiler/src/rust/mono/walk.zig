//! `for` over a walk puts the walk in place: its function runs the loop and the body stands where it yields.
//!
//! A function that yields is a coroutine, and `for` asks its `next` until that says there is no more. Here the function
//! behind `next` and the one that ends a walk early go into the graph of the loop, the walk's frame becomes locals of
//! the loop, and the tests of its state and of the `Option` go: see `graft.zig` and `thread.zig`. A walk over a walk
//! is then a local of the loop too, so the same is done again until none is left or the loop has grown to its limit.
//!
//! This keeps the meaning, whoever wrote the loop. Only a walk that is made here, that nobody else has borrowed and
//! that one place asks is taken apart, so no other code can see its frame. A `break`, a `return`, a `?` or a panic in
//! the body leaves the loop through the drop of the walk, as it did before, and that drop is the one that
//! `flow/drops/coroutine.zig` made for the place where the walk stands.
//!
//! Another iterator takes part if its type implements the library's `#[lang = "walk"]`, which says how it runs a loop
//! by itself. The trait promises that this gives what `next` would.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const graft = @import("graft.zig");
const thread = @import("thread.zig");
const apart = @import("apart.zig");
const inert = @import("inert.zig");
const holder = @import("holder.zig");
const callable = @import("callable.zig");
const instance = @import("instance.zig");
const tidy = @import("../flow/drops/tidy.zig");
const Queue = @import("mod.zig").Queue;
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;
const Host = graft.Host;
const flow = @import("../flow/visit.zig");
const Site = flow.Site;
const endsOneOf = flow.endsOneOf;
const involves = flow.involves;
const moved = flow.moved;
const Set = std.DynamicBitSetUnmanaged;
const assert = std.debug.assert;

/// Beyond these, a loop asks for each value as before.
pub const limits = struct {
    /// Of one function, as each step reads all of it. A link of a chain that is an adapter takes about four: it is made
    /// here, taken out of what holds it, turned into the walk that its type runs, and put in place. A function that
    /// yields takes about three. See `limits.walks` in thread.zig too.
    pub const steps = 256;
    /// That one loop adds for its walk and the walks inside of that, before `thread.zig` copies the small bodies and
    /// takes out what is never reached. A link that owns nothing takes about 20 if it has one loop, and about 47 if it
    /// has two as the library's `Chain`, so 24 or 11 of them fit. What ends a walk that owns something is copied to
    /// every exit of its loop, and each walk around it adds exits. So where each link has two loops and an owned value,
    /// the size doubles with each: three fit, and twice this limit is room for just one more. One walk whose own
    /// function is larger than this is called as well, so that no loop needs a case of its own.
    pub const blocks = 512;
    /// Of a function that makes a walk or its iterator and is put in place for it.
    pub const maker = 16;
};

/// The states before the first in which a walk has yielded. See `flow/drops/coroutine.zig`.
const fixed = 3;

/// Whether `key` is a function of a coroutine that a loop may take in place, so that nobody demands it before.
pub fn asks(queue: *Queue, key: T) bool {
    if (queue.ts.tag(key) != .fn_def) return false;
    const f = queue.ts.get(key).fn_def;
    if (f.def.isMade() or f.args == T.no_args) return false;
    const lang = queue.q.langOf(f.def) orelse return false;
    if (lang != .next and lang != .into_iter and lang != .drop_glue) return false;
    const first = queue.ts.items(f.args)[0];
    return first.sort == .ty and queue.ts.tag(first.term()) == .coroutine;
}

/// Demands what `asks` held back and `b` still calls.
pub fn demand(queue: *Queue, b: *const g.Body, depth: u32) !void {
    for (b.blocks) |block| switch (block.terminator) {
        inline .call, .tail_call => |c| if (c.callee == .constant and asks(queue, c.callee.constant.ty))
            try instance.names(queue, &c.callee.constant, depth),
        .drop => |d| {
            const t = try g.placeType(queue.ts, b.locals, b.projections, d.place);
            if (queue.ts.tag(t) != .coroutine) continue;
            switch (try queue.ending(t, if (d.shell) .shell else .whole)) {
                .item => |key| try queue.demand(key, depth + 1),
                .trivial => {},
            }
        },
        else => {},
    };
}

/// Whether `run` could do anything for `b`, which has all its types.
pub fn any(queue: *Queue, b: *const g.Body) bool {
    if (b.session.len != 0) return false;
    for (b.blocks) |block| {
        if (called(queue, block.terminator)) |f| {
            if (queue.q.langOf(f.def) != .next) continue;
            const t = queue.ts.items(f.args)[0].term();
            if (queue.ts.tag(t) == .coroutine or queue.q.lang(.walk) != null and queue.ts.tag(t) == .adt) return true;
        }
    }
    return false;
}

/// The function that a call names, with its arguments.
fn called(queue: *Queue, t: g.Terminator) ?@FieldType(ty.Kind, "fn_def") {
    if (t != .call or t.call.callee != .constant or queue.ts.tag(t.call.callee.constant.ty) != .fn_def) return null;
    const f = queue.ts.get(t.call.callee.constant.ty).fn_def;
    if (f.def.isMade() or f.args == T.no_args or queue.ts.items(f.args)[0].sort != .ty) return null;
    return f;
}

/// The type of a walk and how a graph writes that one is made.
const Made = struct { ty: T, kind: g.Aggregate };

/// The walk that the iterator type `t` says it runs a loop with. Null if more is to be done than to make it.
fn runOf(q: *Queue, t: T, depth: u32) !?Made {
    const method = q.q.lang(.walk_run) orelse return null;
    const list = try q.ts.list(&.{.of(.ty, t)});
    const key = try q.ts.make(.{ .fn_def = .{ .def = method, .args = list } });
    const b = try instance.open(q, key, depth) orelse return null;
    // What a function that yields does itself: it makes the walk of its one argument.
    if (b.args != 1 or b.blocks.len != 1 or b.blocks[0].terminator != .return_) return null;
    const all = b.statementsOf(b.blocks[0]);
    if (all.len != 1 or all[0] != .assign or all[0].assign.value != .aggregate) return null;
    const makes = all[0].assign.value.aggregate;
    if (makes.kind != .coroutine or makes.fields.len != 1) return null;
    // It must capture the iterator and not a part of it.
    const given = b.operands[makes.fields.start];
    if (given != .move or given.move.path.len != 0 or @backingInt(given.move.local) != 1) return null;
    const made = b.locals[0].ty;
    return if (q.ts.tag(made) == .coroutine) .{ .ty = made, .kind = makes.kind } else null;
}

/// `b` with its walks in place. `depth` is that of its instance.
pub fn run(queue: *Queue, b: g.Body, depth: u32) !g.Body {
    // Its panics name the place of its caller, and those of a walk must not.
    const kind = queue.q.kind(b.owner);
    if ((kind == .fn_ or kind == .assoc_fn) and try queue.dispatch.tracks(queue, b.owner)) return b;
    const a = queue.scratch;
    var w: Walks = .{
        .queue = queue,
        .a = a,
        .ts = queue.ts,
        .depth = depth,
        .ends = .{ .queue = queue, .a = a, .depth = depth },
        .h = try .of(a, queue.ts, b),
    };
    for (0..b.blocks.len) |i| {
        const added = w.h.blocks.items.len;
        w.blocks_max = added + limits.blocks;
        w.turns_first = w.turns.items.len;
        try w.advance(i);
        // The loops inside of the walk that this put in place are in the blocks that it added.
        var at = added;
        while (at < w.h.blocks.items.len) : (at += 1) try w.advance(at);
    }
    if (w.steps_left == limits.steps) return b;
    try w.h.unmark();
    try thread.run(&w.h, w.turns.items);
    var out = w.h.view();
    // Drops of other functions are in it now, so no part of the locals belongs to drops alone.
    out.owing = std.math.maxInt(u32);
    return tidy.tidy(a, out);
}

pub const Walks = struct {
    queue: *Queue,
    a: A,
    ts: ty.Types,
    depth: u32,
    h: Host,
    ends: inert.Ends,
    /// Each step that changes the function takes one.
    steps_left: usize = limits.steps,
    /// How many blocks the function can have when the loop at hand is done.
    blocks_max: usize = 0,
    /// How many it can have when the step at hand is done.
    step_max: usize = 0,
    turns: List(thread.Turn) = .empty,
    /// The first turn of the loop at hand.
    turns_first: usize = 0,
    /// The functions that are in place, each behind the one that it stands in.
    placed: List(Placed) = .empty,
    origins: apart.Origins = .{},

    /// Takes every step that is possible for the call that block `at` ends with. Each step is towards one more walk in
    /// place, so none is of use when there can be no more.
    fn advance(w: *Walks, at: usize) !void {
        while (w.steps_left != 0 and w.turns.items.len < thread.limits.walks) : (w.steps_left -= 1) {
            w.step_max = w.h.blocks.items.len;
            if (!try w.step(@intCast(at))) return;
            assert(w.h.blocks.items.len <= w.step_max);
        }
    }

    /// The most blocks that `endAll` adds for values of `parts`.
    pub fn endingMax(w: *Walks, parts: []const T) !usize {
        return Host.endMax(try w.ends.count(parts), w.queue.edges != .none);
    }

    /// Lets the step at hand add up to so many blocks. False, and nothing may change, if the loop has no room for them.
    pub fn reserve(w: *Walks, blocks: usize) bool {
        w.step_max = w.h.blocks.items.len + blocks;
        return w.step_max <= w.blocks_max;
    }

    /// In how many places one of `locals` ends.
    pub fn endCount(w: *const Walks, locals: *const Set) usize {
        var n: usize = 0;
        for (w.h.blocks.items) |block| n += @intFromBool(endsOneOf(block.terminator, locals));
        return n;
    }

    /// One step towards the walk that block `at` asks being in place. False if it asks none, one that can never be, or
    /// one for which there is no room.
    fn step(w: *Walks, at: u32) !bool {
        const asked = called(w.queue, w.h.blocks.items[at].terminator) orelse return false;
        if (w.queue.q.langOf(asked.def) != .next) return false;
        const c = w.h.blocks.items[at].terminator.call;
        if (c.args.len != 1) return false;
        const receiver = w.h.operands.items[c.args.start];
        if (receiver == .constant) return false;
        const p = if (receiver == .copy) receiver.copy else receiver.move;
        if (p.path.len != 0) return false;
        const lent = switch (try w.lender(p.local)) {
            .no => return false,
            .part => |l| return holder.split(w, l),
            .lent => |x| x,
        };
        const root = lent.walk;
        const t = w.h.locals.items[@backingInt(root)].ty;
        if (w.ts.items(asked.args)[0].term() != t) return false;
        if (w.ts.tag(t) != .coroutine) return w.wrap(at, lent, t);
        const members = switch (try w.study(lent)) {
            .no => return false,
            .maker => |block| return w.make(block),
            .part => |l| return holder.split(w, l),
            .ready => |x| x,
        };
        if (!try w.canShare(members)) return false;
        return w.place(at, lent, members, t);
    }

    const Lent = struct {
        walk: g.Local,
        /// The references on the way from the walk to its `next`, and where the first is made.
        by: []const g.Local,
        first: Site,
    };

    const Lender = union(enum) {
        no,
        /// A field of this local is borrowed.
        part: g.Local,
        lent: Lent,
    };

    /// Which local `from` borrows, if `from` is made in one place and only used for one call.
    fn lender(w: *Walks, from: g.Local) !Lender {
        var by: List(g.Local) = .empty;
        var at = from;
        while (by.items.len < 8) {
            if (@backingInt(at) <= w.h.b.args) return .no;
            try by.append(w.a, at);
            const made = try w.only(at) orelse return .no;
            const value = w.h.list(w.h.blocks.items[made.block].statements)[made.statement].assign.value;
            switch (value) {
                .use => |op| {
                    const p = switch (op) {
                        .copy, .move => |p| p,
                        .constant => return .no,
                    };
                    if (p.path.len != 0) return .no;
                    at = p.local;
                },
                .ref => |x| {
                    if (x.kind == .shared or x.kind == .fake) return .no;
                    if (x.place.path.len == 0) {
                        return .{ .lent = .{ .walk = x.place.local, .by = by.items, .first = made } };
                    }
                    const first = w.h.projections.items[x.place.path.start];
                    if (first == .field) {
                        const t = try g.placeType(w.ts, w.h.locals.items, w.h.projections.items, x.place);
                        const takes = w.ts.tag(t) == .coroutine or
                            w.ts.tag(t) == .adt and
                                try w.runsItself(t);
                        return if (takes) .{ .part = x.place.local } else .no;
                    }
                    if (x.place.path.len != 1 or first != .deref) return .no;
                    at = x.place.local;
                },
                else => return .no,
            }
        }
        return .no;
    }

    /// Where `l` is assigned, if that is one statement and one other thing uses it.
    fn only(w: *Walks, l: g.Local) !?Site {
        const Count = struct {
            l: g.Local,
            n: u32 = 0,

            pub fn at(s: *@This(), p: g.Place, how: flow.How) !void {
                if (p.local == s.l and how != .live and how != .dead) s.n += 1;
            }
        };
        var count: Count = .{ .l = l };
        var found: ?Site = null;
        const b = w.h.view();
        for (w.h.blocks.items, 0..) |block, i| {
            for (w.h.list(block.statements), 0..) |st, n| {
                const before = count.n;
                try flow.visit(&b, st, &count);
                if (count.n == before or st != .assign or st.assign.place.local != l) continue;
                if (found != null or st.assign.place.path.len != 0 or count.n != before + 1) return null;
                found = .{ .block = @intCast(i), .statement = @intCast(n) };
            }
            try flow.visit(&b, block.terminator, &count);
        }
        return if (count.n == 2) found else null;
    }

    const Study = union(enum) {
        no,
        /// The call in this block makes the walk.
        maker: u32,
        /// The walk comes out of a field of this local.
        part: g.Local,
        /// The locals that the walk is in, one after the other.
        ready: Set,
    };

    /// `x` where the statement is `place = move x.field`, with all of the place.
    pub fn takenField(w: *const Walks, st: g.Statement) ?g.Local {
        const from = (flow.taken(st) orelse return null).from;
        return if (from.path.len != 0 and w.h.projections.items[from.path.start] == .field) from.local else null;
    }

    /// `l`, and each local that its value is moved from or to. Null if one has another type or belongs to the caller:
    /// that gives or takes a value in one piece, and nobody here knows the state of a walk in it.
    pub fn movedThrough(w: *const Walks, l: g.Local) !?Set {
        const locals = w.h.locals.items;
        var set: Set = try .initEmpty(w.a, locals.len);
        set.set(@backingInt(l));
        var again = true;
        while (again) {
            again = false;
            for (w.h.blocks.items) |block| {
                for (w.h.list(block.statements)) |st| {
                    const m = moved(st) orelse continue;
                    if (set.isSet(@backingInt(m.to)) == set.isSet(@backingInt(m.from))) continue;
                    if (locals[@backingInt(m.to)].ty != locals[@backingInt(m.from)].ty) return null;
                    set.set(@backingInt(m.to));
                    set.set(@backingInt(m.from));
                    again = true;
                }
            }
        }
        for (0..w.h.b.args + 1) |x| if (set.isSet(x)) return null;
        return set;
    }

    fn study(w: *Walks, lent: Lent) !Study {
        const set = try w.movedThrough(lent.walk) orelse return .no;
        const b = w.h.view();
        var maker: ?u32 = null;
        for (w.h.blocks.items, 0..) |block, i| {
            for (w.h.list(block.statements), 0..) |st, n| {
                if (!try involves(&b, st, &set)) continue;
                switch (st) {
                    .storage_live, .storage_dead => continue,
                    .assign => |x| {
                        if (moved(st) != null) continue;
                        if (x.place.path.len == 0 and
                            x.value == .aggregate and
                            x.value.aggregate.kind == .coroutine)
                        {
                            // Another walk can be made of this one, and stay as it is where a loop had no room.
                            if (try flow.readsOneOf(&b, x.value, &set)) return .no;
                            continue;
                        }
                        if (w.takenField(st)) |from| return .{ .part = from };
                        if (lent.first.block == i and lent.first.statement == n) continue;
                        return .no;
                    },
                    else => return .no,
                }
            }
            if (!try involves(&b, block.terminator, &set)) continue;
            switch (block.terminator) {
                .drop => |x| if (x.place.path.len != 0 or x.shell or x.with != null) return .no,
                .call => |x| {
                    if (x.dest.path.len != 0 or !set.isSet(@backingInt(x.dest.local))) return .no;
                    maker = @intCast(i);
                },
                else => return .no,
            }
        }
        return if (maker) |x| .{ .maker = x } else .{ .ready = set };
    }

    /// Whether one set of locals is enough for all of `members`.
    ///
    /// A walk that stands inside one that is in place already seems to be made again in every turn, as the test of the
    /// outer state leads to its first statement too. A copy of the graph without these tests runs the same way, so what
    /// holds in it holds. The graph itself keeps them until all walks are in place: without them a small body stands
    /// there several times, and a walk in it would be asked in several places.
    fn canShare(w: *Walks, members: Set) !bool {
        if (members.count() == 1) return true;
        const b = w.h.view();
        if (try apart.apart(w.a, &b, &w.origins, members)) return true;
        if (w.turns.items.len == w.turns_first) return false;
        var copy: Host = try .of(w.a, w.ts, b);
        // The loops before this one say nothing here.
        const turns = try w.a.dupe(thread.Turn, w.turns.items[w.turns_first..]);
        // The size of a body does not matter here, and this says that there is one.
        for (turns) |*turn| turn.yields = 1;
        try thread.run(&copy, turns);
        const threaded = copy.view();
        var same = try members.clone(w.a);
        try same.resize(w.a, threaded.locals.len, false);
        return apart.apart(w.a, &threaded, &w.origins, same);
    }

    /// Whether the type `t` says how it runs a loop.
    fn runsItself(w: *Walks, t: T) !bool {
        return try w.queue.implements(w.queue.q.lang(.walk) orelse return false, t) orelse false;
    }

    /// A new block that goes on behind the call that `at` ends with, and stores what is in `ret` where that would. Null
    /// if the call never returns.
    fn store(w: *Walks, at: g.BlockInfo, ret: g.Local) !?g.Block {
        const c = at.terminator.call;
        return try w.h.add(.{
            .origin = at.origin,
            .crate = at.crate,
            .cleanup = at.cleanup,
            .terminator = .{ .goto = c.target orelse return null },
            .statements = try w.h.say(&.{.{ .assign = .{
                .place = c.dest,
                .value = .{ .use = .{ .move = .of(ret) } },
            } }}),
        });
    }

    /// Puts a function in place whose call gives one of `locals` its value. False if none can be.
    fn makeOneOf(w: *Walks, locals: *const Set) !bool {
        for (w.h.blocks.items, 0..) |block, i| {
            if (block.terminator != .call) continue;
            const c = block.terminator.call;
            if (c.dest.path.len != 0 or !locals.isSet(@backingInt(c.dest.local))) continue;
            if (try w.make(@intCast(i))) return true;
        }
        return false;
    }

    /// A function that is in place in the blocks `first..end`: one that makes a walk or its iterator, or the `next` of
    /// a walk. Block `call` ended with its call.
    const Placed = struct { key: T, first: usize, end: usize, call: u32 };

    /// Whether `block` came with the function `key`, or with one that this called.
    fn inside(w: *const Walks, block: u32, key: T) bool {
        var at = block;
        var i = w.placed.items.len;
        while (i != 0) {
            i -= 1;
            const p = w.placed.items[i];
            if (at < p.first or at >= p.end) continue;
            if (p.key == key) return true;
            at = p.call;
        }
        return false;
    }

    /// The function `key` for the call in `block`. Null if it has no body, or if the block came with the same function:
    /// one that comes back to itself stays a call the second time, or it would take all of the loop's room.
    fn opened(w: *Walks, block: u32, key: T) !?g.Body {
        return if (w.inside(block, key)) null else instance.open(w.queue, key, w.depth + 1);
    }

    /// Puts what `opened` gave in the place of the call in `block`.
    fn enter(w: *Walks, block: u32, key: T, guest: *const g.Body, into: Host.Into) !Host.Put {
        const first = w.h.blocks.items.len;
        const put = try w.h.put(guest, into, &w.ends);
        try w.placed.append(w.a, .{ .key = key, .first = first, .end = w.h.blocks.items.len, .call = block });
        w.h.blocks.items[block].terminator = .{ .goto = put.entry };
        return put;
    }

    /// Puts the function in place that the call in `block` names and that makes the walk or its iterator.
    pub fn make(w: *Walks, block: u32) !bool {
        const q = w.queue;
        const at = w.h.blocks.items[block];
        const c = at.terminator.call;
        if (c.callee != .constant or w.ts.tag(c.callee.constant.ty) != .fn_def) return false;
        const key = c.callee.constant.ty;
        const f = w.ts.get(key).fn_def;
        if (f.def.isMade() or q.q.kind(f.def) != .fn_ and q.q.kind(f.def) != .assoc_fn) return false;
        if (try q.dispatch.rule(q, c.callee) != null) return false;
        const guest = try w.opened(block, key) orelse return false;
        if (guest.blocks.len > limits.maker or guest.asms.len != 0 or guest.spread or guest.session.len != 0) {
            return false;
        }
        if (guest.args != c.args.len or !w.reserve(guest.blocks.len + 1)) return false;
        for (guest.blocks) |x| if (x.terminator == .tail_call) return false;
        const ret = try w.h.local(guest.locals[0].ty, at.origin);
        const back = try w.store(at, ret);
        const into: Host.Into = .{ .ret = ret, .done = back, .unwind = c.unwind, .cleanup = at.cleanup };
        const put = try w.enter(block, key, &guest, into);
        var all: List(g.Statement) = .empty;
        try all.appendSlice(w.a, w.h.list(at.statements));
        for (0..c.args.len) |i| {
            const to: g.Local = @fromBackingInt(@backingInt(put.args) + @as(u32, @intCast(i)));
            try all.append(w.a, .{ .assign = .{
                .place = .of(to),
                .value = .{ .use = w.h.operands.items[c.args.start + i] },
            } });
        }
        const said = try w.h.say(all.items);
        w.h.blocks.items[block].statements = said;
        return true;
    }

    /// Where a walk of `members` was made, its state and what it captures are stored in `frame`. Where it was moved or
    /// lent nothing is left, and where it ended `ender` stands. Without one it is only said that the walk is over.
    fn dissolve(w: *Walks, lent: Lent, members: *const Set, frame: graft.Frame, ender: ?*const g.Body) !void {
        const h = &w.h;
        const state_type = h.locals.items[@backingInt(frame.state)].ty;
        const start: g.Operand = .{ .constant = .{
            .ty = state_type,
            .value = .{ .term = try g.integerTerm(w.ts, state_type, 0) },
        } };
        var gone = try members.clone(w.a);
        for (lent.by) |l| gone.set(@backingInt(l));
        var all: List(g.Statement) = .empty;
        const n = h.blocks.items.len;
        for (0..n) |i| {
            const block = h.blocks.items[i];
            if (!try flow.blockInvolves(&h.view(), block, &gone)) continue;
            all.clearRetainingCapacity();
            for (h.list(block.statements)) |st| {
                switch (st) {
                    .storage_live, .storage_dead => |l| if (gone.isSet(@backingInt(l))) continue,
                    .assign => |x| if (x.place.path.len == 0 and gone.isSet(@backingInt(x.place.local))) {
                        // A reference to the walk, or a move of it.
                        if (x.value != .aggregate) continue;
                        const fields = x.value.aggregate.fields;
                        if (fields.len != frame.captured.len) return error.InvalidRecord;
                        try all.append(w.a, .{ .assign = .{ .place = .of(frame.state), .value = .{ .use = start } } });
                        for (frame.captured, fields.start..) |part, k| {
                            try all.append(w.a, .{ .assign = .{
                                .place = .of(part),
                                .value = .{ .use = h.operands.items[k] },
                            } });
                        }
                        continue;
                    },
                    else => {},
                }
                try all.append(w.a, st);
            }
            if (endsOneOf(block.terminator, members)) {
                const x = block.terminator.drop;
                const entry = if (ender) |e| (try h.put(e, .{
                    .ret = try h.local(.unit, block.origin),
                    .done = x.target,
                    .unwind = x.unwind,
                    .cleanup = block.cleanup,
                    .frame = frame,
                }, &w.ends)).entry else over: {
                    try h.over(&all, x.place.local);
                    break :over x.target;
                };
                h.blocks.items[i].terminator = .{ .goto = entry };
            }
            const said = try h.say(all.items);
            h.blocks.items[i].statements = said;
        }
    }

    /// Takes the walk apart that `members` hold: its frame becomes locals, and its functions stand where `next` was
    /// called and where the walk ends.
    fn place(w: *Walks, at: u32, lent: Lent, members: Set, t: T) !bool {
        assert(w.turns.items.len < thread.limits.walks);
        const q = w.queue;
        const h = &w.h;
        const c = h.blocks.items[at].terminator.call;
        const key = c.callee.constant.ty;
        const guest = try w.opened(at, key) orelse return false;
        if (!try graft.fits(&guest)) return false;
        const ender: ?g.Body = ender: {
            const end = try w.ends.of(t) orelse break :ender null;
            const ender = try instance.open(q, end, w.depth + 1) orelse return false;
            if (!try graft.fits(&ender)) return false;
            break :ender ender;
        };
        const shape = try callable.frame(q, t);
        assert(shape.fields.len >= 2);
        const elems = w.ts.items(w.ts.get(shape.fields[1]).tuple.elems);
        const captured = try w.a.alloc(T, elems.len);
        for (elems, captured) |elem, *to| to.* = try q.concrete(elem.term(), T.no_args);
        const captured_end = try w.endingMax(captured);
        const enders = if (ender) |*e| w.endCount(&members) * graft.sizeMax(e, captured_end) else 0;
        // One more block can store the answer.
        if (!w.reserve(graft.sizeMax(&guest, captured_end) + enders + 1)) return false;
        const origin = h.locals.items[@backingInt(lent.walk)].origin;
        const parts = try w.a.alloc(g.Local, captured.len);
        for (captured, parts) |part, *to| to.* = try h.local(part, origin);
        const kept = try w.a.alloc(g.Local, shape.fields.len - 2);
        for (shape.fields[2..], kept) |field, *to| to.* = try h.local(try q.concrete(field, T.no_args), origin);
        const state = try h.local(shape.fields[0], origin);
        const frame: graft.Frame = .{ .whole = lent.walk, .state = state, .captured = parts, .kept = kept };

        try w.dissolve(lent, &members, frame, if (ender) |*e| e else null);

        const block = h.blocks.items[at];
        var answer = c.dest.local;
        var done = c.target;
        if (c.dest.path.len != 0) {
            answer = try h.local(guest.locals[0].ty, block.origin);
            done = try w.store(block, answer);
        }
        const put = try w.enter(at, key, &guest, .{
            .ret = answer,
            .done = done,
            .unwind = c.unwind,
            .cleanup = block.cleanup,
            .frame = frame,
        });
        var it = members.iterator(.{});
        while (it.next()) |l| {
            for ([_][]const g.Local{ parts, kept }) |of| try w.origins.add(w.a, of, @fromBackingInt(@intCast(l)));
            h.locals.items[l].ty = .unit;
        }
        for (lent.by) |l| h.locals.items[@backingInt(l)].ty = .unit;
        try w.turns.append(w.a, .{
            .state = state,
            .entry = put.entry,
            .after = done,
            .yields = shape.states - fixed,
            .fixed = fixed,
            .answer = answer,
        });
        return true;
    }

    /// An iterator of another kind whose type says how it runs a loop: the walk that this gives takes its place.
    fn wrap(w: *Walks, at: u32, lent: Lent, t: T) !bool {
        const q = w.queue;
        const h = &w.h;
        if (lent.walk == .ret or !try w.runsItself(t)) return false;
        if (@backingInt(lent.walk) <= h.b.args) return w.settle(lent.walk);
        const walk = try runOf(q, t, w.depth + 1) orelse return false;
        const self = try w.ts.list(&.{.of(.ty, walk.ty)});
        const c = h.blocks.items[at].terminator.call;
        const callee = try w.ts.make(.{ .fn_def = .{
            .def = w.ts.get(c.callee.constant.ty).fn_def.def,
            .args = self,
        } });
        const guest = try instance.open(q, callee, w.depth + 1) orelse return false;
        if (guest.locals[0].ty != try g.placeType(w.ts, h.locals.items, h.projections.items, c.dest)) return false;
        // Whatever held the iterator may have left out its end, if that does nothing. Then the end of what takes its
        // place has to do nothing too, and `run` can make a value that needs one.
        if (try w.ends.of(t) == null and try w.ends.of(walk.ty) != null) return false;
        var set: Set = try .initEmpty(w.a, h.locals.items.len);
        set.set(@backingInt(lent.walk));
        const b = h.view();
        var makers: usize = 0;
        for (h.blocks.items, 0..) |block, i| {
            for (h.list(block.statements), 0..) |st, n| {
                if (!try involves(&b, st, &set) or st == .storage_live or st == .storage_dead) continue;
                if (lent.first.block == i and lent.first.statement == n) continue;
                if (st != .assign or st.assign.place.local != lent.walk or st.assign.place.path.len != 0) return false;
                if (try flow.readsOneOf(&b, st.assign.value, &set)) return false;
            }
            if (!try involves(&b, block.terminator, &set)) continue;
            switch (block.terminator) {
                .drop => |x| if (x.place.path.len != 0 or x.shell or x.with != null) return false,
                .call => |x| {
                    if (x.dest.local != lent.walk or x.dest.path.len != 0) return false;
                    for (h.operands.items[x.args.start..][0..x.args.len]) |op| {
                        if (op != .constant and (if (op == .copy) op.copy else op.move).local == lent.walk) {
                            return false;
                        }
                    }
                    makers += 1;
                },
                else => return false,
            }
        }
        // What makes the iterator goes in place first, as it does for a walk. Where the room ends before the innermost
        // walk, a call that is left passes all of the chain that it holds by value, at each level again.
        if (try w.movedThrough(lent.walk)) |through| if (try w.makeOneOf(&through)) return true;
        if (!w.reserve(makers)) return false;
        try w.enclose(lent, &set, walk);
        h.blocks.items[at].terminator.call.callee.constant.ty = callee;
        return true;
    }

    /// Wherever the iterator that `lent` names is made, `walk` is made of it, and that is lent and ended. `named` has
    /// that iterator alone.
    fn enclose(w: *Walks, lent: Lent, named: *const Set, walk: Made) !void {
        const h = &w.h;
        const old = h.locals.items[@backingInt(lent.walk)];
        const origin = old.origin;
        // The graph has no end for a value of such a type, so it is over at the latest where the next one is made. A
        // type that has an end is not marked there, as the next one may be made of a walk that lives already.
        const has_no_end = try w.queue.ending(old.ty, .whole) == .trivial;
        const before = try h.local(old.ty, origin);
        const after = try h.local(try w.queue.concrete(walk.ty, T.no_args), origin);
        const fields: g.Range = .{ .start = try graft.index(h.operands.items.len), .len = 1 };
        try h.operands.append(w.a, .{ .move = .of(before) });
        const begin: g.Statement = .{ .assign = .{
            .place = .of(after),
            .value = .{ .aggregate = .{ .kind = walk.kind, .fields = fields } },
        } };
        var all: List(g.Statement) = .empty;
        const n = h.blocks.items.len;
        for (0..n) |i| {
            const block = h.blocks.items[i];
            if (!try flow.blockInvolves(&h.view(), block, named)) continue;
            all.clearRetainingCapacity();
            for (h.list(block.statements), 0..) |st, k| switch (st) {
                .storage_live, .storage_dead => |l| if (l != lent.walk) try all.append(w.a, st),
                .assign => |x| if (lent.first.block == i and lent.first.statement == k) {
                    var ref = x;
                    ref.value.ref.place = .of(after);
                    try all.append(w.a, .{ .assign = ref });
                } else if (x.place.local == lent.walk) {
                    if (has_no_end) try h.over(&all, lent.walk);
                    try all.append(w.a, .{ .assign = .{ .place = .of(before), .value = x.value } });
                    try all.append(w.a, begin);
                } else try all.append(w.a, st),
                else => try all.append(w.a, st),
            };
            const said = try h.say(all.items);
            h.blocks.items[i].statements = said;
            switch (block.terminator) {
                .drop => |x| if (x.place.local == lent.walk) {
                    h.blocks.items[i].terminator.drop.place = .of(after);
                },
                .call => |x| if (x.dest.local == lent.walk) {
                    h.blocks.items[i].terminator.call.dest = .of(before);
                    if (x.target) |to| {
                        all.clearRetainingCapacity();
                        if (has_no_end) try h.over(&all, lent.walk);
                        try all.append(w.a, begin);
                        const via = try h.add(.{
                            .origin = block.origin,
                            .crate = block.crate,
                            .cleanup = block.cleanup,
                            .statements = try h.say(all.items),
                            .terminator = .{ .goto = to },
                        });
                        h.blocks.items[i].terminator.call.target = via;
                    }
                },
                else => {},
            }
        }
        h.locals.items[@backingInt(lent.walk)].ty = .unit;
        try w.origins.add(w.a, &.{after}, lent.walk);
        const ref = try w.ts.make(.{ .ref = .{ .ty = walk.ty, .mutability = .mut, .region = .re_erased } });
        for (lent.by) |l| h.locals.items[@backingInt(l)].ty = ref;
    }

    /// The argument `l` is moved into a local at once, and that is used from there on. So the caller sees the same.
    fn settle(w: *Walks, l: g.Local) !bool {
        const h = &w.h;
        if (h.b.spread) return false;
        const Back = struct {
            found: bool = false,

            fn each(s: *@This(), to: g.Block) A.Error!void {
                if (to == .entry) s.found = true;
            }
        };
        var back: Back = .{};
        for (h.blocks.items) |block| {
            if (block.terminator == .tail_call) return false;
            try flow.successors(h.targets.items, block.terminator, &back, Back.each);
        }
        // The first block would move it once for each turn.
        if (back.found) return false;
        const Home = struct {
            from: g.Local,
            to: g.Local,

            pub fn at(m: @This(), p: g.Place) !g.Place {
                return .{ .local = if (p.local == m.from) m.to else p.local, .path = p.path };
            }
        };
        const info = h.locals.items[@backingInt(l)];
        const home = try h.local(info.ty, info.origin);
        var m: graft.Change(Home) = .{ .h = h, .of = .{ .from = l, .to = home } };
        var named: Set = try .initEmpty(w.a, h.locals.items.len);
        named.set(@backingInt(l));
        var all: List(g.Statement) = .empty;
        for (0..h.blocks.items.len) |i| {
            const block = h.blocks.items[i];
            if (i != 0 and !try flow.blockInvolves(&h.view(), block, &named)) continue;
            all.clearRetainingCapacity();
            if (i == 0) {
                try all.append(w.a, .{ .assign = .{ .place = .of(home), .value = .{ .use = .{ .move = .of(l) } } } });
            }
            for (h.list(block.statements)) |st| {
                const made = try graft.mapStatement(&m, st);
                try all.append(w.a, made);
            }
            const said = try h.say(all.items);
            const end = try graft.mapTerminator(&m, block.terminator);
            h.blocks.items[i].statements = said;
            h.blocks.items[i].terminator = end;
        }
        return true;
    }
};
