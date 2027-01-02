//! `for` over a walk puts the walk in place: its function runs the loop and the body stands where it yields.
//!
//! A function that yields is a coroutine, and `for` asks its `next` until that says there is no more. Here the function
//! behind `next` and the one that ends a walk early go into the graph of the loop, the walk's frame becomes locals of
//! the loop, and the tests of its state and of the `Option` go: see `graft.zig` and `thread.zig`. A walk over a walk
//! is then a local of the loop too, so the same is done again until none is left.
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
const numbers = @import("../types/numbers.zig");
const types = @import("../types/mod.zig");
const graft = @import("graft.zig");
const thread = @import("thread.zig");
const callable = @import("callable.zig");
const instance = @import("instance.zig");
const tidy = @import("../flow/drops/tidy.zig");
const Queue = @import("mod.zig").Queue;
const DB = @import("../items/mod.zig").CrateDatabase;
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const List = std.ArrayList;
const T = ty.Ty;
const Host = graft.Host;
const Set = std.DynamicBitSetUnmanaged;

/// A function has this many walks put in place, and grows to this many blocks. Beyond, a loop asks as before.
pub const limits = struct {
    pub const steps = 256;
    pub const blocks = 1 << 14;
    /// Of a function that makes a walk and is put in place for it.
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

/// `b` with its walks in place. `depth` is that of its instance.
pub fn run(queue: *Queue, b: g.Body, depth: u32) !g.Body {
    // Its panics name the place of its caller, and those of a walk must not.
    const kind = queue.q.kind(b.owner);
    if ((kind == .fn_ or kind == .assoc_fn) and try queue.dispatch.tracks(queue, b.owner)) return b;
    const a = queue.scratch;
    var w: Walks = .{ .queue = queue, .a = a, .ts = queue.ts, .depth = depth, .h = try .of(a, queue.ts, b) };
    var left: usize = limits.steps;
    next: while (left != 0) : (left -= 1) {
        if (w.h.blocks.items.len > limits.blocks) break;
        for (0..w.h.blocks.items.len) |i| {
            const f = called(queue, w.h.blocks.items[i].terminator) orelse continue;
            if (queue.q.langOf(f.def) != .next or w.stays.contains(@intCast(i))) continue;
            if (try w.step(@intCast(i))) continue :next;
            try w.stays.put(a, @intCast(i), {});
        }
        break;
    }
    if (!w.changed) return b;
    try thread.run(&w.h, w.turns.items, w.answers.items);
    var out = w.h.view();
    // Drops of other functions are in it now, so no part of the locals belongs to drops alone.
    out.owing = std.math.maxInt(u32);
    return tidy.tidy(a, out);
}

const Site = struct { block: u32, statement: u32 };

const Walks = struct {
    queue: *Queue,
    a: A,
    ts: ty.Types,
    depth: u32,
    h: Host,
    changed: bool = false,
    /// The blocks whose call asks for good.
    stays: std.AutoHashMapUnmanaged(u32, void) = .empty,
    turns: List(thread.Turn) = .empty,
    answers: List(g.Local) = .empty,

    /// Whether a value of `t` has to be ended. If so, what ends it is demanded.
    pub fn owes(w: *Walks, t: T) !bool {
        return switch (try w.queue.ending(t, .whole)) {
            .trivial => false,
            .item => |key| {
                // One of a walk that is put in place too is not needed: see `instance.zig`.
                if (w.ts.tag(t) != .coroutine) try w.queue.demand(key, w.depth + 1);
                return true;
            },
        };
    }

    /// One step towards the walk that block `at` asks being in place. False if it can never be.
    fn step(w: *Walks, at: u32) !bool {
        const c = w.h.blocks.items[at].terminator.call;
        if (c.args.len != 1) return false;
        const receiver = w.h.operands.items[c.args.start];
        if (receiver == .constant) return false;
        const p = if (receiver == .copy) receiver.copy else receiver.move;
        if (p.path.len != 0) return false;
        const lent = switch (try w.lender(p.local)) {
            .no => return false,
            .part => |l| return w.split(l),
            .lent => |x| x,
        };
        const root = lent.walk;
        const t = w.h.locals.items[@backingInt(root)].ty;
        if (w.ts.items(w.ts.get(c.callee.constant.ty).fn_def.args)[0].term() != t) return false;
        if (w.ts.tag(t) != .coroutine) return w.wrap(at, lent, t);
        const members = switch (try w.study(lent)) {
            .no => return false,
            .maker => |block| return w.make(block),
            .part => |l| return w.split(l),
            .ready => |x| x,
        };
        if (!try w.apart(members)) return false;
        return w.place(at, lent, members, t);
    }

    const Lent = struct {
        walk: g.Local,
        /// The references on the way from the walk to its `next`, and where the first is made.
        by: []const g.Local,
        first: Site,

        fn has(l: Lent, x: g.Local) bool {
            return std.mem.findScalar(g.Local, l.by, x) != null;
        }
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
                            w.ts.tag(t) == .adt and try w.implements(w.queue.q.lang(.walk) orelse return .no, t);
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

            pub fn at(s: *@This(), p: g.Place, how: graft.How) !void {
                if (p.local == s.l and how != .live and how != .dead) s.n += 1;
            }
        };
        var count: Count = .{ .l = l };
        var found: ?Site = null;
        const b = w.h.view();
        for (w.h.blocks.items, 0..) |block, i| {
            for (w.h.list(block.statements), 0..) |st, n| {
                const before = count.n;
                try graft.visit(&b, st, &count);
                if (count.n == before or st != .assign or st.assign.place.local != l) continue;
                if (found != null or st.assign.place.path.len != 0 or count.n != before + 1) return null;
                found = .{ .block = @intCast(i), .statement = @intCast(n) };
            }
            try graft.visit(&b, block.terminator, &count);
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

    const Touch = struct {
        set: *const Set,
        hit: bool = false,

        pub fn at(s: *@This(), p: g.Place, _: graft.How) !void {
            if (s.set.isSet(@backingInt(p.local))) s.hit = true;
        }
    };

    fn touches(b: *const g.Body, node: anytype, set: *const Set) !bool {
        var touch: Touch = .{ .set = set };
        try graft.visit(b, node, &touch);
        return touch.hit;
    }

    /// `x` where the statement is `place = move x`, all of both.
    fn moved(st: g.Statement) ?struct { to: g.Local, from: g.Local } {
        if (st != .assign or st.assign.place.path.len != 0 or st.assign.value != .use or st.assign.value.use != .move) {
            return null;
        }
        const from = st.assign.value.use.move;
        return if (from.path.len == 0) .{ .to = st.assign.place.local, .from = from.local } else null;
    }

    /// `x` where the statement is `place = move x.field`, with all of the place.
    fn taken(w: *Walks, st: g.Statement) ?g.Local {
        if (st != .assign or st.assign.place.path.len != 0 or st.assign.value != .use or st.assign.value.use != .move) {
            return null;
        }
        const from = st.assign.value.use.move;
        return if (from.path.len != 0 and w.h.projections.items[from.path.start] == .field) from.local else null;
    }

    fn study(w: *Walks, lent: Lent) !Study {
        const t = w.h.locals.items[@backingInt(lent.walk)].ty;
        var set: Set = try .initEmpty(w.a, w.h.locals.items.len);
        set.set(@backingInt(lent.walk));
        const b = w.h.view();
        var maker: ?u32 = null;
        var again = true;
        while (again) {
            again = false;
            for (w.h.blocks.items, 0..) |block, i| {
                for (w.h.list(block.statements), 0..) |st, n| {
                    if (!try touches(&b, st, &set)) continue;
                    switch (st) {
                        .storage_live, .storage_dead => continue,
                        .assign => |x| {
                            if (moved(st)) |m| {
                                for ([_]g.Local{ m.to, m.from }) |l| {
                                    if (set.isSet(@backingInt(l))) continue;
                                    if (w.h.locals.items[@backingInt(l)].ty != t) return .no;
                                    set.set(@backingInt(l));
                                    again = true;
                                }
                                continue;
                            }
                            if (x.place.path.len == 0 and
                                x.value == .aggregate and
                                x.value.aggregate.kind == .coroutine)
                            {
                                continue;
                            }
                            if (w.taken(st)) |from| return .{ .part = from };
                            if (lent.first.block == i and lent.first.statement == n) continue;
                            return .no;
                        },
                        else => return .no,
                    }
                }
                if (!try touches(&b, block.terminator, &set)) continue;
                switch (block.terminator) {
                    .drop => |x| if (x.place.path.len != 0 or x.shell or x.with != null) return .no,
                    .call => |x| {
                        if (x.dest.path.len != 0 or !set.isSet(@backingInt(x.dest.local))) return .no;
                        maker = @intCast(i);
                    },
                    else => return .no,
                }
            }
        }
        // What came from a caller is in a state that nobody here knows.
        for (0..w.h.b.args + 1) |l| if (set.isSet(l)) return .no;
        return if (maker) |x| .{ .maker = x } else .{ .ready = set };
    }

    /// Whether at no time two of `members` hold a walk, so that one set of locals is enough for all of them. From where
    /// one gets its walk until it gives it away or it ends, control must not come to another.
    ///
    /// A walk that stands inside one that is in place already seems to be made again in every turn, as the test of the
    /// outer state leads to its first statement too. A copy of the graph without these tests runs the same way, so what
    /// holds in it holds. The graph itself keeps them until all walks are in place: without them a small body stands
    /// there several times, and a walk in it would be asked in several places.
    fn apart(w: *Walks, members: Set) !bool {
        if (members.count() == 1) return true;
        const b = w.h.view();
        if (try w.apartIn(&b, members)) return true;
        if (w.turns.items.len == 0) return false;
        var copy: Host = try .of(w.a, w.ts, b);
        const turns = try w.a.dupe(thread.Turn, w.turns.items);
        // The size of a body does not matter here, and this says that there is one.
        for (turns) |*turn| turn.yields = 1;
        try thread.run(&copy, turns, w.answers.items);
        const threaded = copy.view();
        var same = try members.clone(w.a);
        try same.resize(w.a, threaded.locals.len, false);
        return w.apartIn(&threaded, same);
    }

    fn apartIn(w: *Walks, b: *const g.Body, members: Set) !bool {
        for (b.blocks, 0..) |block, i| {
            for (statements(b, block), 0..) |st, n| {
                if (st != .assign or st.assign.place.path.len != 0) continue;
                const l = st.assign.place.local;
                if (!members.isSet(@backingInt(l))) continue;
                var others = try members.clone(w.a);
                others.unset(@backingInt(l));
                if (!try w.alone(b, l, &others, .{ .block = @intCast(i), .statement = @intCast(n + 1) })) return false;
            }
        }
        return true;
    }

    fn statements(b: *const g.Body, block: g.BlockInfo) []const g.Statement {
        return b.statements[block.statements.start..][0..block.statements.len];
    }

    fn alone(w: *Walks, b: *const g.Body, l: g.Local, others: *const Set, start: Site) !bool {
        const Work = struct {
            a: A,
            seen: Set,
            list: List(u32) = .empty,

            fn each(s: *@This(), to: g.Block) A.Error!void {
                if (s.seen.isSet(@backingInt(to))) return;
                s.seen.set(@backingInt(to));
                try s.list.append(s.a, @backingInt(to));
            }
        };
        var work: Work = .{ .a = w.a, .seen = try .initEmpty(w.a, b.blocks.len) };
        var at: ?Site = start;
        while (at) |site| : (at = if (work.list.pop()) |x| .{ .block = x, .statement = 0 } else null) {
            const block = b.blocks[site.block];
            const gone = for (statements(b, block)[site.statement..]) |st| {
                if (moved(st)) |m| if (m.from == l) break true;
                if (st == .storage_live or st == .storage_dead) continue;
                if (try touches(b, st, others)) return false;
            } else false;
            if (gone) continue;
            if (block.terminator == .drop and block.terminator.drop.place.local == l) continue;
            if (try touches(b, block.terminator, others)) return false;
            try graft.successors(b.targets, block.terminator, &work, Work.each);
        }
        return true;
    }

    /// The types of the fields of `t`, if a value of `t` is nothing but its fields.
    fn fieldsOf(w: *Walks, t: T) !?[]const T {
        const q = w.queue;
        switch (w.ts.get(t)) {
            .tuple => |x| {
                const elems = w.ts.items(x.elems);
                const out = try w.a.alloc(T, elems.len);
                for (elems, out) |elem, *to| to.* = elem.term();
                return out;
            },
            .adt => |x| {
                const info = try q.q.adt(x.def);
                if (info.kind != .struct_ or info.flags.manually_drop or info.flags.owned_box) return null;
                // Whoever has the address of a field may rely on where the type puts it.
                const repr = info.repr;
                if (repr.pack != null or repr.alignment != null or repr.simd or repr.scalable) return null;
                // Its own destructor is given all of it.
                if (try w.implements(q.q.lang(.drop) orelse return null, t)) return null;
                const fields = info.variants[0].fields;
                const out = try w.a.alloc(T, fields.len);
                for (fields, out) |id, *to| to.* = try q.concrete(try q.q.typeOf(id), x.args);
                return out;
            },
            else => return null,
        }
    }

    /// Whether what is touched of `set` are fields only.
    const Fields = struct {
        b: *const g.Body,
        set: *const Set,
        ok: bool = true,

        pub fn at(s: *@This(), p: g.Place, _: graft.How) !void {
            if (!s.set.isSet(@backingInt(p.local))) return;
            const steps = s.b.projection(p);
            if (steps.len == 0 or steps[0] != .field) s.ok = false;
        }
    };

    /// Each field of `l` becomes a local, and so for the locals that `l` is moved from and to. A walk that an adapter
    /// holds is then a whole local like any other.
    ///
    /// This keeps the meaning. Nobody borrows such a value whole, so nobody can tell where its fields are. Its type has
    /// no destructor of its own, and its fields end in the order of their declaration, as they did.
    fn split(w: *Walks, l: g.Local) anyerror!bool {
        const h = &w.h;
        const t = h.locals.items[@backingInt(l)].ty;
        const fields = try w.fieldsOf(t) orelse return false;
        var set: Set = try .initEmpty(w.a, h.locals.items.len);
        set.set(@backingInt(l));
        const b = h.view();
        var maker: ?u32 = null;
        var again = true;
        while (again) {
            again = false;
            for (h.blocks.items, 0..) |block, i| {
                for (h.list(block.statements)) |st| {
                    if (!try touches(&b, st, &set) or st == .storage_live or st == .storage_dead) continue;
                    if (moved(st)) |m| {
                        for ([_]g.Local{ m.to, m.from }) |x| {
                            if (set.isSet(@backingInt(x))) continue;
                            if (h.locals.items[@backingInt(x)].ty != t) return false;
                            set.set(@backingInt(x));
                            again = true;
                        }
                        continue;
                    }
                    if (st == .assign and
                        st.assign.place.path.len == 0 and
                        set.isSet(@backingInt(st.assign.place.local)))
                    {
                        // The type that holds this one is finite, so this ends.
                        if (w.taken(st)) |from| return if (set.isSet(@backingInt(from))) false else w.split(from);
                        if (st.assign.value != .aggregate) return false;
                        const made = st.assign.value.aggregate;
                        if (made.kind != .tuple and (made.kind != .adt or made.kind.adt.active_field != null) or
                            made.fields.len != fields.len)
                        {
                            return false;
                        }
                        var touch: Touch = .{ .set = &set };
                        try graft.reads(&b, st.assign.value, &touch);
                        if (touch.hit) return false;
                        continue;
                    }
                    var only_fields: Fields = .{ .b = &b, .set = &set };
                    try graft.visit(&b, st, &only_fields);
                    if (!only_fields.ok) return false;
                }
                if (!try touches(&b, block.terminator, &set)) continue;
                switch (block.terminator) {
                    .drop => |x| if (x.place.path.len == 0 and set.isSet(@backingInt(x.place.local))) {
                        if (x.shell or x.with != null) return false;
                        continue;
                    },
                    .call => |x| {
                        const takes = for (h.operands.items[x.args.start..][0..x.args.len]) |op| {
                            if (op == .move and op.move.path.len == 0 and set.isSet(@backingInt(op.move.local))) {
                                break true;
                            }
                        } else false;
                        if (takes or x.dest.path.len == 0 and set.isSet(@backingInt(x.dest.local))) {
                            maker = @intCast(i);
                            continue;
                        }
                    },
                    .tail_call => return false,
                    else => {},
                }
                var only_fields: Fields = .{ .b = &b, .set = &set };
                try graft.visit(&b, block.terminator, &only_fields);
                if (!only_fields.ok) return false;
            }
        }
        // The caller gives or takes a value in one piece.
        for (0..h.b.args + 1) |x| if (set.isSet(x)) return false;
        if (maker) |x| return w.make(x);

        const first = try w.a.alloc(?u32, h.locals.items.len);
        @memset(first, null);
        var it = set.iterator(.{});
        while (it.next()) |x| {
            first[x] = try graft.index(h.locals.items.len);
            const origin = h.locals.items[x].origin;
            for (fields) |field| _ = try h.local(field, origin);
        }
        const Part = struct {
            h: *const Host,
            first: []const ?u32,

            fn of(m: @This(), x: g.Local) ?u32 {
                const i = @backingInt(x);
                return if (i < m.first.len) m.first[i] else null;
            }

            pub fn at(m: @This(), p: g.Place) !g.Place {
                const start = m.of(p.local) orelse return p;
                const field = m.h.projections.items[p.path.start].field.index;
                return .{
                    .local = @fromBackingInt(start + field),
                    .path = .{ .start = p.path.start + 1, .len = p.path.len - 1 },
                };
            }
        };
        const part: Part = .{ .h = h, .first = first };
        var m: graft.Change(Part) = .{ .h = h, .of = part };
        var all: List(g.Statement) = .empty;
        const n = h.blocks.items.len;
        for (0..n) |i| {
            const block = h.blocks.items[i];
            all.clearRetainingCapacity();
            for (h.list(block.statements)) |st| {
                if (st == .storage_live or st == .storage_dead) {
                    const x = if (st == .storage_live) st.storage_live else st.storage_dead;
                    if (part.of(x)) |start| {
                        for (0..fields.len) |k| {
                            const one: g.Local = @fromBackingInt(start + @as(u32, @intCast(k)));
                            try all.append(
                                w.a,
                                if (st == .storage_live) .{ .storage_live = one } else .{ .storage_dead = one },
                            );
                        }
                        continue;
                    }
                } else if (moved(st)) |x| {
                    if (part.of(x.to)) |to| {
                        const from = part.of(x.from).?;
                        for (0..fields.len) |k| {
                            const j: u32 = @intCast(k);
                            try all.append(w.a, .{ .assign = .{
                                .place = .of(@fromBackingInt(to + j)),
                                .value = .{ .use = .{ .move = .of(@fromBackingInt(from + j)) } },
                            } });
                        }
                        continue;
                    }
                } else if (st == .assign and st.assign.place.path.len == 0) {
                    if (part.of(st.assign.place.local)) |to| {
                        const from = st.assign.value.aggregate.fields.start;
                        for (0..fields.len) |k| {
                            const j: u32 = @intCast(k);
                            try all.append(w.a, .{ .assign = .{
                                .place = .of(@fromBackingInt(to + j)),
                                .value = .{ .use = h.operands.items[from + j] },
                            } });
                        }
                        continue;
                    }
                }
                const made = try graft.mapStatement(&m, st);
                try all.append(w.a, made);
            }
            const said = try h.say(all.items);
            h.blocks.items[i].statements = said;
            if (!try touches(&b, block.terminator, &set)) continue;
            if (block.terminator == .drop and block.terminator.drop.place.path.len == 0) {
                const x = block.terminator.drop;
                const start = part.of(x.place.local).?;
                const parts = try w.a.alloc(g.Local, fields.len);
                for (parts, 0..) |*to, k| to.* = @fromBackingInt(start + @as(u32, @intCast(k)));
                const entry = try h.endAll(parts, block, x.target, x.unwind, w);
                h.blocks.items[i].terminator = .{ .goto = entry };
                continue;
            }
            const made = try graft.mapTerminator(&m, block.terminator);
            h.blocks.items[i].terminator = made;
        }
        it = set.iterator(.{});
        while (it.next()) |x| h.locals.items[x].ty = .unit;
        w.changed = true;
        return true;
    }

    /// Puts the function in place that the call in `block` names and that makes the walk.
    fn make(w: *Walks, block: u32) !bool {
        const q = w.queue;
        const at = w.h.blocks.items[block];
        const c = at.terminator.call;
        const f = called(q, at.terminator) orelse named: {
            if (c.callee != .constant or w.ts.tag(c.callee.constant.ty) != .fn_def) return false;
            const f = w.ts.get(c.callee.constant.ty).fn_def;
            if (f.def.isMade()) return false;
            break :named f;
        };
        if (q.q.kind(f.def) != .fn_ and q.q.kind(f.def) != .assoc_fn) return false;
        const key = c.callee.constant.ty;
        if (try q.dispatch.rule(q, c.callee) != null) return false;
        const target = try q.dispatch.resolve(q, key);
        const guest = try w.open(target) orelse return false;
        if (guest.blocks.len > limits.maker or guest.asms.len != 0 or guest.spread or guest.session.len != 0) {
            return false;
        }
        if (guest.args != c.args.len) return false;
        for (guest.blocks) |x| if (x.terminator == .tail_call) return false;
        const ret = try w.h.local(guest.locals[0].ty, at.origin);
        const back = if (c.target) |to|
            try w.h.add(.{
                .origin = at.origin,
                .crate = at.crate,
                .cleanup = at.cleanup,
                .statements = try w.h.say(&.{.{ .assign = .{
                    .place = c.dest,
                    .value = .{ .use = .{ .move = .of(ret) } },
                } }}),
                .terminator = .{ .goto = to },
            })
        else
            null;
        const put = try w.h.put(&guest, .{ .ret = ret, .done = back, .unwind = c.unwind, .cleanup = at.cleanup }, w);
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
        w.h.blocks.items[block].terminator = .{ .goto = put.entry };
        w.changed = true;
        return true;
    }

    /// The instance `target`, null if it has no source body or must stay a function of its own.
    fn open(w: *Walks, target: T) !?g.Body {
        const q = w.queue;
        if (w.ts.tag(target) != .fn_def) return null;
        const f = w.ts.get(target).fn_def;
        if (q.madeOf(target) == null) {
            if (f.def.isMade() or q.dispatch.forwards.contains(target)) return null;
            const kind = q.q.kind(f.def);
            if (kind != .fn_ and kind != .assoc_fn) return null;
            if (q.q.node(f.def) != .item_fn or q.q.node(f.def).item_fn.body == .none) return null;
            const marks = try q.dispatch.marksOf(q, f.def);
            if (marks.naked or marks.linkage != .external or try q.dispatch.tracks(q, f.def)) return null;
            // A panic in it ends the program, where one in the loop does not.
            if (q.edges != .none and try q.quiet(target)) return null;
        }
        const stored = try q.named(target);
        // Its only instance frees such a graph. See `Stored.leave`.
        if (stored.passed) return null;
        return try instance.raw(q, stored, f.args, w.depth + 1);
    }

    /// Takes the walk apart that `members` hold: its frame becomes locals, and its functions stand where `next` was
    /// called and where the walk ends.
    fn place(w: *Walks, at: u32, lent: Lent, members: Set, t: T) !bool {
        const q = w.queue;
        const h = &w.h;
        const c = h.blocks.items[at].terminator.call;
        const guest = try w.open(try q.dispatch.resolve(q, c.callee.constant.ty)) orelse return false;
        if (!try graft.fits(&guest)) return false;
        const ender: ?g.Body = switch (try q.ending(t, .whole)) {
            .trivial => null,
            .item => |key| ender: {
                const ender = try w.open(try q.dispatch.resolve(q, key)) orelse return false;
                if (!try graft.fits(&ender)) return false;
                break :ender ender;
            },
        };
        const origin = h.locals.items[@backingInt(lent.walk)].origin;
        const shape = try callable.frame(q, t);
        std.debug.assert(shape.fields.len >= 2);
        const captured = w.ts.items(w.ts.get(shape.fields[1]).tuple.elems);
        const parts = try w.a.alloc(g.Local, captured.len);
        for (captured, parts) |part, *to| to.* = try h.local(try q.concrete(part.term(), T.no_args), origin);
        const kept = try w.a.alloc(g.Local, shape.fields.len - 2);
        for (shape.fields[2..], kept) |field, *to| to.* = try h.local(try q.concrete(field, T.no_args), origin);
        const state = try h.local(shape.fields[0], origin);
        const frame: graft.Frame = .{ .state = state, .captured = parts, .kept = kept };
        const start: g.Operand = .{ .constant = .{
            .ty = shape.fields[0],
            .value = .{ .term = try numbers.integerTerm(w.ts, shape.fields[0], 0) },
        } };

        var all: List(g.Statement) = .empty;
        const n = h.blocks.items.len;
        for (0..n) |i| {
            const block = h.blocks.items[i];
            all.clearRetainingCapacity();
            var changed = false;
            for (h.list(block.statements)) |st| {
                switch (st) {
                    .storage_live, .storage_dead => |l| if (members.isSet(@backingInt(l)) or lent.has(l)) {
                        changed = true;
                        continue;
                    },
                    .assign => |x| if (x.place.path.len == 0 and lent.has(x.place.local)) {
                        changed = true;
                        continue;
                    } else if (x.place.path.len == 0 and members.isSet(@backingInt(x.place.local))) {
                        changed = true;
                        if (x.value == .use) continue;
                        const fields = x.value.aggregate.fields;
                        if (fields.len != parts.len) return error.InvalidRecord;
                        try all.append(w.a, .{ .assign = .{ .place = .of(state), .value = .{ .use = start } } });
                        for (parts, fields.start..) |part, k| {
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
            if (changed) {
                const said = try h.say(all.items);
                h.blocks.items[i].statements = said;
            }
            if (block.terminator != .drop or !members.isSet(@backingInt(block.terminator.drop.place.local))) continue;
            const x = block.terminator.drop;
            const entry = if (ender) |*e|
                (try h.put(
                    e,
                    .{
                        .ret = try h.local(.unit, block.origin),
                        .done = x.target,
                        .unwind = x.unwind,
                        .cleanup = block.cleanup,
                        .frame = frame,
                    },
                    w,
                )).entry
            else
                x.target;
            h.blocks.items[i].terminator = .{ .goto = entry };
        }

        const block = h.blocks.items[at];
        var answer = c.dest.local;
        var done = c.target;
        if (c.dest.path.len != 0) {
            answer = try h.local(guest.locals[0].ty, block.origin);
            if (c.target) |to| {
                done = try h.add(.{
                    .origin = block.origin,
                    .crate = block.crate,
                    .cleanup = block.cleanup,
                    .statements = try h.say(&.{.{ .assign = .{
                        .place = c.dest,
                        .value = .{ .use = .{ .move = .of(answer) } },
                    } }}),
                    .terminator = .{ .goto = to },
                });
            }
        }
        const put = try h.put(
            &guest,
            .{ .ret = answer, .done = done, .unwind = c.unwind, .cleanup = block.cleanup, .frame = frame },
            w,
        );
        h.blocks.items[at].terminator = .{ .goto = put.entry };
        var it = members.iterator(.{});
        while (it.next()) |l| h.locals.items[l].ty = .unit;
        for (lent.by) |l| h.locals.items[@backingInt(l)].ty = .unit;
        try w.turns.append(w.a, .{
            .state = state,
            .entry = put.entry,
            .after = done,
            .yields = shape.states - fixed,
            .fixed = fixed,
        });
        try w.answers.append(w.a, answer);
        w.changed = true;
        return true;
    }

    /// An iterator of another kind whose type says how it runs a loop: the walk that this gives takes its place.
    fn wrap(w: *Walks, at: u32, lent: Lent, t: T) !bool {
        const q = w.queue;
        const h = &w.h;
        const trait = q.q.lang(.walk) orelse return false;
        const method = q.q.lang(.walk_run) orelse return false;
        if (lent.walk == .ret or !try w.implements(trait, t)) return false;
        if (@backingInt(lent.walk) <= h.b.args) return w.settle(lent.walk);
        const list = try w.ts.list(&.{.of(.ty, t)});
        const run_ = try w.open(try q.dispatch.resolve(
            q,
            try w.ts.make(.{ .fn_def = .{ .def = method, .args = list } }),
        )) orelse return false;
        // What a function that yields does itself: it makes the walk of its one argument.
        if (run_.args != 1 or
            run_.blocks.len != 1 or
            run_.blocks[0].terminator != .return_ or
            run_.blocks[0].statements.len != 1)
        {
            return false;
        }
        const only_ = run_.statements[run_.blocks[0].statements.start];
        if (only_ != .assign or
            only_.assign.value != .aggregate or
            only_.assign.value.aggregate.kind != .coroutine or
            only_.assign.value.aggregate.fields.len != 1)
        {
            return false;
        }
        // It must capture the iterator and not a part of it.
        const given = run_.operands[only_.assign.value.aggregate.fields.start];
        if (given != .move or given.move.path.len != 0 or @backingInt(given.move.local) != 1) return false;
        const made = run_.locals[0].ty;
        if (w.ts.tag(made) != .coroutine) return false;
        const self = try w.ts.list(&.{.of(.ty, made)});
        const c = h.blocks.items[at].terminator.call;
        const callee = try w.ts.make(.{ .fn_def = .{
            .def = w.ts.get(c.callee.constant.ty).fn_def.def,
            .args = self,
        } });
        const guest = try w.open(try q.dispatch.resolve(q, callee)) orelse return false;
        if (guest.locals[0].ty != try g.placeType(w.ts, h.locals.items, h.projections.items, c.dest)) return false;
        // The loop has a drop only where the iterator owes one. If it owes none, neither may its walk.
        if (try q.ending(t, .whole) == .trivial) switch (try q.ending(made, .whole)) {
            .trivial => {},
            .item => |key| {
                const ender = try w.open(try q.dispatch.resolve(q, key)) orelse return false;
                for (ender.blocks) |x| {
                    if (x.terminator == .drop and
                        try w.owes(try g.placeType(w.ts, ender.locals, ender.projections, x.terminator.drop.place)))
                    {
                        return false;
                    }
                }
            },
        };
        var set: Set = try .initEmpty(w.a, h.locals.items.len);
        set.set(@backingInt(lent.walk));
        const b = h.view();
        for (h.blocks.items, 0..) |block, i| {
            for (h.list(block.statements), 0..) |st, n| {
                if (!try touches(&b, st, &set) or st == .storage_live or st == .storage_dead) continue;
                if (lent.first.block == i and lent.first.statement == n) continue;
                if (st != .assign or st.assign.place.local != lent.walk or st.assign.place.path.len != 0) return false;
                var touch: Touch = .{ .set = &set };
                try graft.reads(&b, st.assign.value, &touch);
                if (touch.hit) return false;
            }
            if (!try touches(&b, block.terminator, &set)) continue;
            switch (block.terminator) {
                .drop => |x| if (x.place.path.len != 0 or x.shell or x.with != null) return false,
                .call => |x| {
                    if (x.dest.local != lent.walk or x.dest.path.len != 0) return false;
                    for (h.operands.items[x.args.start..][0..x.args.len]) |op| {
                        if (op != .constant and (if (op == .copy) op.copy else op.move).local == lent.walk) {
                            return false;
                        }
                    }
                },
                else => return false,
            }
        }

        const origin = h.locals.items[@backingInt(lent.walk)].origin;
        const before = try h.local(t, origin);
        const after = try h.local(try q.concrete(made, T.no_args), origin);
        const fields: g.Range = .{ .start = try graft.index(h.operands.items.len), .len = 1 };
        try h.operands.append(w.a, .{ .move = .of(before) });
        const begin: g.Statement = .{ .assign = .{
            .place = .of(after),
            .value = .{ .aggregate = .{ .kind = only_.assign.value.aggregate.kind, .fields = fields } },
        } };
        var all: List(g.Statement) = .empty;
        const n = h.blocks.items.len;
        for (0..n) |i| {
            const block = h.blocks.items[i];
            all.clearRetainingCapacity();
            for (h.list(block.statements), 0..) |st, k| switch (st) {
                .storage_live, .storage_dead => |l| if (l != lent.walk) try all.append(w.a, st),
                .assign => |x| if (lent.first.block == i and lent.first.statement == k) {
                    var ref = x;
                    ref.value.ref.place = .of(after);
                    try all.append(w.a, .{ .assign = ref });
                } else if (x.place.local == lent.walk) {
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
                        const via = try h.add(.{
                            .origin = block.origin,
                            .crate = block.crate,
                            .cleanup = block.cleanup,
                            .statements = try h.say(&.{begin}),
                            .terminator = .{ .goto = to },
                        });
                        h.blocks.items[i].terminator.call.target = via;
                    }
                },
                else => {},
            }
        }
        const ref = try w.ts.make(.{ .ref = .{ .ty = made, .mutability = .mut, .region = .re_erased } });
        for (lent.by) |l| h.locals.items[@backingInt(l)].ty = ref;
        h.locals.items[@backingInt(lent.walk)].ty = .unit;
        h.blocks.items[at].terminator.call.callee.constant.ty = callee;
        w.changed = true;
        return true;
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
            try graft.successors(h.targets.items, block.terminator, &back, Back.each);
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
        var all: List(g.Statement) = .empty;
        for (0..h.blocks.items.len) |i| {
            const block = h.blocks.items[i];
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
        w.changed = true;
        return true;
    }

    fn implements(w: *Walks, trait: Def, t: T) !bool {
        var table = types.infer.Table.codegen(w.a, w.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(w.queue.q, &table, &w.queue.solve_cache, T.no_args);
        const goal = try w.ts.traitGoal(trait, try w.ts.list(&.{.of(.ty, t)}));
        return (try solver.prove(goal)).status == .yes;
    }
};
