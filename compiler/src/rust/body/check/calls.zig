//! Calls and deferred obligations for the current body.
const recursion = @import("../../recursion.zig");
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const query = @import("../../types/query.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const solver = @import("../../types/solve/root.zig");
const outlives = @import("../../types/outlives.zig");
const evidence = @import("../../types/solve/bounds.zig");
const given = @import("given.zig");
const T = ty.Term;
const Def = ids.Def;
const Expr = hir.Expr;
const ops = @import("ops.zig");
const ArrayList = std.ArrayList;
const testing = std.testing;

pub const Goal = struct {
    at: Expr,
    pred: T,
    /// False where another expression owes the same: what the proof ignored about lifetimes is dropped.
    owes: bool = true,
    /// Asked for a step that may never be taken. It tells inference what it finds, owes nothing, refuses nothing, and
    /// no other goal rests on it. Whoever takes the step asks again (`operator.step`).
    idle: bool = false,
    /// The goal in `Waits.slots` whose proof needs this one.
    of: ?u32 = null,
    implied_by: Def = .none,

    fn placeChildren(g: Goal, c: anytype, i: u32, new: usize, mark: usize) void {
        if (g.owes) place(c, mark, g.at) else c.table.owed.shrinkRetainingCapacity(mark);
        for (c.pending.items[new..]) |*p| {
            p.of = i;
            if (g.idle) p.rest();
            if (p.implied_by == Def.none) p.implied_by = g.implied_by;
        }
    }

    pub fn rest(g: *Goal) void {
        g.idle = true;
        g.owes = false;
    }

    fn fault(g: Goal, c: anytype, code: typed.Code, left: T, right: T) anyerror {
        if (comptime @hasDecl(@TypeOf(c.*), "add")) {
            if (g.implied_by != Def.none) return c.add(.{
                .origin = c.b.expr_origins[@backingInt(g.at)],
                .code = code,
                .a = try c.table.resolve(left),
                .b = try c.table.resolve(right),
                .implied_by = g.implied_by,
            });
        }
        return c.fault(g.at, code, left, right);
    }

    fn missingField(g: Goal, c: anytype, field: Def, result: solver.Result) anyerror {
        const need = result.failed orelse return error.MemberFacts;
        if (c.ts.tag(need) != .is_trait) return error.MemberFacts;
        const parent = c.q.parent(field) orelse return error.MemberFacts;
        const adt = if (c.q.kind(parent) == .variant) c.q.parent(parent) orelse return error.MemberFacts else parent;
        return g.fieldFault(c, .{
            .name = try @import("../changers.zig").fieldName(c.q, adt, field),
            .goal = need,
            .ty = c.ts.items(c.ts.get(need).is_trait.args)[0].term(),
        });
    }

    fn fieldFault(g: Goal, c: anytype, f: @import("../../types/members.zig").Failure) anyerror {
        c.table.loops.culprit = null;
        return c.add(.{
            .origin = c.b.expr_origins[@backingInt(g.at)],
            .code = .unsatisfied_bound,
            .member = true,
            .name = f.name,
            .a = try c.table.resolve(f.goal),
            .b = try c.table.resolve(f.ty),
        });
    }

    fn source(c: anytype, def: Def, pred: T) query.Error!Def {
        if (comptime !@hasDecl(@TypeOf(c.q.*), "predicateOrigin")) return .none;
        return (try c.q.predicateOrigin(def, pred)) orelse .none;
    }
};

pub fn environment(c: anytype) !T {
    if (comptime @hasField(@TypeOf(c.*), "env")) if (c.env) |saved| return saved;
    const result = try clauses(c, c.b.owner);
    if (comptime @hasField(@TypeOf(c.*), "env")) {
        c.env = result;
    }
    return result;
}

/// What the text of `of` may assume, in its own parameters.
pub fn clauses(c: anytype, of: Def) !T {
    var list: ArrayList(ty.Arg) = .empty;
    defer list.deinit(c.a);
    var d = of;
    for (0..64) |_| {
        for (try c.q.predicates(d)) |pred| {
            // A condition cannot be a premise of its own proof.
            if (c.ts.tag(pred) == .const_holds and
                c.ts.field(c.ts.field(pred, .const_holds, .value), .ct_unevaluated, .def) == of)
            {
                continue;
            }
            if (outlives.is(c.ts, pred)) {
                // Erasure leaves other bounds nothing to say.
                const k = c.ts.get(pred);
                if (k == .outlives_ty and k.outlives_ty.regions == 0 and k.outlives_ty.region == T.re_static)
                    try list.append(
                        c.a,
                        .of(
                            .ty,
                            try c.ts.make(.{ .outlives_ty = .{
                                .regions = 0,
                                .ty = try fold.eraseFree(c.ts, k.outlives_ty.ty),
                                .region = .re_static,
                            } }),
                        ),
                    );
                continue;
            }
            try list.append(c.a, .of(.ty, try fold.eraseFree(c.ts, pred)));
        }
        if (try alone(c.q, d)) break;
        const parent = c.q.parent(d) orelse break;
        switch (c.q.kind(parent)) {
            .trait => {
                if (comptime !@hasDecl(@TypeOf(c.q.*), "identity")) return error.TraitIdentityFacts;
                // The bound on Self in a default body is implicit.
                const pred = try c.ts.make(.{ .is_trait = .{
                    .regions = 0,
                    .trait = parent,
                    .args = try fold.erase(c.ts, try c.q.identity(parent)),
                    .polarity = .positive,
                    .constness = if ((try c.q.trait(parent)).flags.const_) .maybe else .not,
                } });
                try list.append(c.a, .of(.ty, pred));
                d = parent;
            },
            // A `const {}` can be in a closure and in the value of another constant.
            .impl, .type_alias, .fn_, .assoc_fn, .assoc_const, .const_, .closure, .anon_const => d = parent,
            else => break,
        }
    } else return error.PredicateParentDepth;
    try staticSupers(c, &list);
    return c.ts.list(list.items);
}

/// A constant inside a type names no parameter, so it does not get the bounds around it either. One in a where clause
/// would need its own value to know them.
pub fn alone(q: anytype, d: Def) !bool {
    if (comptime !@hasField(@TypeOf(q.*), "db")) return false;
    if (q.kind(d) != .anon_const) return false;
    return switch (q.column(d, .const_context)) {
        .argument, .array_length, .parameter => !try q.enables(d, "generic_const_exprs"),
        .repeat_count, .condition, .inline_body, .block, .record_default => false,
    };
}

/// `T: Tr` also says `T: 'static` when `Tr` or a supertrait does.
fn staticSupers(c: anytype, list: *ArrayList(ty.Arg)) !void {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "superPredicates")) return;
    const direct = list.items.len;
    var seen: IdMap(T, void) = .empty;
    defer seen.deinit(c.a);
    var work: ArrayList(T) = .empty;
    defer work.deinit(c.a);
    for (list.items[0..direct]) |fact| try work.append(c.a, fact.term());
    while (work.pop()) |fact| {
        const k = c.ts.get(fact);
        if (k != .is_trait or k.is_trait.polarity != .positive) continue;
        if ((try seen.getOrPut(c.a, fact)).found_existing) continue;
        if (seen.count() == evidence.long and try evidence.endless(c.a, c.ts, c.q, list.items[0..direct])) {
            return error.BoundOverflow;
        }
        for (try c.q.superPredicates(k.is_trait.trait)) |sup| switch (c.ts.get(sup)) {
            .outlives_ty => |p| if (p.regions == 0) {
                const subject = try fold.subst(c.ts, p.ty, k.is_trait.args);
                if (c.ts.flags(subject).outer != 0) continue;
                // What outlives a lifetime that a binder leaves open outlives all of them.
                const region = try fold.subst(c.ts, p.region, k.is_trait.args);
                if (region == T.re_static or c.ts.tag(region) == .re_bound)
                    try list.append(
                        c.a,
                        .of(
                            .ty,
                            try c.ts.make(.{ .outlives_ty = .{
                                .regions = 0,
                                .ty = try fold.eraseFree(c.ts, subject),
                                .region = .re_static,
                            } }),
                        ),
                    );
            },
            .is_trait => try work.append(c.a, try fold.eraseFree(c.ts, try evidence.implied(c.ts, k.is_trait, sup))),
            else => {},
        };
    }
}

/// Everything the body owes once its types are known, each debt once.
pub fn owed(c: anytype) ![]const typed.Outlives {
    const list = c.table.owed.items;
    if (list.len == 0) return &.{};
    var out: std.array_hash_map.Auto(typed.Outlives, void) = .empty;
    const env = try environment(c);
    for (list) |o| {
        // A region that is still free may be any region, so erasing it is exact.
        var args = try fold.erase(c.ts, try c.table.resolve(o.args));
        // A method's arguments go on after those of its impl or trait, and only `def`'s own name the debt.
        if (o.def != Def.none) args = try query.front(c.q, c.ts, o.def, args);
        if (args.isLocal()) return error.OutlivesUndecided;
        const index = switch (o.need) {
            .predicate => |i| i,
            .goal => |g| {
                const goal = try outlives.key(c.ts, try c.table.resolve(g));
                if (goal.isLocal()) return error.OutlivesUndecided;
                // Who asked for the value of a projection and got the projection itself assumed nothing.
                if (c.ts.tag(g) == .is_projection and c.ts.tag(c.ts.field(g, .is_projection, .term).term()) == .infer) {
                    const p = c.ts.get(goal).is_projection;
                    const value = c.ts.get(p.term.term());
                    if (value == .alias and value.alias.def == p.def and value.alias.args == p.args) continue;
                }
                if (o.open and !outlives.mentions(c.ts, goal)) continue;
                try out.put(
                    c.a,
                    .{
                        .at = o.at orelse c.b.value,
                        .def = .none,
                        .need = .{ .goal = goal },
                        .args = .no_args,
                        .subject = .err,
                        .bound = .re_erased,
                    },
                    {},
                );
                continue;
            },
            .result => {
                // An operator on a place that is changed calls the mutable method in the end (`operator.mutate`).
                const def = if (o.at) |at| switch (c.b.exprs[@backingInt(at)]) {
                    .index, .unary => if (c.resolution[@backingInt(at)] == .item)
                        c.resolution[@backingInt(at)].item.def
                    else
                        o.def,
                    else => o.def,
                } else o.def;
                for (if (comptime @hasDecl(@TypeOf(c.q.*), "resultOutlives"))
                    try c.q.resultOutlives(def)
                else
                    try outlives.formed(c.ts, c.q, def, false)) |b|
                {
                    if (try outlives.judge(
                        c.ts,
                        c.q,
                        env,
                        &c.table.closures,
                        try fold.subst(c.ts, b.subject, args),
                        b.bound,
                    ) == .proved) {
                        continue;
                    }
                    try out.put(
                        c.a,
                        .{
                            .at = o.at orelse return error.OutlivesUnplaced,
                            .def = def,
                            .need = .result,
                            .args = args,
                            .subject = .err,
                            .bound = .re_erased,
                        },
                        {},
                    );
                    break;
                }
                continue;
            },
            .header => {
                const subject = try fold.erase(c.ts, try c.table.resolve(o.subject));
                if (subject.isLocal()) return error.OutlivesUndecided;
                if (try outlives.judge(c.ts, c.q, env, &c.table.closures, subject, .re_static) == .proved) continue;
                try out.put(
                    c.a,
                    .{
                        .at = o.at orelse return error.OutlivesUnplaced,
                        .def = o.def,
                        .need = .header,
                        .args = args,
                        .subject = subject,
                        .bound = .re_static,
                    },
                    {},
                );
                continue;
            },
        };
        const pred = (try outlives.declared(c.q, o.def))[index];
        const x = try outlives.instance(c.ts, pred, args);
        var subject = try fold.erase(c.ts, x.subject);
        if (c.ts.tag(subject) == .alias and c.ts.field(subject, .alias, .kind) == .opaque_) {
            const def = c.ts.field(subject, .alias, .def);
            for (c.hidden.items) |h| {
                if (h.def == def) {
                    subject = try fold.erase(c.ts, try c.table.resolve(h.ty));
                }
            }
        }
        if (!x.binder) {
            if (try outlives.judge(c.ts, c.q, env, &c.table.closures, subject, x.bound) == .proved) continue;
            if (try outlives.implied(c.ts, c.q, o.def, pred, comptime @hasDecl(@TypeOf(c.q.*), "adt"))) continue;
        }
        try out.put(c.a, .{
            .at = o.at orelse return error.OutlivesUnplaced,
            .def = o.def,
            .need = o.need,
            .args = args,
            .subject = subject,
            .bound = if (x.bound == T.re_static) .re_static else .re_erased,
        }, {});
    }
    const result = out.keys();
    if (result.len != 0) {
        for (c.b.exprs, 0..) |node, i| {
            // The call that uses a function's path is where its arguments are known.
            if (node == .call) {
                for (result) |*o| {
                    if (o.at == node.call.callee) {
                        o.at = @fromBackingInt(@intCast(i));
                    }
                }
            }
        }
    }
    // Who only names a function, as in `f.clone()`, owes nothing for what a call would return.
    var kept: usize = 0;
    for (result) |o| {
        if (o.need != .result or c.b.exprs[@backingInt(o.at)] != .path) {
            result[kept] = o;
            kept += 1;
        }
    }
    return result[0..kept];
}

/// Goals that inference has not decided, indexed by the variables that can
/// still change their answer. A goal is proved when it arrives and again when
/// one of its own variables is written, never because another goal moved.
pub const Waits = struct {
    slots: ArrayList(Slot) = .empty,
    links: ArrayList(struct { slot: u32, next: u32 }) = .empty,
    heads: IdMap(u32, u32) = .empty,
    ready: ArrayList(u32) = .empty,
    /// Stalled since the last search for an only impl.
    stalled: ArrayList(u32) = .empty,
    /// The answer read a closure, which can be left open.
    readers: ArrayList(u32) = .empty,
    /// The answer read a closure that the goal does not name, so any fact may matter.
    restless: ArrayList(u32) = .empty,
    /// Position in the table's journal.
    seen: usize = 0,
    /// Closures left open now have their captures, which writes no variable.
    closed: bool = false,
    live: usize = 0,
    /// The goal that stands for all equal ones of the body. A projection counts without its value: it has
    /// one, so `<A as P>::X == ?1` and `<A as P>::X == ?2` are one goal with ?1 = ?2. An impl's trait goal and
    /// each projection on it repeat the impl's bounds, so without this a nest of n adapters asks k^n goals. Each
    /// call around a nest asks for all of it again, so they are shared between expressions too.
    first: std.AutoHashMapUnmanaged(T, u32) = .empty,
    /// The same for goals that are idle, which stand only for each other.
    idle: std.AutoHashMapUnmanaged(T, u32) = .empty,
    /// Goals that an equal one answers for. The first `rooted` are known to form no ring.
    shared: ArrayList(struct { goal: u32, by: u32 }) = .empty,
    rooted: usize = 0,

    const end = std.math.maxInt(u32);
    /// `ignores`: its proof ignored a lifetime. `settled`: nothing that the body still learns can decide it.
    const Slot = struct {
        goal: Goal,
        state: enum { ready, waiting, done },
        ignores: bool = false,
        settled: bool = false,
    };

    pub fn deinit(w: *Waits, a: std.mem.Allocator) void {
        inline for (.{
            &w.slots, &w.links,  &w.heads, &w.ready, &w.stalled, &w.readers, &w.restless, &w.first,
            &w.idle,  &w.shared,
        }) |list| {
            list.deinit(a);
        }
        w.* = undefined;
    }

    /// Undecided goals that mention an unbound variable, newest first.
    pub fn on(w: *const Waits, variable: u32) Iterator {
        return .{ .w = w, .at = w.heads.get(variable) orelse end };
    }

    pub const Iterator = struct {
        w: *const Waits,
        at: u32,

        pub fn next(it: *Iterator) ?Goal {
            while (it.at != end) {
                const link = it.w.links.items[it.at];
                it.at = link.next;
                const slot = it.w.slots.items[link.slot];
                if (slot.state != .done) return slot.goal;
            }
            return null;
        }
    };

    fn finish(w: *Waits, i: u32) void {
        const slot = &w.slots.items[i];
        if (slot.state != .done) w.live -= 1;
        slot.state = .done;
    }

    fn wake(w: *Waits, a: std.mem.Allocator, i: u32) !void {
        const slot = &w.slots.items[i];
        if (slot.state != .waiting) return;
        slot.state = .ready;
        try w.ready.append(a, i);
    }

    /// Whether what `i` is for goes up for more than `limit` goals, or to `i` itself without a variable that could
    /// change it.
    fn endless(w: *const Waits, i: u32, limit: usize) bool {
        const pred = w.slots.items[i].goal.pred;
        var left = limit;
        var up = w.slots.items[i].goal.of;
        while (up) |at| : (up = w.slots.items[at].goal.of) {
            if (left == 0 or !pred.isLocal() and w.slots.items[at].goal.pred == pred) return true;
            left -= 1;
        }
        return false;
    }

    /// Whether an equal goal answers for this one from now on.
    fn repeats(w: *Waits, c: anytype, i: u32) !bool {
        const goal = w.slots.items[i].goal;
        var key = goal.pred;
        const value: ?T = switch (c.ts.get(goal.pred)) {
            .is_projection => |p| blk: {
                // A value that is written as a projection has to be normalized first: the proof does it.
                if (c.ts.flags(p.term.term()).has_alias) return false;
                if (p.regions != 0 or p.term.sort != .ty) break :blk null;
                var bare = p;
                bare.term = .of(.ty, .err);
                key = try c.ts.make(.{ .is_projection = bare });
                break :blk p.term.term();
            },
            else => null,
        };
        const slot = try (if (goal.idle and !w.first.contains(key)) &w.idle else &w.first).getOrPut(c.a, key);
        if (!slot.found_existing) slot.value_ptr.* = i;
        const by = slot.value_ptr.*;
        if (by == i) return false;
        // An expansion can leave its own goal behind. That one still has to be proved, and stands for the rest.
        var up = goal.of;
        while (up) |at| : (up = w.slots.items[at].goal.of) {
            if (at == by) {
                slot.value_ptr.* = i;
                return false;
            }
        }
        if (value) |v| {
            const other = c.ts.field(w.slots.items[by].goal.pred, .is_projection, .term).term();
            const before = c.table.snapshot();
            // Its own proof says what does not fit.
            if (!try eq(&c.table, other, v)) {
                c.table.rollback(before);
                return false;
            }
            c.table.commit(before);
        }
        // An idle goal claims nothing, so it needs no ground.
        if (!goal.idle) try w.shared.append(c.a, .{ .goal = i, .by = by });
        return true;
    }

    /// Goals may share a proof but not be each other's: a ring of them would hold for no reason.
    /// What the proof ignored about lifetimes was placed at its own expression, so a goal of another one owes itself.
    fn grounded(w: *Waits, c: anytype) !void {
        if (w.shared.items.len == w.rooted) return;
        const a = c.a;
        const none = std.math.maxInt(u32);
        const n = w.slots.items.len;
        const needs = try a.alloc(u32, 3 * n);
        defer a.free(needs);
        @memset(needs[0..n], 0);
        const by = needs[n..][0..n];
        @memset(by, none);
        for (w.shared.items) |x| by[x.goal] = x.by;
        // Leaves first: a goal goes when all that it needs is gone. `needs` counts what is left.
        // A shared proof is needed by every goal in the chain at `users`.
        const users = needs[2 * n ..];
        @memset(users, none);
        const next = try a.alloc(u32, n);
        defer a.free(next);
        for (w.slots.items, by, 0..) |s, to, i| {
            if (s.goal.of) |of| needs[of] += 1;
            if (to == none) continue;
            needs[i] += 1;
            next[i] = users[to];
            users[to] = @intCast(i);
        }
        var gone: ArrayList(u32) = try .initCapacity(a, n);
        defer gone.deinit(a);
        for (needs[0..n], 0..) |k, i| if (k == 0) gone.appendAssumeCapacity(@intCast(i));
        var at: usize = 0;
        while (at < gone.items.len) : (at += 1) {
            const i = gone.items[at];
            const ignores = w.slots.items[i].ignores;
            if (w.slots.items[i].goal.of) |of| {
                w.slots.items[of].ignores = w.slots.items[of].ignores or ignores;
                needs[of] -= 1;
                if (needs[of] == 0) gone.appendAssumeCapacity(of);
            }
            var user = users[i];
            while (user != none) : (user = next[user]) {
                w.slots.items[user].ignores = w.slots.items[user].ignores or ignores;
                needs[user] -= 1;
                if (needs[user] == 0) gone.appendAssumeCapacity(user);
            }
        }
        if (gone.items.len != n) return error.ObligationDepth;
        for (w.shared.items[w.rooted..]) |x| {
            const g = w.slots.items[x.goal];
            const other = w.slots.items[x.by].goal;
            if (g.ignores and g.goal.owes and (g.goal.at != other.at or !other.owes))
                try c.table.owed.append(a, .{
                    .at = g.goal.at,
                    .def = .none,
                    .need = .{ .goal = g.goal.pred },
                    .args = .no_args,
                });
        }
        w.rooted = w.shared.items.len;
    }

    /// New goals, then the ones whose variables moved.
    pub fn refill(w: *Waits, c: anytype) !void {
        const before = w.seen;
        const journal = c.table.journal.items;
        const woken = w.ready.items.len;
        while (w.seen < journal.len) : (w.seen += 1) {
            const head = w.heads.fetchRemove(journal[w.seen]) orelse continue;
            var at = head.value;
            while (at != end) : (at = w.links.items[at].next) try w.wake(c.a, w.links.items[at].slot);
        }
        if (w.seen != before or w.closed) {
            if (w.closed) {
                for (w.readers.items) |i| try w.wake(c.a, i);
                w.readers.clearRetainingCapacity();
            }
            w.closed = false;
            for (w.restless.items) |i| try w.wake(c.a, i);
            w.restless.clearRetainingCapacity();
            // Oldest first: with `E: From<F>` in scope, `E: From<?X>` takes F for ?X, but an earlier goal
            // can say what ?X is, and then `impl From<T> for T` may be the one.
            std.mem.sortUnstable(u32, w.ready.items[woken..], {}, std.sort.asc(u32));
        }
        for (c.pending.items) |goal| {
            try w.ready.append(c.a, @intCast(w.slots.items.len));
            try w.slots.append(c.a, .{ .goal = goal, .state = .ready });
        }
        w.live += c.pending.items.len;
        c.pending.clearRetainingCapacity();
    }

    fn stall(w: *Waits, c: anytype, i: u32, reader: bool) !void {
        const slot = &w.slots.items[i];
        slot.state = .waiting;
        const pred = try c.table.resolve(slot.goal.pred);
        // An expansion would only split it into goals that say as little: twice as many each time, without end.
        slot.settled = !reader and !pred.isLocal() and c.ts.tag(pred) == .is_trait;
        if (slot.settled) return;
        try w.stalled.append(c.a, i);
        var watch: Watch = .{ .w = w, .table = &c.table, .slot = i, .bodies = reader };
        defer watch.seen.deinit(c.a);
        _ = try watch.visit(pred);
        if (reader) try (if (watch.named) &w.readers else &w.restless).append(c.a, i);
    }

    const Watch = struct {
        w: *Waits,
        table: *@import("../../types/infer.zig").Table,
        slot: u32,
        /// Also what the closures and coroutines that it names wait for. Their types do not show it.
        bodies: bool,
        named: bool = false,
        seen: IdMap(T, void) = .empty,

        pub fn visit(v: *Watch, t: T) anyerror!T {
            if (t.isLocal()) {
                if (v.table.root(t)) |id| {
                    const head = try v.w.heads.getOrPut(v.table.a, id);
                    if (!head.found_existing) head.value_ptr.* = end;
                    if (head.value_ptr.* != end and v.w.links.items[head.value_ptr.*].slot == v.slot) return t;
                    try v.w.links.append(v.table.a, .{ .slot = v.slot, .next = head.value_ptr.* });
                    head.value_ptr.* = @intCast(v.w.links.items.len - 1);
                    return t;
                }
            }
            if (!v.bodies) return if (t.isLocal()) fold.mapChildren(v.table.ts, t, v) else t;
            if ((try v.seen.getOrPut(v.table.a, t)).found_existing) return t;
            switch (v.table.ts.get(t)) {
                inline .closure, .coroutine_closure => |x| if (v.table.closures.get(x.def)) |own| {
                    v.named = true;
                    _ = try v.visit(try v.table.resolve(own.signature.sig));
                    _ = try v.visit(try v.table.resolve(own.captures));
                },
                .coroutine => |x| if (v.table.coroutines.get(x.def)) |own| {
                    v.named = true;
                    for ([_]T{ own.resume_ty, own.yield_ty, own.output }) |part| {
                        _ = try v.visit(try v.table.resolve(part));
                    }
                },
                else => {},
            }
            return fold.mapChildren(v.table.ts, t, v);
        }
    };
};

pub fn solve(c: anytype, final: bool) anyerror!void {
    std.debug.assert(c.table.level == 0);
    const w = &c.waits;
    try w.refill(c);
    if (w.live == 0) return if (final) w.grounded(c);
    if (w.ready.items.len != 0 or w.stalled.items.len != 0) {
        if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
        if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return error.PredicateFacts;
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
        for (0..96) |_| {
            var i: usize = 0;
            while (i < w.ready.items.len) : (i += 1) settle(c, &s, w.ready.items[i]) catch |err| {
                if (!c.tolerates(err)) return err;
                w.finish(w.ready.items[i]);
            };
            w.ready.clearRetainingCapacity();
            try w.refill(c);
            if (w.ready.items.len != 0) continue;
            try expand(c, &s);
            try w.refill(c);
            if (w.ready.items.len == 0) break;
        } else return error.ObligationDepth;
    }
    if (final) {
        if (try @import("refusal.zig").undecided(c)) |open| return c.fault(open[0], open[1].code, open[1].left, .err);
    }
    if (final) try w.grounded(c);
}

/// A trait path or method fixes the callee. Only its implementation for
/// each payload field depends on which enum the caller supplies.
pub fn payloadGoal(c: anytype, g: Goal) bool {
    if (comptime !@hasField(@TypeOf(c.*), "member_goals")) return false;
    if (c.table.loops.items.items.len == 0 or g.of != null or c.ts.tag(g.pred) != .is_trait) return false;
    const node = c.b.exprs[@backingInt(g.at)];
    if (node != .path and node != .method) return false;
    const p = c.ts.get(g.pred).is_trait;
    if (p.regions != 0 or p.polarity != .positive or p.constness != .not) return false;
    const subject = c.table.shallow(c.ts.items(p.args)[0].term());
    for (c.table.loops.items.items) |loop| {
        if (!loop.payload or loop.value != subject or !loop.unroll.holds(g.at)) continue;
        for (c.table.loops.items.items) |outer| {
            if (outer.active and outer.value == loop.container(c.ts) and c.ts.tag(outer.container(c.ts)) == .param) {
                return true;
            }
        }
    }
    return false;
}

fn settle(c: anytype, s: anytype, i: u32) !void {
    const slot = &c.waits.slots.items[i];
    // What it reads of the variables stays: the proof, an expansion and the next turn read the same.
    slot.goal.pred = try c.table.resolve(slot.goal.pred);
    const g = slot.goal;
    if (comptime @hasField(@TypeOf(c.*), "member_goals")) {
        if (payloadGoal(c, g)) {
            try c.member_goals.append(c.a, .{ .at = g.at, .pred = g.pred });
            // Flow must still check any lifetime requirements of the selected impl.
            if (g.owes) {
                try c.table.owed.append(c.a, .{
                    .at = g.at,
                    .def = .none,
                    .need = .{ .goal = g.pred },
                    .args = .no_args,
                });
            }
            return c.waits.finish(i);
        }
    }
    // One without variables is proved from a cache, and then owes at its own expression.
    if (g.pred.isLocal() and try c.waits.repeats(c, i)) {
        return c.waits.finish(i);
    }
    if (comptime @import("builtin").is_test) _ = c.cache.settled.fetchAdd(1, .monotonic);
    // What a proof owes belongs to this goal, however often it is proved.
    const mark = c.table.owed.items.len;
    const new = c.pending.items.len;
    defer g.placeChildren(c, i, new, mark);
    const born = c.table.rows.len;
    const moved = c.table.journal.items.len;
    const reads = s.closure_reads;
    const special = try @import("closure.zig").prove(c, s, g.pred);
    if (special != null and special.?.status == .yes) try s.oweGoal(try s.table.resolve(g.pred), false);
    const result = special orelse try s.prove(g.pred);
    slot.ignores = c.table.owed.items.len != mark;
    switch (result.status) {
        .yes => c.waits.finish(i),
        .no => {
            if (g.idle) return c.waits.finish(i);
            if (comptime @hasField(@TypeOf(c.q.*), "db")) {
                if (c.ts.tag(g.pred) == .each_field) {
                    const members = @import("../../types/members.zig");
                    const snap = c.table.snapshot();
                    defer c.table.rollback(snap);
                    var failure: ?members.Failure = null;
                    _ = try members.checkFields(s, g.pred, &failure);
                    if (failure) |f| return g.fieldFault(c, f);
                }
            }
            if (comptime @hasField(@TypeOf(c.q.*), "db")) {
                if (result.field) |field| return g.missingField(c, field, result);
            }
            const failed = if (result.failed != null and result.failed.? != g.pred) result.failed.? else T.err;
            if (c.ts.tag(g.pred) != .is_projection) {
                // An impl asks for another value than the one there is.
                if (failed != T.err and c.ts.tag(failed) == .is_projection) {
                    return g.fault(c, .projection_mismatch, failed, .err);
                }
                return g.fault(c, .unsatisfied_bound, g.pred, failed);
            }
            const p = c.ts.get(g.pred).is_projection;
            const tr = c.q.parent(p.def) orelse return error.MissingProjectionParent;
            // Without the trait there is no value to disagree with.
            var goal = c.ts.get(try s.traitGoal(tr, try query.front(c.q, c.ts, tr, p.args))).is_trait;
            goal.regions = p.regions;
            const bound = try c.ts.make(.{ .is_trait = goal });
            const missing = (try s.prove(bound)).status == .no;
            return if (missing)
                g.fault(c, .unsatisfied_bound, bound, failed)
            else
                g.fault(c, .projection_mismatch, g.pred, failed);
        },
        .overflow => return if (g.idle) c.waits.finish(i) else c.fault(g.at, .endless_goal, g.pred, .err),
        .ambiguous => {
            // The next proof owes all of it again.
            c.table.owed.shrinkRetainingCapacity(mark);
            // Nobody waits for a variable that this proof made: with its writes, a goal that read a closure
            // would wake itself without end.
            try c.table.forget(moved, born);
            try c.waits.stall(c, i, special != null or s.closure_reads != reads);
        },
    }
}

/// Give the lifetime predicates that proofs left behind since `mark` their expression.
pub fn place(c: anytype, mark: usize, at: Expr) void {
    for (c.table.owed.items[mark..]) |*o| {
        if (o.at == null) {
            o.at = at;
        }
    }
}

/// The type as far as the goals so far decide it. Call this where the shape of
/// a type is needed, outside any table snapshot. It costs a comparison when
/// the type is known or nothing moved since the last call.
pub fn known(c: anytype, t: T) anyerror!T {
    var v = c.table.shallow(t);
    const k = c.ts.get(v);
    if (k == .infer and k.infer.kind == .general) {
        try solve(c, false);
        v = c.table.shallow(v);
    }
    // Bound-only projections stay: their item bounds are all that is known.
    return if (c.ts.tag(v) == .alias and c.ts.field(v, .alias, .kind) == .projection) normalized(c, v) else v;
}

/// Replaces each projection in `t` that has a value.
pub fn normalized(c: anytype, t: T) anyerror!T {
    var v = t;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        if (c.ts.flags(t).has_alias) {
            var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
            const mark = c.table.owed.items.len;
            defer place(c, mark, if (c.depth != 0) c.stack[c.depth - 1] else c.b.value);
            switch ((try s.normalize(&v)).status) {
                .yes => return fold.erase(c.ts, try c.table.resolve(v)),
                .no, .ambiguous => {},
                .overflow => return c.endless(.endless_goal, t),
            }
        }
    }
    return v;
}

// Nothing moves until a goal's only impl fixes the variables in its header.
fn expand(c: anytype, s: anytype) !void {
    const w = &c.waits;
    defer w.stalled.clearRetainingCapacity();
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return;
    var goals: ArrayList(T) = .empty;
    defer goals.deinit(c.a);
    for (w.stalled.items) |i| {
        const slot = &w.slots.items[i];
        if (slot.state != .waiting) continue;
        const g = slot.goal;
        goals.clearRetainingCapacity();
        const mark = c.table.owed.items.len;
        const new = c.pending.items.len;
        defer g.placeChildren(c, i, new, mark);
        const found = try s.expand(g.pred, &goals) orelse
            if (try s.split(g.pred, &goals)) solver.Expansion{} else continue;
        if (w.endless(i, recursion.of(c.q))) {
            if (!g.idle) return c.fault(g.at, .endless_goal, g.pred, .err);
            w.finish(i);
            continue;
        }
        slot.ignores = c.table.owed.items.len != mark;
        w.finish(i);
        for (goals.items) |pred| {
            try c.pending.append(c.a, .{ .at = g.at, .pred = try fold.eraseFree(c.ts, pred), .owes = g.owes });
        }
        const value = found.value orelse continue;
        const actual = try deferProjections(c, g.at, try fold.eraseFree(c.ts, value));
        const wanted = try deferProjections(c, g.at, found.expected);
        const before = c.table.snapshot();
        if (try eq(&c.table, actual, wanted)) {
            c.table.commit(before);
            continue;
        }
        c.table.rollback(before);
        if (!g.idle) {
            return if (c.ts.tag(g.pred) == .is_projection)
                g.fault(c, .projection_mismatch, g.pred, .err)
            else
                g.fault(c, .unsatisfied_bound, g.pred, .err);
        }
    }
}

pub fn freshArgs(c: anytype, def: Def) !T {
    return openArgs(c, def, &.{});
}

/// The arguments that are `known`, and a variable for each other parameter.
pub fn openArgs(c: anytype, def: Def, known_args: []const ?ty.Arg) !T {
    const g = try c.q.generics(def);
    if (g.count() == 0) return .no_args;
    var small: [16]ty.Arg = undefined;
    const args = if (g.count() <= small.len) small[0..g.count()] else try c.a.alloc(ty.Arg, g.count());
    defer if (args.len > small.len) c.a.free(args);
    for (args, 0..) |*a, i| {
        const p = g.at(@intCast(i));
        a.* = if (i < known_args.len and known_args[i] != null)
            known_args[i].?
        else
            .of(p.sort, if (p.sort == .region) .re_erased else try c.table.fresh(p.sort, .general));
    }
    return c.ts.list(args);
}

pub fn bounds(c: anytype, at: Expr, def: Def, args: T) !void {
    return demands(c, at, def, args, true);
}

/// What `demands` left out when the function was named.
fn calledConst(c: anytype, at: Expr, def: Def, args: T) anyerror!void {
    if (comptime !@hasField(@TypeOf(c.*), "const_context")) return;
    if (c.const_context == .not) return;
    if (c.q.kind(def) == .assoc_fn) try calledConst(c, at, c.q.parent(def) orelse return error.AssociatedParent, args);
    for (try c.q.predicates(def)) |pred| {
        var k = c.ts.get(pred);
        if (k != .is_trait or k.is_trait.constness != .maybe) continue;
        k.is_trait.constness = c.const_context;
        try c.pending.append(c.a, .{
            .at = at,
            .pred = try fold.substEraseFree(c.ts, try c.ts.make(k), args),
            .implied_by = try Goal.source(c, def, pred),
        });
    }
}

/// `T: [const] Tr` binds whoever calls the function. Its name can be a value in a constant without it.
pub fn demands(c: anytype, at: Expr, def: Def, args: T, called: bool) !void {
    for (try c.q.predicates(def), 0..) |pred, i| {
        if (outlives.is(c.ts, pred)) {
            try c.table.owed.append(c.table.a, .{
                .at = at,
                .def = def,
                .need = .{ .predicate = @intCast(i) },
                .args = args,
            });
            continue;
        }
        var goal = try fold.substEraseFree(c.ts, pred, args);
        if (comptime @hasField(@TypeOf(c.*), "const_context")) {
            var k = c.ts.get(goal);
            if (k == .is_trait and k.is_trait.constness == .maybe) {
                k.is_trait.constness = if (called) c.const_context else .not;
                goal = try c.ts.make(k);
            }
        }
        try c.pending.append(c.a, .{ .at = at, .pred = goal, .implied_by = try Goal.source(c, def, pred) });
    }
    if (comptime @hasDecl(@TypeOf(c.q.*), "resultOutlives")) switch (c.q.kind(def)) {
        .fn_, .assoc_fn => if ((try c.q.resultOutlives(def)).len != 0)
            try c.table.owed.append(c.table.a, .{ .at = at, .def = def, .need = .result, .args = args }),
        else => {},
    };
}

const assoc = @import("associated.zig");
pub const path = assoc.path;

pub fn signature(c: anytype, def: Def, args: T) !T {
    const s = try c.q.signature(def);
    return fold.substErase(c.ts, s.sig, args);
}

/// Whether a function item can become a pointer. The compiler writes an intrinsic where it is called, so it is nowhere
/// else.
pub fn addressed(q: anytype, def: Def) bool {
    if (comptime !@hasDecl(@TypeOf(q.*), "asked")) return true;
    return !@import("../../items/data.zig").hasAttribute(q, def, .rustc_intrinsic);
}

/// The pointer that a function item becomes. It keeps the function's own binder.
pub fn pointer(c: anytype, def: Def, args: T) !T {
    const s = try c.q.signature(def);
    return fold.erase(
        c.ts,
        try c.ts.make(.{ .fn_ptr = .{ .regions = s.regions, .sig = try fold.subst(c.ts, s.sig, args) } }),
    );
}

pub fn deferProjections(c: anytype, at: Expr, term: T) !T {
    if (!c.ts.flags(term).has_alias) return term;
    const relate = @import("../../types/relate.zig");
    var obligations: ArrayList(relate.Deferred) = .empty;
    defer obligations.deinit(c.a);
    // A goal about a value that lost the lifetimes of its binder can say nothing of them. `flow` relates the declared
    // types.
    var owes = true;
    const result = relate.generalize(&c.table, term, &obligations, .refuse) catch |err| blk: {
        if (err != error.EscapingAliasBinder) return err;
        var value = term;
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
        const mark = c.table.owed.items.len;
        defer place(c, mark, at);
        // `for<'a> fn(&'a mut ?T) -> ?D::Of<'a>`: the value comes with `?D`.
        if ((try s.normalize(&value)).status != .yes) {
            owes = false;
            break :blk try relate.generalize(&c.table, term, &obligations, .erase);
        }
        break :blk try relate.generalize(&c.table, value, &obligations, .keep);
    };
    for (obligations.items) |o| {
        const alias = switch (c.ts.get(o.alias)) {
            .alias => |a| a,
            .ct_unevaluated => {
                const literal = try @import("../../types/solve/constant.zig").value(c.q, o.alias, c.ts);
                try c.table.bind(o.target, literal orelse o.alias);
                continue;
            },
            else => return error.UnevaluatedArgument,
        };
        if (alias.kind == .opaque_) {
            try c.table.bind(o.target, o.alias);
            continue;
        }
        if (alias.kind != .projection) return error.UnnormalizedSignature;
        const pred = try c.ts.make(.{ .is_projection = .{
            .regions = 0,
            .def = alias.def,
            .args = alias.args,
            .term = .of(.ty, o.target),
        } });
        try c.pending.append(c.a, .{ .at = at, .pred = pred, .owes = owes });
    }
    return result;
}

/// Whether the call at `e` goes through a trait such as `Fn`.
fn overloaded(c: anytype, e: Expr) bool {
    if (comptime !@hasField(@TypeOf(c.*), "expr_ty")) return false;
    const x = c.b.exprs[@backingInt(e)];
    if (x != .call) return false;
    var t = c.table.shallow(c.expr_ty[@backingInt(x.call.callee)]);
    while (c.ts.tag(t) == .ref) t = c.table.shallow(c.ts.field(t, .ref, .ty));
    return c.ts.tag(t) != .fn_def and c.ts.tag(t) != .fn_ptr;
}

/// The last `hidden` parameters come from the scope of the call.
fn arguments(
    c: anytype,
    e: Expr,
    args: hir.Range(Expr),
    sig: T,
    skip: struct { receiver: bool = false, implicit: u32 = 0 },
    expected: ?T,
) anyerror!T {
    const s = c.ts.get(try deferProjections(c, e, sig)).sig;
    const all = c.ts.items(s.tys);
    if (all.len == 0) return error.EmptySignature;
    const out = all[all.len - 1].term();
    const first: usize = @intFromBool(skip.receiver);
    const result = all.len - 1;
    if (result < first + skip.implicit) return c.fault(e, .argument_count, .err, .err);
    const end = result - skip.implicit;
    const inputs = all[first..end];
    if (if (s.flags.variadic) args.len < inputs.len else args.len != inputs.len)
        return c.fault(
            e,
            if (s.flags.variadic)
                .variadic_argument_count
            else if (overloaded(c, e))
                .closure_argument_count
            else
                .argument_count,
            .err,
            .err,
        );
    // `Pin::set(value: P::Target)`: an argument can need the type that the projection has already.
    if (c.ts.flags(sig).has_alias) {
        {
            for (inputs, c.ts.items(c.ts.field(sig, .sig, .tys))[first..][0..inputs.len]) |x, declared| {
                if (c.ts.tag(declared.term()) == .alias and c.ts.tag(c.table.shallow(x.term())) == .infer) {
                    break try solve(c, false);
                }
            }
        }
    }
    // The expected result only suggests argument types: the result itself
    // can still coerce, as `Box::new(f)` does for `Box<dyn Fn()>`.
    const hints = try c.a.alloc(T, inputs.len);
    for (hints, inputs) |*hint, param| hint.* = param.term();
    // No result has an unsized type: in `Box::new(Clone::clone(x))` for a `Box<dyn Any>`, `x` is not a `&dyn Any`.
    if (expected) |t| {
        if (out.isLocal() and !try unsized(c, t)) {
            const snap = c.table.snapshot();
            defer c.table.rollback(snap);
            // `first(&words)` where `first` takes a `&[T]`, gives a `&T` and a `&str` is hoped for: `T` has a size, so
            // the result turns into the `&str` later, and `words` is not a `[str]`.
            const sizes = try sizedWithin(c, inputs);
            if (try eq(&c.table, out, t) and for (sizes) |v| {
                if (try unsized(c, v)) break false;
            } else true) {
                for (hints) |*hint| {
                    hint.* = try c.table.resolve(hint.*);
                }
            }
        }
    }
    const passed = c.b.list(args);
    const values = passed[0..inputs.len];
    const before = if (comptime @hasField(@TypeOf(c.*), "failures")) c.failures.items.len;
    var has_closures = false;
    for (values, inputs, hints) |a, param, hint| {
        if (comptime @hasField(@TypeOf(c.b.*), "exprs")) {
            if (c.b.exprs[@backingInt(a)] == .closure) {
                has_closures = true;
                continue;
            }
        }
        try argument(c, e, a, param.term(), hint);
    }
    // As in rustc: `let g = hint::<u16>(P::put); g(&&1u16)` passes a `&u16`, which the bound on `hint`'s parameter
    // says.
    if (comptime @hasField(@TypeOf(c.*), "waits")) try solve(c, false);
    if (has_closures) {
        // Later arguments can determine the types of earlier closure parameters.
        for (values, inputs, hints) |a, param, hint| {
            if (c.b.exprs[@backingInt(a)] == .closure) {
                try argument(c, e, a, param.term(), hint);
            }
        }
    }
    for (passed[inputs.len..]) |a| {
        const t = try known(c, try c.expr(a, null));
        const promoted = switch (c.ts.get(t)) {
            .prim => |p| switch (p) {
                .f16, .f32, .i8, .i16, .u8, .u16, .bool => false,
                else => true,
            },
            .fn_def => false,
            else => true,
        };
        if (!promoted) return c.fault(a, .unpromoted_variadic, t, .err);
    }
    if (comptime @hasField(@TypeOf(c.*), "failures")) try several(c, e, values, before);
    try given.fill(c, e, all[end..result]);
    return out;
}

/// The variables that must have a size, below the types of `inputs`. One that is a whole input is not here: `Box::new(x)`
/// for a `Box<dyn Any>` learns from the `dyn Any` what `x` turns into.
fn sizedWithin(c: anytype, inputs: []const ty.Arg) ![]const T {
    if (comptime !@hasField(@TypeOf(c.*), "waits")) return &.{};
    var walk: struct {
        c: @TypeOf(c),
        out: ArrayList(T) = .empty,

        pub fn visit(w: *@This(), v: T) anyerror!T {
            const x = w.c.table.shallow(v);
            if (!w.c.ts.flags(x).has_infer) return v;
            if (w.c.ts.tag(x) != .infer) {
                _ = try fold.mapChildren(w.c.ts, x, w);
            } else if (ops.pendingSize(w.c, x)) try w.out.append(w.c.a, x);
            return v;
        }
    } = .{ .c = c };
    for (inputs) |x| {
        if (c.ts.tag(c.table.shallow(x.term())) != .infer) {
            _ = try walk.visit(x.term());
        }
    }
    return walk.out.items;
}

/// As in rustc, more than one argument of the wrong type is one error, of the call.
fn several(c: anytype, e: Expr, values: []const Expr, before: usize) !void {
    const found = c.failures.items[before..];
    if (found.len < 2) return;
    var wrong: ArrayList(usize) = .empty;
    for (found, before..) |f, i| {
        if (f.code == .mismatched_types) {
            for (values) |v| {
                if (std.meta.eql(f.origin, c.b.expr_origins[@backingInt(v)])) break try wrong.append(c.a, i);
            }
        }
    }
    if (wrong.items.len < 2) return;
    c.failures.items[wrong.items[0]].origin = c.b.expr_origins[@backingInt(e)];
    c.failures.orderedRemoveMany(wrong.items[1..]);
}

/// A call of something whose type is not known because of an earlier fault. The arguments have faults of their own.
fn callUnknown(c: anytype, args: hir.Range(Expr)) anyerror!T {
    for (c.b.list(args)) |a| _ = try c.expr(a, null);
    return .err;
}

fn argument(c: anytype, e: Expr, a: Expr, param: T, hint: T) !void {
    const tracks = @hasField(@TypeOf(c.*), "argument_of");
    const outer = if (tracks) c.argument_of;
    if (tracks) c.argument_of = e;
    defer if (tracks) {
        c.argument_of = outer;
    };
    const handled = if (comptime @hasField(@TypeOf(c.*), "keeps"))
        @import("passing.zig").apply(c, e, a, param, hint) catch |err| if (c.tolerates(err)) true else return err
    else
        false;
    if (!handled) try passArgument(c, a, param, hint);
    // `f(self, self.len())`: a reference lent again to a parameter is not used before the call is made.
    if (comptime @hasField(@TypeOf(c.*), "changes")) {
        if (c.changes.items.len == 0) return;
        const last = &c.changes.items[c.changes.items.len - 1];
        if (last.expr == a) switch (last.adjustment.kind) {
            .borrow => |*b| b.two_phase = b.mutability == .mut,
            else => {},
        };
    }
}

fn passArgument(c: anytype, a: Expr, param: T, hint: T) !void {
    if (comptime @hasDecl(@TypeOf(c.*), "hinted")) {
        const formal = try c.table.resolve(param);
        // A concrete non-callable parameter gives no input type for field lookup in the closure.
        const arg = c.b.exprs[@backingInt(a)];
        if (arg == .closure and arg.closure.kind == .closure) {
            const tag = c.ts.tag(formal);
            if (tag != .infer and
                tag != .fn_ptr and
                tag != .alias and
                tag != .dynamic and
                tag != .closure and
                tag != .err)
            {
                const subst = try fold.erase(c.ts, try c.q.identity(c.b.owner));
                const actual = try c.ts.make(.{ .closure = .{ .def = arg.closure.def, .args = subst } });
                return c.fault(a, .mismatched_types, actual, formal);
            }
        }
        // A bare variable expects nothing, and would hide the goals on `formal`.
        if (c.ts.tag(c.table.shallow(hint)) != .infer and try c.table.resolve(hint) != formal) {
            // No argument has an unsized type, so such a hint is not a target.
            if (try unsized(c, hint)) {
                _ = try ops.coerce(c, a, try c.hinted(a, c.table.shallow(hint)), formal);
                return;
            }
            const value = try c.expr(a, c.table.shallow(hint));
            if (!try eq(&c.table, formal, value)) return c.fault(a, .mismatched_types, value, formal);
            return;
        }
    }
    _ = try c.expr(a, c.table.shallow(param));
}

/// Such a type is only a hint for a value: `Box::new(if b { f } else { g })` for a `Box<dyn Fn()>`.
pub fn unsized(c: anytype, t: T) !bool {
    var v = c.table.shallow(t);
    for (0..recursion.of(c.q)) |_| switch (c.ts.get(v)) {
        .prim => |p| return p == .str,
        .slice, .dynamic => return true,
        .tuple => |x| {
            const elems = c.ts.items(x.elems);
            if (elems.len == 0) return false;
            v = c.table.shallow(elems[elems.len - 1].term());
        },
        .adt => |x| {
            const adt = try c.q.adt(x.def);
            if (adt.kind != .struct_ or adt.variants[0].fields.len == 0) return false;
            const fields = adt.variants[0].fields;
            v = c.table.shallow(try fold.subst(c.ts, try c.q.typeOf(fields[fields.len - 1]), x.args));
        },
        else => return false,
    };
    return error.UnsizedTailDepth;
}

pub fn call(c: anytype, e: Expr, x: @FieldType(hir.Node, "call"), expected: ?T) anyerror!T {
    const omitted = @import("expected.zig").omitted(c.b, x.callee);
    var callee = if (omitted) try c.hinted(x.callee, expected) else try c.expr(x.callee, null);
    const mark = c.table.owed.items.len;
    defer place(c, mark, e);
    for (0..recursion.of(c.q) + 1) |_| {
        callee = try known(c, callee);
        switch (c.ts.get(callee)) {
            .err => return callUnknown(c, x.args),
            .ref => |r| {
                callee = c.table.shallow(r.ty);
                try c.adjust(x.callee, .{ .deref = null }, callee);
            },
            .fn_def => |f| {
                c.resolution[@backingInt(e)] = .{ .item = .{ .def = f.def, .args = f.args } };
                try calledConst(c, e, f.def, f.args);
                return arguments(
                    c,
                    e,
                    x.args,
                    try signature(c, f.def, f.args),
                    .{ .implicit = try given.implicit(c, f.def) },
                    expected,
                );
            },
            inline .closure, .coroutine_closure => |cl| {
                const found = try c.lambda.get(cl.def);
                const m: ty.Mutability = if (found.kind == .fn_mut) .mut else .not;
                if (found.known != .all) {
                    try @import("closure.zig").calledLater(c, cl.def, e, x.callee, callee);
                } else if (found.kind != .fn_once) {
                    try borrowCallee(c, e, x.callee, callee, m);
                }
                c.resolution[@backingInt(e)] = .{ .item = .{ .def = cl.def, .args = cl.args } };
                return arguments(c, e, x.args, found.signature.sig, .{}, expected);
            },
            .fn_ptr => |p| {
                c.resolution[@backingInt(e)] = .builtin;
                return arguments(c, e, x.args, try fold.erase(c.ts, p.sig), .{}, expected);
            },
            .infer => return error.InferredCallee,
            .prim, .tuple, .array, .slice, .ptr => return c.fault(e, .not_callable, callee, .err),
            .param, .adt, .alias, .dynamic => {
                if (try callable(c, e, x, callee, expected)) |out| return out;
                if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.CallableTrait;
                var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
                const operator = @import("operator.zig");
                const next = c.table.shallow(try operator.deref(c, &s, e, callee) orelse
                    return c.fault(e, .not_callable, callee, .err));
                try operator.step(c, e, x.callee, callee, next, .not);
                callee = next;
            },
            else => return error.CallableTrait,
        }
    }
    return c.fault(e, .endless_deref, callee, .err);
}

pub fn borrowCallee(c: anytype, e: Expr, callee: Expr, t: T, m: ty.Mutability) !void {
    if (comptime @hasField(@TypeOf(c.*), "changes") and @hasField(@TypeOf(c.q.*), "db")) {
        if (m == .mut) {
            var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
            try @import("operator.zig").mutate(c, &s, e, callee, c.changes.items.len);
        }
    }
    try c.adjust(callee, .{ .borrow = .{ .mutability = m, .two_phase = m == .mut } }, try reference(c.ts, t, m));
}

fn callable(c: anytype, e: Expr, x: @FieldType(hir.Node, "call"), callee: T, expected: ?T) anyerror!?T {
    const env = c.ts.items(try environment(c));
    const closure = @import("closure.zig");
    var best: ?ty.ClosureKind = null;
    var inputs: ?T = null;
    var output: ?T = null;
    var parent: Def = Def.none;
    var is_async = false;
    for (env) |entry| {
        const bound = try closure.useBound(c, entry.term()) orelse continue;
        if (bound.self != callee or c.ts.tag(bound.input) != .tuple) continue;
        if (inputs != null and bound.is_async != is_async) {
            // As in rustc, a callable that is both is called as `Fn`.
            if (bound.is_async) continue;
            best, inputs, output = .{ null, null, null };
        }
        is_async = bound.is_async;
        if (inputs != null and inputs.? != bound.input) return error.AmbiguousCallBound;
        inputs = bound.input;
        if (bound.output) |o| {
            if (output != null and output.? != o) return error.AmbiguousCallOutput;
            output = o;
        } else if (best == null or @backingInt(bound.kind) < @backingInt(best.?)) {
            best = bound.kind;
            parent = c.ts.field(entry.term(), .is_trait, .trait);
        }
    }
    if (best == null and inputs == null) {
        if (try implemented(c, x.args.len, callee)) |found| {
            best = found.kind;
            inputs = found.inputs;
            parent = found.parent;
        }
    }
    const kind = best orelse return null;
    var method_id: Def = Def.none;
    for ((try c.q.trait(parent)).items) |member| {
        if (c.q.kind(member) != .assoc_fn) continue;
        if (method_id != Def.none) return error.CallTraitMethods;
        method_id = member;
    }
    if (method_id == Def.none) return error.MissingCallMethod;
    const args = try c.ts.list(&.{ .of(.ty, callee), .of(.ty, inputs.?) });
    if (kind != .fn_once) {
        const m: ty.Mutability = if (kind == .fn_mut) .mut else .not;
        try borrowCallee(c, e, x.callee, callee, m);
    }
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = method_id, .args = args } };
    try bounds(c, e, method_id, args);
    const elems = c.ts.items(c.ts.field(inputs.?, .tuple, .elems));
    const out = if (is_async) blk: {
        const tys = c.ts.items(c.ts.field(try signature(c, method_id, args), .sig, .tys));
        break :blk try deferProjections(c, e, tys[tys.len - 1].term());
    } else output orelse blk: {
        const target = try c.fresh(.general);
        const item = c.q.lang(.fn_once_output) orelse return error.MissingCallOutput;
        const pred = try c.ts.make(.{ .is_projection = .{
            .def = item,
            .regions = 0,
            .args = args,
            .term = .of(.ty, target),
        } });
        try c.pending.append(c.a, .{ .pred = pred, .at = e });
        break :blk target;
    };
    // An impl or a trait object can fix the inputs before any argument.
    for (elems) |v| {
        if (v.term().isLocal()) {
            try solve(c, false);
            break;
        }
    }
    // The object's signature names lifetimes, as a function pointer's does. Flow judges those.
    const all = try fold.erase(c.ts, try c.table.resolve(try solver.concat(c.ts, elems, &.{.of(.ty, out)})));
    const sig = try c.ts.make(.{ .sig = .{ .tys = all, .flags = .{}, .abi = .empty } });
    return try arguments(c, e, x.args, sig, .{}, expected);
}

const Overloaded = struct { kind: ty.ClosureKind, inputs: T, parent: Def };

// Trait objects and impls, such as the ones for `Box<F>`.
fn implemented(c: anytype, count: usize, callee: T) !?Overloaded {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
    const elems = try c.a.alloc(ty.Arg, count);
    for (elems) |*v| v.* = .of(.ty, try c.table.fresh(.ty, .general));
    const inputs = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(elems) } });
    const args = try c.ts.list(&.{ .of(.ty, callee), .of(.ty, inputs) });
    var seen: IdMap(T, bool) = .empty;
    inline for (.{ .@"fn", .fn_mut, .fn_once }, .{ ty.ClosureKind.fn_, .fn_mut, .fn_once }) |item, kind| {
        if (c.q.lang(item)) |tr| {
            if (try s.mayApply(try s.traitGoal(tr, args), &seen)) {
                return .{ .kind = kind, .inputs = inputs, .parent = tr };
            }
        }
    }
    return null;
}

const Method = @FieldType(hir.Node, "method");

const reference = ops.reference;

pub fn method(c: anytype, e: Expr, x: Method, expected: ?T) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "inherentItems")) return error.MethodFacts;
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    const receiver = try known(c, try c.expr(x.receiver, null));
    if (receiver == T.err) return callUnknown(c, x.args);
    const sig = try select(c, e, x, receiver);
    // Receiver lookup selects the declaration. Only retry sites that could
    // omit fields, and remember the result across retries of the same body.
    if (comptime @hasField(@TypeOf(c.*), "choices") and @hasDecl(@TypeOf(c.q.*), "source")) {
        if (c.choices) |choices| {
            const at = c.b.expr_origins[@backingInt(e)];
            const target = c.resolution[@backingInt(e)].item.def;
            if (c.b.editionAt(at).isBlaze() and !target.isMade() and !choices.methods.contains(at.place)) {
                const parts = c.ts.items(c.ts.get(sig).sig.tys);
                const partial = for (c.b.list(x.args)) |arg| {
                    const node = c.b.exprs[@backingInt(arg)];
                    if (node == .tuple and (node.tuple.labels != .empty or node.tuple.len == 0)) break true;
                } else false;
                if (x.args.labels != .empty or
                    ((partial or parts.len > x.args.len + 2) and
                        @import("../../items/methods.zig").hasDefaults(c.q, target)))
                {
                    try choices.methods.put(c.a, at.place, target);
                    return error.RelowerBody;
                }
            }
        }
    }
    return arguments(
        c,
        e,
        x.args,
        sig,
        .{ .receiver = true, .implicit = try given.implicit(c, c.resolution[@backingInt(e)].item.def) },
        expected,
    );
}

/// The types that dereferencing a receiver gives, found as they are needed.
const Chain = struct {
    /// The method call.
    at: Expr,
    items: ArrayList(T) = .empty,
    /// What each step after the first one owes, as a range of `table.owed`.
    debts: ArrayList([2]usize) = .empty,

    /// The method was found after `used` steps, so nothing goes through the later ones.
    fn settle(chain: *Chain, c: anytype, used: usize) void {
        var i = chain.debts.items.len;
        while (i > used) {
            i -= 1;
            const from, const to = chain.debts.items[i];
            c.table.owed.replaceRangeAssumeCapacity(from, to - from, &.{});
        }
    }

    /// Add the type below the last one, or say that nothing is below it.
    fn grow(chain: *Chain, c: anytype, s: anytype) !bool {
        const last = chain.items.items[chain.items.items.len - 1];
        const mark = c.table.owed.items.len;
        const next = switch (c.ts.get(last)) {
            .ref => |r| r.ty,
            .array => |a| try c.ts.make(.{ .slice = .{ .elem = a.elem } }),
            .adt, .param, .dynamic, .alias => try @import("operator.zig").deref(c, s, chain.at, last) orelse
                return false,
            else => return false,
        };
        // Settling solves goals of other expressions, whose debts stay.
        try chain.debts.append(c.a, .{ mark, c.table.owed.items.len });
        try chain.items.append(c.a, try settled(c, next));
        return true;
    }

    /// `&?T` matches a trait's method for every `T` and `Option<?T>` several of
    /// its own, so what the goals already say about the inside counts too.
    fn settled(c: anytype, t: T) !T {
        const v = try known(c, t);
        if (!v.isLocal()) return v;
        try solve(c, false);
        return c.table.resolve(v);
    }

    /// With `x: &M`, `x.f()` can be M's `f(&self)`; with `x: Pin<&M>`, its
    /// `f(self: Pin<&Self>)`. Both come before any trait's method.
    fn below(
        chain: *Chain,
        c: anytype,
        s: anytype,
        e: Expr,
        name: ids.Symbol,
        from: usize,
        target: T,
        miss: *assoc.Miss,
    ) !?assoc.Candidate {
        for (from + 1..@max(from + 1, recursion.of(c.q) + 1)) |i| {
            if (i == chain.items.items.len and !(chain.grow(c, s) catch |err| switch (err) {
                // Only a method further down needs to know.
                error.AmbiguousDerefTarget => return null,
                else => return err,
            })) return null;
            const base = chain.items.items[i];
            switch (c.ts.get(base)) {
                .infer, .alias => return null,
                else => {},
            }
            if (try assoc.probe(c, s, e, name, base, target, .own, miss)) |found| return found;
        }
        return null;
    }
};

/// Whether the references and pointers from `t` on lead to a type that nothing has said yet. Before the edition of 2018
/// such a pointer was let through.
fn unknownBelow(c: anytype, e: Expr, t: T) !bool {
    var x = c.table.shallow(t);
    var raw = false;
    for (0..recursion.of(c.q)) |depth| {
        x = c.table.shallow(switch (c.ts.get(x)) {
            .ref => |r| r.ty,
            .ptr => |p| p: {
                raw = true;
                break :p p.ty;
            },
            .infer => |v| return depth != 0 and
                v.kind == .general and
                !(raw and c.b.editionAt(c.b.expr_origins[@backingInt(e)]) == .rust2015),
            else => return false,
        });
    }
    return false;
}

// Keep the solver and its cache off recursive expression frames.
fn select(c: anytype, e: Expr, x: Method, initial: T) !T {
    const mark = c.table.owed.items.len;
    defer place(c, mark, e);
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try environment(c));
    var miss: assoc.Miss = .{};
    var chain: Chain = .{ .at = e };
    defer chain.items.deinit(c.a);
    defer chain.debts.deinit(c.a);
    try chain.items.append(c.a, try Chain.settled(c, initial));
    // `(p as *const _).read()`: the pointee could have a `read` of its own.
    if (try unknownBelow(c, e, chain.items.items[0])) {
        try solve(c, false);
        if (try unknownBelow(c, e, chain.items.items[0])) {
            return c.fault(e, .type_annotations_needed, chain.items.items[0], .err);
        }
    }
    while (true) {
        if (try pick(c, &s, e, x.name, &chain, &miss)) |found| {
            chain.settle(c, found.depth);
            return take(c, &s, e, x, chain.items.items[0 .. found.depth + 1], found);
        }
        if (!miss.retry()) break;
    }
    if (miss.private) return c.fault(e, .private_item, initial, .err);
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        const crate = c.q.fact(c.b.owner, .body);
        if (comptime @hasDecl(@TypeOf(crate.*), "foundTraits")) {
            if (crate.options.edition == .blaze2027) {
                if (try findTraitMethod(c, &s, e, x.name, &chain, crate)) |found| {
                    chain.settle(c, found.depth);
                    return take(c, &s, e, x, chain.items.items[0 .. found.depth + 1], found);
                }
            }
        }
    }
    // Failed receiver probes roll back their types. Reconstruct a unique
    // field obligation only after inherent and imported methods lost.
    if (comptime @hasDecl(@TypeOf(c.q.*), "recipe") and @hasField(@TypeOf(c.*), "scope")) {
        const parents = try assoc.inScope(c, e, x.name);
        for (chain.items.items) |base| {
            const k = c.ts.get(base);
            if (k != .adt) continue;
            var missing: ?solver.Result = null;
            for (parents) |tr| {
                const op = c.q.recipe(tr, k.adt.def) orelse continue;
                const self = ty.Arg.of(.ty, base);
                const args = try c.ts.list(if (op == .compare) &.{ self, self } else &.{self});
                if ((try c.q.generics(tr)).count() != c.ts.items(args).len) continue;
                const snap = c.table.snapshot();
                defer c.table.rollback(snap);
                const result = try s.prove(try s.traitGoal(tr, args));
                if (result.field == null) continue;
                if (missing != null) return c.fault(e, .no_method, initial, .err);
                missing = result;
            }
            if (missing) |result| {
                const goal: Goal = .{ .at = e, .pred = result.failed.? };
                return goal.missingField(c, result.field.?, result);
            }
        }
    }
    if (comptime @hasDecl(@TypeOf(c.q.*), "newerAssociated")) if (miss.newer) |n| return assoc.newerItem(c, n, x.name);
    return c.fault(e, .no_method, initial, .err);
}

const Step = enum { value, shared, mutable, const_ptr };
const Pick = struct { depth: usize, step: Step, target: T, candidate: assoc.Candidate };

/// Ordinary lookup exhausted the chain. The first adjustment that works for
/// each trait counts once, even if a different trait needs fewer steps.
fn findTraitMethod(c: anytype, s: anytype, e: Expr, name: ids.Symbol, chain: *const Chain, crate: anytype) !?Pick {
    const parents = c.q.traitsWithMember(name);
    if (parents.len == 0) return null;
    for (parents) |parent| {
        c.q.read(parent, .shell);
        // Changes in an enclosing module can make a trait importable.
        var next = c.q.parent(parent);
        while (next) |d| : (next = c.q.parent(d)) {
            if (c.q.kind(d) != .module) break;
            c.q.read(d, .shell);
        }
    }
    const origin = c.b.expr_origins[@backingInt(e)];
    const module = crate.scopeAt(origin.place) orelse crate.scope(c.b.owner);
    const traits = try crate.foundTraits(parents, module, c.a);
    var paths: ArrayList([]const u8) = .empty;
    var chosen: ?Pick = null;
    outer: for (traits) |tr| {
        for (c.q.children(tr.def)) |item| {
            if (c.q.name(item) != name or c.q.kind(item) != .assoc_fn) continue;
            c.q.read(item, .shell);
            if (!crate.canFind(item)) continue;
            const candidate: assoc.Candidate = .{ .item = item, .parent = tr.def, .is_trait = true };
            for (0..chain.items.items.len) |depth| {
                for ([_]Step{ .value, .shared, .mutable, .const_ptr }) |step| {
                    const target = try receiverTarget(c, chain, depth, step) orelse continue;
                    if (try assoc.attempt(c, s, e, target, candidate, true, false) == null) continue;
                    try paths.append(c.a, tr.path);
                    chosen = .{ .depth = depth, .step = step, .target = target, .candidate = candidate };
                    continue :outer;
                }
            }
        }
    }
    if (paths.items.len > 1) return c.add(.{
        .origin = origin,
        .code = .ambiguous_method,
        .a = try c.table.resolve(chain.items.items[0]),
        .name = try c.q.symbol(try std.mem.join(c.a, ", ", paths.items)),
    });
    return chosen;
}

fn receiverTarget(c: anytype, chain: *const Chain, depth: usize, step: Step) !?T {
    const base = chain.items.items[depth];
    switch (step) {
        .value => return if (depth == 0 or c.ts.tag(chain.items.items[depth - 1]) != .array) base else null,
        .shared => return try reference(c.ts, base, .not),
        .mutable => return try reference(c.ts, base, .mut),
        .const_ptr => {
            const kind = c.ts.get(base);
            if (kind != .ptr or kind.ptr.mutability != .mut) return null;
            return try c.ts.make(.{ .ptr = .{ .ty = kind.ptr.ty, .mutability = .not } });
        },
    }
}

fn pick(c: anytype, s: anytype, e: Expr, name: ids.Symbol, chain: *Chain, miss: *assoc.Miss) !?Pick {
    // The type itself, and as many below it as the limit allows.
    for (0..recursion.of(c.q) + 1) |depth| {
        const base = chain.items.items[depth];
        const kind = c.ts.get(base);
        if (kind == .infer and kind.infer.kind == .general) return error.InferredMethodReceiver;
        for ([_]Step{ .value, .shared, .mutable, .const_ptr }) |step| {
            const target = try receiverTarget(c, chain, depth, step) orelse continue;
            const on = if (step == .const_ptr) target else base;
            // Only when no type owns such a method do the traits in scope compete.
            const found = try assoc.probe(c, s, e, name, on, target, .own, miss) orelse
                try chain.below(c, s, e, name, depth, target, miss) orelse
                try assoc.probe(c, s, e, name, on, target, .scope, miss);
            if (found) |candidate| return .{ .depth = depth, .step = step, .target = target, .candidate = candidate };
        }
        if (chain.items.items.len == depth + 1 and !try chain.grow(c, s)) return null;
    }
    return c.fault(e, .endless_deref, chain.items.items[0], .err);
}

/// Record the steps from the receiver to the method that was found.
fn take(c: anytype, s: anytype, e: Expr, x: Method, chain: []const T, p: Pick) !T {
    try assoc.destructor(c, e, p.candidate.parent);
    const base = chain[chain.len - 1];
    const kind = c.ts.get(base);
    const array: ?T = if (chain.len > 1 and c.ts.tag(chain[chain.len - 2]) == .array) chain[chain.len - 2] else null;
    for (chain[0 .. chain.len - 1], chain[1..]) |base_ty, to| switch (c.ts.tag(base_ty)) {
        .ref => try c.adjust(x.receiver, .{ .deref = null }, to),
        .array => {},
        else => try @import("operator.zig").step(c, e, x.receiver, base_ty, to, .not),
    };
    const changing = p.step == .mutable or (p.step == .value and kind == .ref and kind.ref.mutability == .mut);
    if (comptime @hasField(@TypeOf(c.*), "changes")) {
        if (changing) try @import("operator.zig").mutate(c, s, e, x.receiver, c.changes.items.len);
    }
    const m = try assoc.attempt(c, s, e, p.target, p.candidate, true, true) orelse return error.MethodProbeChanged;
    if (x.args_generic) |syntax| {
        try c.annotate(try assoc.explicit(c, e, p.candidate.item, m.args, syntax), .{ .args = e });
    }
    switch (p.step) {
        .value => if (kind == .ref) {
            try c.adjust(x.receiver, .{ .deref = null }, kind.ref.ty);
            try c.adjust(
                x.receiver,
                .{ .borrow = .{ .mutability = kind.ref.mutability, .two_phase = kind.ref.mutability == .mut } },
                p.target,
            );
        },
        .shared, .mutable => {
            const mut: ty.Mutability = if (p.step == .shared) .not else .mut;
            try c.adjust(
                x.receiver,
                .{ .borrow = .{ .mutability = mut, .two_phase = mut == .mut } },
                if (array) |a| try reference(c.ts, a, mut) else p.target,
            );
            if (array != null) try c.adjust(x.receiver, .unsize, p.target);
        },
        .const_ptr => try c.adjust(x.receiver, .mut_to_const_ptr, p.target),
    }
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = p.candidate.item, .args = m.args } };
    return m.sig;
}

test "rust.body method dereferences, probes, borrows and discharges bounds" {
    const defs = @import("../../names/defs.zig");
    const Q = struct {
        const Self = @This();
        const owner = Def.fromRaw(0);
        const parent_def = Def.fromRaw(1);
        const func = Def.fromRaw(2);
        const tr = Def.fromRaw(3);
        const rule = Def.fromRaw(4);
        const incomplete = Def.fromRaw(5);
        const other = Def.fromRaw(6);
        inherent: query.Impl,
        impl_rule: query.Impl,
        sig: T,
        goals: [1]T,

        pub fn inherentItems(_: *Self, key: query.SelfKey, called: ids.Symbol) []const Def {
            return if (key == .prim and key.prim == .i32) if (called == .empty) &.{func} else &.{other} else &.{};
        }

        pub fn children(_: *Self, d: Def) []const Def {
            return if (d == parent_def) &.{func} else &.{other};
        }

        pub fn traitsInScope(_: *Self, _: defs.Place) []const Def {
            return &.{};
        }

        pub fn kind(_: *Self, d: Def) defs.Kind {
            return if (d == func or d == other) .assoc_fn else .impl;
        }

        pub fn name(_: *Self, d: Def) ids.Symbol {
            return if (d == other) @fromBackingInt(1) else .empty;
        }

        pub fn visible(_: *Self, _: Def, _: Def) bool {
            return true;
        }

        pub fn impl(q: *Self, d: Def) query.Error!*const query.Impl {
            if (d == incomplete) return error.Reported;
            return if (d == parent_def) &q.inherent else &q.impl_rule;
        }

        pub fn signature(q: *Self, _: Def) query.Error!query.Signature {
            return .{ .sig = q.sig, .regions = 0, .constness = .not, .has_self = true };
        }

        pub fn predicates(q: *Self, d: Def) query.Error![]const T {
            return if (d == func) &q.goals else &.{};
        }

        pub const itemBounds = predicates;
        pub const superPredicates = predicates;

        pub fn parent(_: *Self, d: Def) ?Def {
            return if (d == func) parent_def else if (d == other) incomplete else null;
        }

        pub fn lang(_: *Self, comptime _: query.LangItem) ?Def {
            return null;
        }

        pub fn langOf(_: *Self, _: Def) ?query.LangItem {
            return null;
        }

        pub fn generics(_: *Self, _: Def) query.Error!*const query.Generics {
            return &.{ .parent = null, .start = 0, .own = &.{}, .late_regions = 0, .has_self = false };
        }

        pub fn trait(_: *Self, _: Def) query.Error!*const query.Trait {
            return &.{ .items = &.{}, .flags = .{} };
        }

        pub fn adt(_: *Self, _: Def) query.Error!*const query.Adt {
            return error.Reported;
        }

        pub fn typeOf(_: *Self, _: Def) query.Error!T {
            return error.Reported;
        }

        pub fn callable(_: *Self, _: Def) query.Error!query.Callable {
            return error.Reported;
        }

        pub fn coroutine(_: *Self, _: Def) query.Error!query.Coroutine {
            return error.Reported;
        }

        pub fn revealed(_: *Self, _: Def) query.Error!T {
            return error.Reported;
        }

        pub fn held(_: *Self, _: Def) query.Error!T {
            return error.Reported;
        }

        const Iter = struct {
            want: @import("../../types/match.zig").Shape = .{},
            remaining: ?Def,
            pub fn learn(_: *Iter, _: @import("../../types/match.zig").Shape) void {}

            pub fn next(it: *@This()) ?Def {
                defer it.remaining = null;
                return it.remaining;
            }
        };

        pub fn implsOf(_: *Self, _: ?ids.Crate, d: Def, _: query.SelfKey) Iter {
            return .{ .remaining = if (d == tr) rule else null };
        }
    };
    const Context = struct {
        a: std.mem.Allocator,
        ts: ty.Types,
        table: @import("../../types/infer.zig").Table,
        cache: *solver.Cache,
        q: *Q,
        b: *const hir.Body,
        pending: ArrayList(Goal) = .empty,
        waits: Waits = .{},
        bound_traits: IdMap(struct { env: T, base: T }, []const Def) = .empty,
        resolution: [1]typed.Resolution = .{.builtin},
        edition: ids.Edition = .rust2024,
        adjusted: [2]typed.Kind = undefined,
        n: usize = 0,
        input: T,
        ty_nodes: []const T = &.{},

        pub fn written(_: *@This(), _: hir.TyNode, _: @FieldType(typed.Typed.Annotation, "on")) !T {
            return error.UnexpectedAnnotation;
        }

        pub fn noted(_: *@This(), _: hir.TyNode, raw: T, _: @FieldType(typed.Typed.Annotation, "on")) !T {
            return raw;
        }

        pub fn lowered(_: *@This(), _: hir.TyNode, _: ?*u32) !T {
            return error.UnexpectedAnnotation;
        }

        pub fn lifetime(_: *@This(), _: @import("../../names/defs.zig").Place) !T {
            return error.UnexpectedAnnotation;
        }

        pub fn annotate(_: *@This(), _: T, _: @FieldType(typed.Typed.Annotation, "on")) !void {}

        pub fn expr(c: *@This(), _: Expr, _: ?T) anyerror!T {
            return c.input;
        }

        pub fn adjust(c: *@This(), _: Expr, k: typed.Kind, _: T) !void {
            c.adjusted[c.n] = k;
            c.n += 1;
        }

        pub fn tolerates(_: *const @This(), _: anyerror) bool {
            return false;
        }

        pub fn fault(_: *@This(), _: Expr, _: typed.Code, _: T, _: T) error{Reported} {
            return error.Reported;
        }

        pub fn endless(_: *@This(), _: typed.Code, _: T) error{Reported} {
            return error.Reported;
        }
    };
    const a = testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    const receiver = try reference(ts, .i32, .mut);
    const args = try ts.list(&.{.of(.ty, .i32)});
    const tys = try ts.list(&.{ .of(.ty, receiver), .of(.ty, .bool) });
    var q: Q = .{
        .inherent = .{ .trait = null, .self = .i32, .items = &.{Q.func}, .has_defaults = false },
        .impl_rule = .{
            .trait = .{ .def = Q.tr, .args = args, .polarity = .positive, .constness = .not, .any_lifetimes = true },
            .self = .i32,
            .items = &.{},
            .has_defaults = false,
        },
        .sig = try ts.make(.{ .sig = .{ .tys = tys, .flags = .{}, .abi = .empty } }),
        .goals = .{try ts.traitGoal(Q.tr, args)},
    };
    const e: Expr = @fromBackingInt(0);
    var b: hir.Body = undefined;
    b.owner = Q.owner;
    b.extra = &.{};
    b.fields = &.{};
    b.expr_origins = &.{.{ .place = .{ .node = .none, .buffer = @fromBackingInt(0) }, .token = @fromBackingInt(0) }};
    var cache: solver.Cache = .{};
    var c: Context = .{
        .cache = &cache,
        .a = a,
        .ts = ts,
        .q = &q,
        .b = &b,
        .table = .init(a, ts, null),
        .input = receiver,
    };
    defer c.table.deinit();
    defer c.pending.deinit(a);
    defer c.waits.deinit(a);
    const out = try method(
        &c,
        e,
        .{ .receiver = @fromBackingInt(1), .args = .{}, .name = .empty, .args_generic = null },
        null,
    );
    try solve(&c, true);
    try testing.expectEqual(T.bool, out);
    try testing.expectEqual(Q.func, c.resolution[0].item.def);
    try testing.expect(c.n == 2 and c.adjusted[0] == .deref and c.adjusted[1].borrow.two_phase);
    try testing.expectEqual(0, c.pending.items.len + c.waits.live);
    const p: hir.Path = .{ .base = .{ .res = .{ .prim = .i32 } }, .args = &.{}, .rest = &.{.empty} };
    const item = try path(&c, e, &p);
    try solve(&c, true);
    try testing.expectEqual(Q.func, ts.field(item, .fn_def, .def));

    var probes: IdMap(T, bool) = .empty;
    defer probes.deinit(a);
    var s = solver.Solver(*Q).init(&q, &c.table, &cache, .no_args);
    const before = cache.evaluations.load(.monotonic);
    for (0..2) |_| {
        const unknown = try c.table.fresh(.ty, .general);
        const goal = try s.traitGoal(Q.tr, try ts.list(&.{.of(.ty, unknown)}));
        try testing.expect(try s.mayApply(goal, &probes));
        try testing.expectEqual(unknown, c.table.shallow(unknown));
    }
    try testing.expectEqual(before + 1, cache.evaluations.load(.monotonic));
    const wrong = try s.traitGoal(Q.tr, try ts.list(&.{.of(.ty, .bool)}));
    try testing.expect(!try s.mayApply(wrong, &probes));
}
