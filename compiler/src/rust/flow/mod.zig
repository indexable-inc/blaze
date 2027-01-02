//! Lower typed bodies and closures to control flow for move, borrow and lifetime checks.
const std = @import("std");
const nesting = @import("../nesting.zig");
const IdMap = @import("../map.zig").Map;
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const g = @import("graph.zig");
pub const stored = @import("stored.zig");
pub const coroutine = @import("drops/coroutine.zig");
pub const tidy = @import("drops/tidy.zig");
pub const build = @import("build/mod.zig").build;
pub const validate = @import("validate.zig").validate;
pub const Part = @import("build/facts.zig").Part;
pub const Destructors = @import("build/facts.zig").Destructors;
pub const Fault = @import("fault.zig").Fault;
const safe = @import("range/mod.zig");
pub const contracts = @import("contracts.zig");
pub const allowance = safe.allowance;
const future = @import("build/future.zig");
/// Answers of the trait solver. One thread keeps it for all of its bodies.
pub const Cache = @import("../types/mod.zig").solve.Cache;
const Paid = constrain.Paid;
const constrain = @import("check/constrain.zig");
const written = @import("../body/written.zig");
const ArrayList = std.ArrayList;
const Allocator = std.mem.Allocator;
pub const Result = union(enum) { body: g.Body, fault: Fault };

pub fn run(
    a: Allocator,
    ts: ty.Types,
    h: *const hir.Body,
    t: *const typed.Typed,
    output: ty.Ty,
    overflow: bool,
) !Result {
    const b = try build(a, ts, h, t, output, overflow);
    const out = try lower(a, ts, &b);
    return if (out == .fault) namedMove(ts, h, t, out.fault) else out;
}

pub fn runWithItems(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    h: *const hir.Body,
    t: *const typed.Typed,
    output: ty.Ty,
    edition: ids.Edition,
    overflow: bool,
) !Result {
    return family(a, ts, q, cache, h, t, output, edition, overflow, null, .whole);
}

pub fn family(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    h: *const hir.Body,
    t: *const typed.Typed,
    declared: ty.Ty,
    edition: ids.Edition,
    checks: bool,
    children: ?*ArrayList(g.Body),
    part: Part,
) !Result {
    return observed(a, ts, q, cache, h, t, declared, edition, checks, children, part, null);
}

/// Tells which conditions on the result the body proves, by the walk that proves its subscripts. Every condition is
/// in the graph, and none of them counts as proved before.
pub fn clauses(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    h: *const hir.Body,
    t: *const typed.Typed,
    declared: ty.Ty,
    edition: ids.Edition,
) ![]const safe.Clause {
    if (t.faults.len != 0) return error.GapFaultedBody;
    if (taskOf(h, t) != null or !safe.follows(q, h.owner)) return &.{};
    var cache: Cache = .{};
    var walk = try Reveal.of(a, ts, t);
    const output = try walk.erased(declared);
    var facts = try @import("build/facts.zig").collect(a, ts, q, &cache, h, t, output, .clauses);
    var list: ArrayList(safe.Clause) = .empty;
    facts.clauses = &list;
    const b = try @import("build/mod.zig").withFacts(a, ts, h, t, output, written.overflows(q, h.owner), facts);
    var seen: Observations = .{ .want_checks = false, .want_ranges = false, .clauses = list.items };
    _ = try safe.guard(a, ts, q, h.owner, edition, &b, &seen);
    return list.items;
}

pub const Observations = safe.Observations;
pub const proves = safe.proves;

pub fn observed(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    h: *const hir.Body,
    t: *const typed.Typed,
    declared: ty.Ty,
    edition: ids.Edition,
    checks: bool,
    children: ?*ArrayList(g.Body),
    part: Part,
    observations: ?*Observations,
) !Result {
    if (t.faults.len != 0) return error.GapFaultedBody;
    var paid: Paid = .empty;
    const out = try members(
        a,
        ts,
        q,
        cache,
        h,
        t,
        declared,
        edition,
        checks,
        children,
        part,
        if (t.outlives.len == 0 or part == .instance) null else &paid,
        false,
        observations,
    );
    if (out == .fault) {
        var f = out.fault;
        if (edition == .blaze2027 and (part == .whole or part == .unrolled)) {
            try recordCopy(a, ts, q, cache, h.owner, &f);
        }
        return namedMove(ts, h, t, f);
    }
    if (part == .instance) return out;
    if (try @import("endless.zig").find(a, ts, q, cache, h.owner, t)) |d| {
        // A place is one of this crate.
        const here = if (d.crate == h.owner.crate) d else h.owner;
        const at = q.row(here).place;
        return .{ .fault = .{
            .code = .endless,
            .origin = .{ .place = at, .token = q.db.crates.forReport(here.crate).ast(at.buffer).token(at.node) },
        } };
    }
    const Debts = @import("debts.zig").Debts(@TypeOf(q));
    const none: Debts = .{
        .a = a,
        .ts = ts,
        .q = q,
        .cache = cache,
        .paid = &paid,
        .generic = t.args == ty.List.no_args,
        .owner = h.owner,
    };
    var debts = none;
    var thorough = false;
    for (t.outlives) |o| {
        if (try stalled(ts, q, o.need)) |goal| switch (try sends(a, ts, q, cache, h.owner, t, goal)) {
            // A proof that rests on lifetimes is a debt like others.
            .yes => |anyway| if (anyway) continue,
            .no => return .{ .fault = .{ .code = .bound, .origin = h.expr_origins[@backingInt(o.at)] } },
            .ambiguous, .overflow => return error.GapCoroutineTrait,
        };
        const debt: constrain.Debt = .{ .def = o.def, .need = o.need, .args = o.args };
        if (try debts.settled(debt)) continue;
        if (thorough) return error.GapOutlives;
        // A goal without lifetimes was taken as proved, and an impl that proves it can still ask for one.
        thorough = true;
        switch (try members(a, ts, q, cache, h, t, declared, edition, checks, null, part, &paid, true, null)) {
            .fault => |f| return namedMove(ts, h, t, f),
            .body => {},
        }
        debts = none;
        if (!try debts.settled(debt)) return error.GapOutlives;
    }
    return out;
}

/// Whether a coroutine of this body has an auto trait, which its body check could not know.
fn stalled(ts: ty.Types, q: anytype, need: @import("../types/outlives.zig").Need) !?ty.Term {
    if (need != .goal or ts.tag(need.goal) != .is_trait) return null;
    const goal = ts.get(need.goal).is_trait;
    if (ts.tag(ts.items(goal.args)[0].term()) != .coroutine) return null;
    return if (q.kind(goal.trait) == .trait and (try q.trait(goal.trait)).flags.auto) need.goal else null;
}

/// `yes`: whether it is so for any lifetimes.
const Sends = union(enum) { yes: bool, no, ambiguous, overflow };

fn sends(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    owner: ids.Def,
    t: *const typed.Typed,
    goal: ty.Term,
) !Sends {
    if (comptime @TypeOf(q) == @TypeOf(null)) return .ambiguous;
    const types = @import("../types/mod.zig");
    var table = types.infer.Table.init(a, ts, owner.owner());
    table.erased = true;
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, cache, .no_args);
    if (t.args == ty.List.no_args) {
        var ignored: @import("build/facts.zig").Facts = .{};
        solver.env = try @import("build/facts.zig").copyBounds(&ignored, a, ts, q, owner);
    }
    switch ((try solver.prove(goal)).status) {
        .no => return .no,
        .ambiguous => return .ambiguous,
        .overflow => return .overflow,
        .yes => {},
    }
    const k = ts.get(goal).is_trait;
    var known: [2]IdMap(ty.Term, bool) = @splat(.empty);
    var budget: u32 = 1 << 16;
    const auto: @import("check/auto.zig").Auto(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .q = q,
        .table = &table,
        .cache = cache,
        .env = solver.env,
        .known = &known,
        .budget = &budget,
    };
    return .{ .yes = try auto.holds(k.trait, ts.items(k.args)[0].term(), 0) };
}

const Child = struct {
    record: *const typed.Closure,
    ty: ty.Ty,
    value: hir.Expr,
    expr: usize,
    depth: usize,
    binds: usize = 0,
    params: []const hir.Param = &.{},
    out: anyerror!Made = error.GapClosureOrder,
};

/// The closures and coroutines of a body in the order of the source.
fn nested(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    h: *const hir.Body,
    t: *const typed.Typed,
    facts: @import("build/facts.zig").Facts,
    task: ?*const typed.Closure,
    output: ty.Ty,
) ![]Child {
    var inner: ArrayList(Child) = .empty;
    if (task) |record| {
        try inner.append(a, .{
            .record = record,
            .ty = output,
            .value = h.value,
            .expr = 0,
            .depth = 0,
            .binds = record.captures.len,
        });
    }
    for (h.exprs, 0..) |node, i| {
        if (node == .closure) {
            var depth: usize = 0;
            var up = node.closure.def;
            while (up != h.owner) : (depth += 1) up = q.parent(up) orelse return error.GapClosureInfo;
            const record = &t.closures[facts.closures.get(node.closure.def) orelse return error.GapClosureInfo];
            try inner.append(a, .{
                .record = record,
                .ty = t.expr_ty[i],
                .value = node.closure.body,
                .expr = i,
                .depth = depth,
            });
            const tys = ts.items(ts.get(record.signature.sig).sig.tys);
            for (record.task) |*made| {
                try inner.append(a, .{
                    .record = made,
                    .ty = try ts.make(.{ .coroutine = .{
                        .def = made.def,
                        .args = ts.get(tys[tys.len - 1].term()).coroutine.args,
                    } }),
                    .value = node.closure.body,
                    .expr = i,
                    .depth = depth,
                    .binds = node.closure.params.len,
                    .params = node.closure.params,
                });
            }
        }
    }
    return inner.items;
}

/// An `async fn` makes the coroutine that runs its body, and nothing else.
fn taskOf(h: *const hir.Body, t: *const typed.Typed) ?*const typed.Closure {
    return if (t.closures.len != 0 and t.closures[0].def == h.owner) &t.closures[0] else null;
}

pub const Suspended = struct { record: *const typed.Closure, body: anyerror!g.Body };

/// The graph of each coroutine in a checked body, before any check of its own.
pub fn suspended(a: Allocator, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed) ![]const Suspended {
    var cache: Cache = .{};
    var walk = try Reveal.of(a, ts, t);
    const task = taskOf(h, t);
    // Only a coroutine's own type and result matter to its graph.
    const output = if (task != null) for (t.opaque_defs) |x| {
        if (ts.tag(x.ty) == .coroutine and ts.get(x.ty).coroutine.def == h.owner) break try walk.erased(x.ty);
    } else return error.GapClosureInfo else ty.Ty.unit;
    const facts = try @import("build/facts.zig").collect(a, ts, q, &cache, h, t, output, .whole);
    var out: ArrayList(Suspended) = .empty;
    for (try nested(a, ts, q, h, t, facts, task, output)) |c| {
        if (c.record.coroutine != null) {
            var own = facts;
            const made = body: {
                const result = walk.erased(c.record.return_ty) catch |err| break :body err;
                break :body future.body(
                    a,
                    ts,
                    q,
                    h,
                    t,
                    c.record,
                    c.ty,
                    result,
                    c.value,
                    c.binds,
                    c.params,
                    false,
                    &own,
                );
            };
            _ = made catch |err| if (err == error.OutOfMemory) return error.OutOfMemory;
            try out.append(a, .{ .record = c.record, .body = made });
        }
    }
    return out.items;
}

fn members(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    h: *const hir.Body,
    t: *const typed.Typed,
    declared: ty.Ty,
    edition: ids.Edition,
    checks: bool,
    children: ?*ArrayList(g.Body),
    part: Part,
    paid: ?*Paid,
    thorough: bool,
    observations: ?*Observations,
) !Result {
    // Evaluation never runs a closure, so what a constant checks is no concern of the closures in it.
    const overflow = checks or written.overflows(q, h.owner);
    const task = taskOf(h, t);
    var walk = try Reveal.of(a, ts, t);
    const output = try walk.erased(declared);
    var facts = try @import("build/facts.zig").collect(a, ts, q, cache, h, t, output, part);
    facts.paid = paid;
    facts.thorough = thorough;
    facts.session = q.db.session_body != ids.Def.none and q.db.session_body == h.owner;
    const b = if (task) |record|
        try future.constructor(a, ts, h, record, output)
    else
        try @import("build/mod.zig").withFacts(a, ts, h, t, output, overflow, facts);
    const proved = switch (try safe.guard(a, ts, q, h.owner, edition, &b, observations)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    if (try @import("code_param.zig").check(a, ts, q, h, t.closures, &proved)) |fault| return .{ .fault = fault };
    if (t.closures.len == 0) return finish(a, ts, &proved, q, facts);
    // What a closure needs is owed by the body around it, so the inner ones go
    // first. The outer one still speaks first.
    var needs: constrain.Needs = .empty;
    facts.needs = &needs;
    const inner = try nested(a, ts, q, h, t, facts, task, output);
    for (inner) |c| try needs.put(a, c.record.def, &.{});
    const order = try a.alloc(u32, inner.len);
    for (order, 0..) |*slot, i| slot.* = @intCast(i);
    std.mem.sort(u32, order, @as([]const Child, inner), struct {
        fn deeper(items: []const Child, x: u32, y: u32) bool {
            return items[x].depth > items[y].depth;
        }
    }.deeper);
    for (order) |i| {
        const c = &inner[i];
        c.out = child: {
            const result = if (c.record.coroutine == null)
                ty.Ty.unit
            else
                walk.erased(c.record.return_ty) catch |err| break :child err;
            break :child closure(
                a,
                ts,
                q,
                h,
                t,
                c.*,
                result,
                edition,
                written.overflows(q, c.record.def) or
                    (checks and
                        (q.kind(h.owner) == .fn_ or q.kind(h.owner) == .assoc_fn) and
                        written.inherits(q, h.owner)),
                facts,
                observations,
            );
        };
        _ = c.out catch |err| if (err == error.OutOfMemory) return err;
    }
    const parent = finish(a, ts, &proved, q, facts) catch |err| switch (err) {
        error.GapOutlives => {
            var child_fault: ?Fault = null;
            for (inner) |c| {
                const res = c.out catch |child_err| switch (child_err) {
                    error.GapOutlives => continue,
                    else => return child_err,
                };
                if (res == .fault and child_fault == null) child_fault = res.fault;
            }
            return if (child_fault) |f| .{ .fault = f } else err;
        },
        else => return err,
    };
    if (parent == .fault) return parent;
    for (inner) |c| switch (try c.out) {
        .fault => |f| return .{ .fault = f },
        .bodies => |bodies| if (children) |list| try list.appendSlice(a, bodies),
    };
    return parent;
}

/// A closure is one body, and a coroutine the two of its machine.
const Made = union(enum) { bodies: []const g.Body, fault: Fault };

fn closure(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    h: *const hir.Body,
    t: *const typed.Typed,
    c: anytype,
    output: ty.Ty,
    edition: ids.Edition,
    checks: bool,
    around: @import("build/facts.zig").Facts,
    observations: ?*Observations,
) anyerror!Made {
    var facts = around;
    const made = switch (ts.tag(c.ty)) {
        .closure => try @import("build/closure.zig").child(a, ts, h, t, c.expr, checks, facts),
        .coroutine_closure => call: {
            const b = try future.call(a, ts, h, c.record, c.ty, h.expr_origins[c.expr], &facts);
            if (try @import("check/access.zig").check(a, ts, &b)) |f| return .{ .fault = f };
            // Its lifetimes are related elsewhere: see `future.call`. What other closures of the body need must not
            // make `needsCheck` ask for them here too.
            facts.part = .instance;
            facts.needs = null;
            break :call b;
        },
        else => try future.body(a, ts, q, h, t, c.record, c.ty, output, c.value, c.binds, c.params, checks, &facts),
    };
    const proved = switch (try safe.guard(a, ts, q, h.owner, edition, &made, observations)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    const done = switch (try finish(a, ts, &proved, q, facts)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    if (facts.coroutine == null) return .{ .bodies = try a.dupe(g.Body, &.{done}) };
    const owned = facts.behavior.get(done.locals[1].ty) == .drop;
    const payload = if (facts.coroutine.?.kind == .gen) c.record.yield_ty else done.locals[0].ty;
    const pair = try coroutine.machine(
        a,
        ts,
        &done,
        c.ty,
        try future.answer(
            a,
            ts,
            q,
            &facts,
            c.ty,
            payload,
            h.expr_origins[if (c.record.def == h.owner) @backingInt(h.value) else c.expr],
        ),
        owned,
    );
    return .{ .bodies = try a.dupe(
        g.Body,
        &.{ try expand(a, ts, q, facts, &pair.resume_body), try expand(a, ts, q, facts, &pair.drop_body) },
    ) };
}

/// Every drop stays a question about its type. See `stored.zig`.
fn expand(a: Allocator, ts: ty.Types, q: anytype, facts: @import("build/facts.zig").Facts, b: *const g.Body) !g.Body {
    const lowered = try @import("drops/boxes.zig").lower(
        a,
        ts,
        q,
        facts.cache orelse return error.MissingSolverCache,
        b,
    );
    return tidy.tidy(a, lowered);
}

pub fn lower(a: Allocator, ts: ty.Types, b: *const g.Body) !Result {
    return finish(a, ts, b, null, .{});
}

pub fn finish(
    a: Allocator,
    ts: ty.Types,
    whole: *const g.Body,
    q: anytype,
    proven: @import("build/facts.zig").Facts,
) !Result {
    for (whole.locals) |l| {
        if (l.head == .required) return .{ .fault = .{ .code = .head_temporary, .origin = l.origin } };
    }
    try validate(whole);
    var apart = whole.*;
    const built = &apart;
    const teardown = @import("teardown.zig");
    var plan = try @import("linear.zig").plan(a, ts, built, proven);
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (try teardown.resolve(a, ts, q, &apart, &plan)) |f| return .{ .fault = f };
    }
    if (try teardown.Ends.init(a, built)) |found| {
        var ends = found;
        _ = try @import("check/init.zig").examine(a, ts, built, plan, &ends);
        apart = try ends.body();
        plan = try @import("linear.zig").plan(a, ts, &apart, proven);
    }
    // Where a linear obligation depends on the arguments, this runs again for each of them.
    if (try @import("check/init.zig").check(a, ts, built, plan)) |f| return .{ .fault = try judged(ts, q, f) };
    var settled = try teardown.settle(a, built, plan);
    const b = &settled;
    if (needsCheck(proven, plan.reached)) {
        if (try checked(a, ts, b, q, proven)) |f| return .{ .fault = try judged(ts, q, f) };
    }
    // What the graph drops depends on the values of opaque types, and nothing below is proved of them.
    var facts = proven;
    if (facts.cache) |c| facts.cache = c.proved orelse c;
    var body = try @import("drops/mod.zig").elaborate(a, ts, q, b, facts);
    try validate(&body);
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (proven.part != .instance) {
            if (try @import("check/constant.zig").check(a, ts, q, proven, &body, .elaborated)) |f| {
                return .{ .fault = f };
            }
        }
    }
    if (facts.coroutine != null) return .{ .body = body };
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        return .{ .body = try expand(a, ts, q, facts, &body) };
    }
    return .{ .body = body };
}

/// A macro that has not run may hold the impl that makes the refused value a copy.
fn judged(ts: ty.Types, q: anytype, f: Fault) !Fault {
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (f.of) |t| if (try @import("../items/wf.zig").unexpanded(q, ts, t)) return error.GapUnexpandedMacro;
    }
    return f;
}

/// E0320 at the first local whose type has no end, or at a temporary if none has a name. One that is only moved
/// counts too.
fn unending(a: Allocator, ts: ty.Types, b: *const g.Body, q: anytype, facts: @import("build/facts.zig").Facts) !?Fault {
    var last: ?ty.Ty = null;
    var found: ?Fault = null;
    for (b.locals) |l| {
        if (found == null and l.ty == last or found != null and l.name == .empty or facts.behavior.get(l.ty) != .drop) {
            continue;
        }
        last = l.ty;
        if (!try @import("check/reach.zig").endless(
            a,
            ts,
            q,
            facts.cache orelse return error.MissingSolverCache,
            l.ty,
        )) {
            continue;
        }
        found = .{ .code = .unending, .origin = l.origin };
        if (l.name != .empty) break;
    }
    return found;
}

/// Substitution can introduce a teardown that the generic body never
/// called. Check it with universal instance arguments, including any
/// obligations a closure passes back to its enclosing body.
fn needsCheck(facts: @import("build/facts.zig").Facts, reached: []const bool) bool {
    if (facts.part != .instance or std.mem.indexOfScalar(bool, reached, true) != null) return true;
    if (facts.needs) |needs| {
        var it = needs.valueIterator();
        while (it.next()) |list| if (list.*.len != 0) return true;
    }
    return false;
}

fn checked(a: Allocator, ts: ty.Types, b: *g.Body, q: anytype, facts: @import("build/facts.zig").Facts) !?Fault {
    var calls = try @import("drops/mod.zig").forLoans(a, ts, b, facts);
    if (try @import("check/access.zig").check(a, ts, &calls)) |f| return f;
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (try @import("check/constant.zig").check(a, ts, q, facts, b, .built)) |f| return f;
        if (try unending(a, ts, b, q, facts)) |f| return f;
        const prove = @import("check/loans.zig").prove;
        const cache = facts.cache orelse return error.MissingSolverCache;
        if (try @import("check/layouts.zig").check(a, ts, q, cache, b)) |f| return f;
        var proof = try prove(a, ts, q, cache, &calls, &facts);
        if (proof.refuted) |why| {
            if (why == .unproved and q.kind(b.owner) == .anon_const) {
                b.eternal = true;
                calls.eternal = true;
                proof = try prove(a, ts, q, cache, &calls, &facts);
            }
        }
        if (proof.loans == .fault) return proof.loans.fault;
        if (proof.refuted) |why| switch (why) {
            inline else => |f| return f,
        };
        switch (proof.loans) {
            .unproved => |f| return f,
            .gap => |err| return err,
            .accepted, .fault => {},
        }
    } else {
        // Fixtures without items.
        if (b.annotations.len != 0) return error.GapRegionSignature;
        for (b.statements) |st| if (st == .assign and st.assign.value == .ref) return error.GapBorrowQuery;
    }
    return null;
}

test {
    _ = @import("unions.zig");
    _ = @import("check/promises.zig");
    _ = coroutine;
}

/// Puts the value of each opaque type that the body defines in its place. The regions in it are
/// erased here, and check/constrain.zig relates them to what the declared type captures.
const Reveal = struct {
    a: Allocator,
    ts: ty.Types,
    defs: IdMap(ids.Def, ty.Ty) = .empty,
    cache: IdMap(ty.Ty, ty.Ty) = .empty,
    depth: usize = 0,

    fn of(a: Allocator, ts: ty.Types, t: *const typed.Typed) !Reveal {
        var walk: Reveal = .{ .a = a, .ts = ts };
        for (t.opaque_defs) |def| {
            const entry = try walk.defs.getOrPut(a, def.def);
            if (entry.found_existing) return error.GapOpaqueInstantiation;
            entry.value_ptr.* = def.ty;
        }
        return walk;
    }

    /// A signature can still name its own binder.
    fn erased(w: *Reveal, t: ty.Ty) !ty.Ty {
        return @import("../types/mod.zig").fold.erase(w.ts, if (w.defs.count() == 0) t else try w.visit(t));
    }

    pub fn visit(w: *Reveal, t: ty.Ty) anyerror!ty.Ty {
        if (w.cache.get(t)) |known| return known;
        if (w.depth >= nesting.limit) return error.GapOpaqueDepth;
        w.depth += 1;
        defer w.depth -= 1;
        const k = w.ts.get(t);
        const result = blk: {
            if (k == .alias) if (w.defs.get(k.alias.def)) |hidden| break :blk try w.visit(hidden);
            break :blk try @import("../types/fold.zig").mapChildren(w.ts, t, w);
        };
        try w.cache.put(w.a, t, result);
        return result;
    }
};

fn recordCopy(a: Allocator, ts: ty.Types, q: anytype, cache: *Cache, owner: ids.Def, f: *Fault) !void {
    if (comptime @TypeOf(q) == @TypeOf(null)) return;
    if (f.code != .moved and f.code != .borrowed_move and f.code != .borrowed_content) return;
    const origin = if (f.code == .moved) f.related orelse return else f.origin;
    const value = f.moved_type orelse f.of orelse return;
    f.copy = try cloneInfo(a, ts, q, cache, owner, value, origin);
    if (f.copy) |*copy| copy.name = f.moved_name;
}

pub fn cloneInfo(
    a: Allocator,
    ts: ty.Types,
    q: anytype,
    cache: *Cache,
    owner: ids.Def,
    value: ty.Ty,
    origin: hir.Origin,
) !?@import("fault.zig").Copy {
    const mark = q.mark();
    defer q.forget(mark);
    const size = @import("check/layouts.zig").copySize(a, ts, q, cache, owner, value) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return null;
    };
    return .{ .origin = origin, .size = size orelse return null };
}

/// A move can be reported at the enclosing call. Use the declaration of the place, not the span of the call.
fn namedMove(ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, fault: Fault) Result {
    var f = fault;
    if (f.binding) |at| {
        for (h.locals, 0..) |local, i| {
            if (!local.through or !std.meta.eql(local.origin, at)) continue;
            f.through = local.name;
            const k = ts.get(t.local_ty[i]);
            f.look_param = local.kind == .param and k == .ref and k.ref.mutability == .not;
            break;
        }
    }
    return .{ .fault = f };
}
