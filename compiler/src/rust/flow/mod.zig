const std = @import("std");
const IdMap = @import("../map.zig").Map;
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const g = @import("graph.zig");
pub const coroutine = @import("drops/coroutine.zig");
pub const build = @import("build/mod.zig").build;
pub const validate = @import("validate.zig").validate;
pub const Part = @import("build/facts.zig").Part;
pub const Destructors = @import("build/facts.zig").Destructors;
pub const Fault = @import("fault.zig").Fault;
const safe = @import("range/mod.zig");
/// Answers of the trait solver. One thread keeps it for all of its bodies.
pub const Cache = @import("../types/mod.zig").solve.Cache;
const Paid = @import("check/constrain.zig").Paid;
pub const Result = union(enum) { body: g.Body, fault: Fault };

pub fn run(a: std.mem.Allocator, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    const b = try build(a, ts, h, t, output, edition, overflow);
    return lower(a, ts, &b);
}
pub fn runWithItems(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *Cache, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    return family(a, ts, q, cache, h, t, output, edition, overflow, null, .whole);
}
pub fn family(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *Cache, h: *const hir.Body, t: *const typed.Typed, declared: ty.Ty, edition: ids.Edition, checks: bool, children: ?*std.ArrayList(g.Body), part: Part) !Result {
    if (t.faults.len != 0) return error.GapFaultedBody;
    var paid: Paid = .empty;
    const out = try members(a, ts, q, cache, h, t, declared, edition, checks, children, part, if (t.outlives.len == 0 or part == .instance) null else &paid);
    if (out == .fault or part == .instance) return out;
    for (t.outlives) |o| {
        if (paid.contains(.{ .def = o.def, .need = o.need, .args = o.args })) continue;
        // An instance of a body can leave projections that the constraints resolve.
        const types = @import("../types/mod.zig");
        var table = types.infer.Table.init(a, ts);
        table.erased = true;
        var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, cache, .no_args);
        if (t.args == ty.List.no_args) {
            var ignored: @import("build/facts.zig").Facts = .{};
            solver.env = try @import("build/facts.zig").copyBounds(&ignored, a, ts, q, h.owner);
        }
        var args = o.args;
        var need = o.need;
        const status = (try solver.normalize(if (need == .goal) &need.goal else &args)).status;
        // Nobody checks lifetimes that this ignored, unless they were checked in the generic body.
        const unchecked = t.args == ty.List.no_args and table.owed.items.len != 0;
        if (status != .yes or unchecked or !paid.contains(.{ .def = o.def, .need = need, .args = args })) return error.GapOutlives;
    }
    return out;
}
fn members(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *Cache, h: *const hir.Body, t: *const typed.Typed, declared: ty.Ty, edition: ids.Edition, checks: bool, children: ?*std.ArrayList(g.Body), part: Part, paid: ?*Paid) !Result {
    // Evaluation never runs a closure, so what a constant checks is no concern of the closures in it.
    const inside = safe.proves(q, h.owner, edition);
    const overflow = checks or inside;
    if (t.closures.len != 0 and t.closures[0].def == h.owner) return @import("build/future.zig").family(a, ts, q, cache, h, t, declared, edition, overflow, children, part, paid);
    // A signature can still name its own binder here.
    const erased = try @import("../types/mod.zig").fold.erase(ts, declared);
    const output = if (t.opaque_defs.len == 0) erased else blk: {
        var walk: Reveal = .{ .a = a, .ts = ts };
        for (t.opaque_defs) |def| {
            const entry = try walk.defs.getOrPut(a, def.def);
            if (entry.found_existing) return error.GapOpaqueInstantiation;
            entry.value_ptr.* = def.ty;
        }
        break :blk try walk.visit(declared);
    };
    var facts = try @import("build/facts.zig").collect(a, ts, q, cache, h, t, output);
    facts.paid = paid;
    facts.part = part;
    const b = try @import("build/mod.zig").withFacts(a, ts, h, t, output, edition, overflow, facts);
    const proved = switch (try safe.guard(a, ts, q, h.owner, edition, &b)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    if (t.closures.len == 0) return finish(a, ts, &proved, q, facts);
    // What a closure needs is owed by the body around it, so the inner ones go
    // first. The outer one still speaks first.
    var needs: @import("check/constrain.zig").Needs = .empty;
    facts.needs = &needs;
    const Child = struct { expr: usize, depth: usize, out: anyerror!Result = error.GapClosureOrder };
    var inner: std.ArrayList(Child) = .empty;
    for (h.exprs, 0..) |node, i| if (node == .closure) {
        var depth: usize = 0;
        var up = node.closure.def;
        while (up != h.owner) : (depth += 1) up = q.parent(up) orelse return error.GapClosureInfo;
        if (ts.tag(t.expr_ty[i]) == .closure) try needs.put(a, node.closure.def, &.{});
        try inner.append(a, .{ .expr = i, .depth = depth });
    };
    const order = try a.alloc(u32, inner.items.len);
    for (order, 0..) |*slot, i| slot.* = @intCast(i);
    std.mem.sort(u32, order, inner.items, struct {
        fn deeper(items: []const Child, x: u32, y: u32) bool {
            return items[x].depth > items[y].depth;
        }
    }.deeper);
    for (order) |i| {
        const at = inner.items[i].expr;
        if (ts.tag(t.expr_ty[at]) == .coroutine) continue;
        inner.items[i].out = closure(a, ts, q, h, t, at, edition, inside, facts);
        _ = inner.items[i].out catch |err| if (err == error.OutOfMemory) return err;
    }
    const parent = try finish(a, ts, &proved, q, facts);
    if (parent == .fault) return parent;
    for (inner.items) |c| {
        if (ts.tag(t.expr_ty[c.expr]) == .coroutine) {
            if (try @import("build/future.zig").block(a, ts, q, h, t, h.exprs[c.expr].closure, edition, inside, facts, children)) |fault| return .{ .fault = fault };
            continue;
        }
        const out = try c.out;
        if (out == .fault) return out;
        if (children) |list| try list.append(a, out.body);
    }
    return parent;
}
fn closure(a: std.mem.Allocator, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, expr: usize, edition: ids.Edition, overflow: bool, facts: @import("build/facts.zig").Facts) anyerror!Result {
    const child = try @import("build/closure.zig").child(a, ts, h, t, expr, edition, overflow, facts);
    const proved = switch (try safe.guard(a, ts, q, h.owner, edition, &child)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    return finish(a, ts, &proved, q, facts);
}
pub fn lower(a: std.mem.Allocator, ts: ty.Types, b: *const g.Body) !Result {
    return finish(a, ts, b, null, .{});
}
pub fn finish(a: std.mem.Allocator, ts: ty.Types, built: *const g.Body, q: anytype, facts: @import("build/facts.zig").Facts) !Result {
    try validate(built);
    const plan = try @import("linear.zig").plan(a, ts, built, facts);
    // What an instance owes depends on its types, so this runs for each one.
    if (try @import("check/init.zig").check(a, ts, built, plan)) |f| return .{ .fault = f };
    const settled = try @import("teardown.zig").settle(a, built, plan.reached);
    const b = &settled;
    if (facts.part != .instance) if (try checked(a, ts, b, q, facts)) |f| return .{ .fault = f };
    // What runs a task is made from the finished graph, and its own checks come after that.
    if (facts.part == .proof and facts.context == null and !facts.generator) return .{ .body = b.* };
    const body = try @import("drops/mod.zig").elaborate(a, ts, q, b, facts);
    try validate(&body);
    if (facts.context != null or facts.generator) return .{ .body = body };
    if (body.phase == .checked) return .{ .body = try coroutine.transform(a, ts, &body) };
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        const expanded = try @import("drops/glue.zig").expand(a, ts, q, facts.cache orelse return error.MissingSolverCache, &body);
        if (expanded.blocks.ptr != body.blocks.ptr) try validate(&expanded);
        return .{ .body = expanded };
    }
    return .{ .body = body };
}
fn checked(a: std.mem.Allocator, ts: ty.Types, b: *const g.Body, q: anytype, facts: @import("build/facts.zig").Facts) !?Fault {
    if (comptime @TypeOf(q) != @TypeOf(null)) if (facts.threads) for (b.statements, b.statement_origins) |stmt, o| {
        if (stmt != .assign or stmt.assign.value != .thread_local) continue;
        switch (q.kind(b.owner)) {
            .const_, .assoc_const, .anon_const, .static => return .{ .code = .thread_local_in_constant, .origin = o },
            // The address ends with the body: `check/constrain.zig` gives it a lifetime of its own.
            else => {},
        }
    };
    if (try @import("check/access.zig").check(a, ts, b)) |f| return f;
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        const proof = try @import("check/loans.zig").prove(a, ts, q, facts.cache orelse return error.MissingSolverCache, b, facts.args, facts.context != null or facts.generator, facts.paid, facts.needs);
        if (proof.loans == .fault) return proof.loans.fault;
        if (proof.lifetimes != .held) if (try lifetimes(a, ts, b, q, facts, proof)) |f| return f;
        if (proof.loans == .gap) return proof.loans.gap;
    } else {
        // Fixtures without items.
        if (b.annotations.len != 0) return error.GapRegionSignature;
        for (b.statements) |st| if (st == .assign and st.assign.value == .ref) return error.GapBorrowQuery;
    }
    return null;
}
/// Decides a relation between lifetimes of the caller that did not hold for the body as a whole.
fn lifetimes(a: std.mem.Allocator, ts: ty.Types, b: *const g.Body, q: anytype, facts: @import("build/facts.zig").Facts, proof: @import("check/loans.zig").Proof) !?Fault {
    if (proof.lifetimes == .broken) return proof.fault orelse error.GapRegionConstraint;
    // The older check does not know the hidden lifetimes of a closure.
    if (q.kind(b.owner) == .closure) return proof.fault orelse error.GapRegionConstraint;
    // The older check does not know what a path says.
    if (b.written.len != 0) return proof.fault orelse error.GapRegionAnnotation;
    const regions = @import("check/regions.zig");
    var calls = try regions.callsFor(a, ts, q, b);
    if (facts.formats.sources.count() != 0) for (b.blocks, 0..) |block, i| {
        if (block.terminator != .call) continue;
        const c = block.terminator.call;
        if (c.callee != .constant) continue;
        const fn_ty = ts.get(c.callee.constant.ty);
        if (fn_ty != .fn_def) continue;
        const index = facts.formats.sources.get(fn_ty.fn_def.def) orelse continue;
        if (index >= c.args.len) return error.GapFormatSignature;
        try calls.put(a, i, .{ .argument = b.operands[c.args.start + index] });
    };
    // Exact for a returned reference and for annotations.
    if (regions.check(a, ts, q, b, calls) catch |err| return proof.fault orelse err) |f| return f;
    if (ts.tag(b.locals[0].ty) != .ref) return proof.fault orelse error.GapRegionConstraint;
    return null;
}
test {
    _ = @import("unions.zig");
    _ = @import("drops/coroutine.zig");
}

// The typed body erases even free regions. Looking at has_region alone
// would let a hidden reference escape without a member constraint.
const Reveal = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    defs: IdMap(ids.Def, ty.Ty) = .empty,
    cache: IdMap(ty.Ty, ty.Ty) = .empty,
    depth: usize = 0,

    pub fn visit(w: *Reveal, t: ty.Ty) anyerror!ty.Ty {
        if (w.cache.get(t)) |known| return known;
        if (w.depth >= 128) return error.GapOpaqueDepth;
        w.depth += 1;
        defer w.depth -= 1;
        const result = switch (w.ts.get(t)) {
            .alias => |v| blk: {
                if (v.kind != .opaque_) return error.GapOpaqueAlias;
                if (w.defs.get(v.def)) |hidden| break :blk try w.visit(hidden);
                // Another item's opaque type stays closed here. Only its arguments can name a region.
                if (w.ts.flags(t).has_region) return error.GapOpaqueMemberConstraint;
                break :blk try @import("../types/fold.zig").mapChildren(w.ts, t, w);
            },
            .ref, .re_erased, .closure, .coroutine, .coroutine_closure, .param => return error.GapOpaqueMemberConstraint,
            else => if (w.ts.flags(t).has_region) return error.GapOpaqueMemberConstraint else try @import("../types/fold.zig").mapChildren(w.ts, t, w),
        };
        try w.cache.put(w.a, t, result);
        return result;
    }
};
