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
pub const Destructors = @import("build/facts.zig").Destructors;
pub const Fault = @import("fault.zig").Fault;
const safe = @import("../ext/safe/mod.zig");
/// Answers of the trait solver. One thread keeps it for all of its bodies.
pub const Cache = @import("../types/mod.zig").solve.Cache;
pub const Result = union(enum) { body: g.Body, fault: Fault };

pub fn run(a: std.mem.Allocator, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    const b = try build(a, ts, h, t, output, edition, overflow);
    return lower(a, ts, &b);
}
pub fn runWithItems(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *Cache, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    return family(a, ts, q, cache, h, t, output, edition, overflow, null);
}
pub fn family(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *Cache, h: *const hir.Body, t: *const typed.Typed, declared: ty.Ty, edition: ids.Edition, checks: bool, children: ?*std.ArrayList(g.Body)) !Result {
    if (t.faults.len != 0) return error.GapFaultedBody;
    if (t.outlives.len != 0) return error.GapOutlives;
    const overflow = checks or safe.proves(q, h.owner, edition);
    if (t.closures.len != 0 and t.closures[0].def == h.owner) return @import("build/future.zig").family(a, ts, q, cache, h, t, declared, edition, overflow, children);
    const output = if (t.opaque_defs.len == 0) declared else blk: {
        var walk: Reveal = .{ .a = a, .ts = ts };
        for (t.opaque_defs) |def| {
            const entry = try walk.defs.getOrPut(a, def.def);
            if (entry.found_existing) return error.GapOpaqueInstantiation;
            entry.value_ptr.* = def.ty;
        }
        break :blk try walk.visit(declared);
    };
    const facts = try @import("build/facts.zig").collect(a, ts, q, cache, h, t, output);
    const b = try @import("build/mod.zig").withFacts(a, ts, h, t, output, edition, overflow, facts);
    const proved = switch (try safe.guard(a, ts, q, h.owner, edition, &b)) {
        .fault => |f| return .{ .fault = f },
        .body => |x| x,
    };
    const parent = try finish(a, ts, &proved, q, facts);
    if (parent == .fault or t.closures.len == 0) return parent;
    for (h.exprs, 0..) |node, i| if (node == .closure) {
        if (ts.tag(t.expr_ty[i]) == .coroutine) {
            if (try @import("build/future.zig").block(a, ts, q, h, t, node.closure, edition, overflow, facts, children)) |fault| return .{ .fault = fault };
            continue;
        }
        const child = try @import("build/closure.zig").child(a, ts, h, t, i, edition, overflow, facts);
        const inner = switch (try safe.guard(a, ts, q, h.owner, edition, &child)) {
            .fault => |f| return .{ .fault = f },
            .body => |x| x,
        };
        const out = try finish(a, ts, &inner, q, facts);
        if (out == .fault) return out;
        if (children) |list| try list.append(a, out.body);
    };
    return parent;
}
pub fn lower(a: std.mem.Allocator, ts: ty.Types, b: *const g.Body) !Result {
    return finish(a, ts, b, null, .{});
}
pub fn finish(a: std.mem.Allocator, ts: ty.Types, built: *const g.Body, q: anytype, facts: @import("build/facts.zig").Facts) !Result {
    try validate(built);
    const plan = try @import("../ext/effects/linear.zig").plan(a, ts, built, facts);
    if (try @import("check/init.zig").check(a, built, plan)) |f| return .{ .fault = f };
    const settled = try @import("../ext/effects/teardown.zig").settle(a, built, plan.reached);
    const b = &settled;
    for (b.statements, b.statement_origins) |st, o| {
        if (st != .assign or st.assign.place.path.len == 0) continue;
        const p = st.assign.place;
        var t = b.locals[@backingInt(p.local)].ty;
        for (b.projection(p)) |step| switch (step) {
            .deref => switch (ts.get(t)) {
                inline .ref, .ptr => |v| {
                    if (v.mutability == .not) return .{ .fault = .{ .origin = o, .code = .readonly } };
                    t = v.ty;
                },
                else => return error.GapDerefWrite,
            },
            .field => |f| t = f.ty,
            .index => switch (ts.get(t)) {
                inline .array, .slice => |v| t = v.elem,
                else => return error.GapIndexWrite,
            },
            .constant_index, .subslice, .downcast => return error.GapProjectedWrite,
        };
    }
    const regions = @import("check/regions.zig");
    var calls: regions.Calls = if (comptime @TypeOf(q) != @TypeOf(null)) try regions.callsFor(a, ts, q, b) else .empty;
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
    const proof = if (comptime @TypeOf(q) != @TypeOf(null)) try @import("check/loans.zig").prove(a, ts, q, b) else .conflict;
    if (proof != .accepted) {
        if (try @import("check/borrow.zig").check(a, b, ts, @TypeOf(q) != @TypeOf(null), calls, facts.formats.elem, facts.pin)) |f| return .{ .fault = f };
        if (proof == .stored) return error.GapCallStoresLoan;
    }
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (try regions.check(a, ts, q, b, calls)) |f| return .{ .fault = f };
    }
    if (comptime @TypeOf(q) == @TypeOf(null)) {
        if (b.annotations.len != 0) return error.GapRegionSignature;
    }
    const body = try @import("drops/mod.zig").elaborateWithFacts(a, ts, b, facts);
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
test {
    _ = @import("test.zig");
    _ = @import("../ext/types/unions_flow.zig");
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
            .alias => |v| if (v.kind == .opaque_) try w.visit(w.defs.get(v.def) orelse return error.GapOpaqueDefinition) else return error.GapOpaqueAlias,
            .ref, .re_erased, .closure, .coroutine, .coroutine_closure, .param => return error.GapOpaqueMemberConstraint,
            else => if (w.ts.flags(t).has_region) return error.GapOpaqueMemberConstraint else try @import("../types/fold.zig").mapChildren(w.ts, t, w),
        };
        try w.cache.put(w.a, t, result);
        return result;
    }
};
