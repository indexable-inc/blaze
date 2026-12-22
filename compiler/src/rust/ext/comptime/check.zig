//! Types of `inline for` and `x.[f]`, once for all members.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const hir = @import("../../body/hir.zig");
const members = @import("members.zig");
const calls = @import("../../body/check/calls.zig");
const operator = @import("../../body/check/operator.zig");
const solver = @import("../../types/solve/root.zig");
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;
const E = hir.Expr;

pub fn loop(c: anytype, e: E, x: *const hir.Unroll) anyerror!T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.MemberFacts;
    if (c.nesting != 0 or c.lambda.scope != null) return error.GapMemberLoopScope;
    var domain = c.table.shallow(try c.expr(x.domain, null));
    if (c.pending.items.len != 0) {
        try calls.solve(c, false);
        domain = c.table.shallow(domain);
    }
    const k = c.ts.get(domain);
    if (k == .infer) return c.fault(x.domain, .type_annotations_needed, domain, .err);
    if (k != .adt or c.q.lang(.blaze_fields) != k.adt.def) return c.fault(x.domain, .not_iterable, domain, .err);
    const args = c.ts.items(k.adt.args);
    if (args.len != 2 or args[0].sort != .ty or args[1].sort != .ty) return error.MemberDomainArguments;
    if (c.table.shallow(args[1].term()) != T.unit) return error.GapMemberFilter;
    const container = try c.table.resolve(args[0].term());
    switch (c.ts.tag(container)) {
        .infer => return c.fault(x.domain, .type_annotations_needed, domain, .err),
        .param, .alias => if (!c.table.loops.owns(container)) return error.GapGenericMembers,
        else => {},
    }
    if (try members.reflectable(c.ts, c.q, container) == false) return c.fault(x.domain, .private, container, .err);
    const own = try members.params(c.ts, (try c.q.generics(c.b.owner)).count(), x.index);
    try c.table.loops.items.append(c.table.a, .{ .unroll = x, .origin = c.b.expr_origins[@backingInt(e)], .container = container, .key = own.key, .value = own.value });
    try c.loops.append(c.a, .{ .label = e, .ty = .unit });
    try @import("../../body/check/pattern.zig").pattern(c, x.pat, own.key, .move);
    _ = try c.expr(x.body, .unit);
    _ = c.loops.pop();
    return .unit;
}

pub fn member(c: anytype, e: E, x: @FieldType(hir.Node, "member")) anyerror!T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.MemberFacts;
    // A capture would have to name one field for all members.
    if (c.lambda.scope != null) return error.GapMemberCapture;
    const key = c.table.shallow(try c.expr(x.member, null));
    const of = (c.table.loops.find(key) orelse return c.fault(x.member, .no_field, key, .err)).*;
    if (c.resolution[@backingInt(x.member)] != .local) return error.GapMemberExpression;
    var base = c.table.shallow(try c.expr(x.value, null));
    const mut = operator.mutating(c, e);
    for (0..64) |_| {
        const snap = c.table.snapshot();
        if (try eq(&c.table, base, of.container)) {
            c.table.commit(snap);
            return of.value;
        }
        c.table.rollback(snap);
        switch (c.ts.get(base)) {
            .ref => |r| {
                base = c.table.shallow(r.ty);
                try c.adjust(x.value, .{ .deref = null }, base);
                continue;
            },
            .adt, .param, .dynamic => {},
            .infer => return error.InferredFieldReceiver,
            else => return c.fault(e, .mismatched_types, base, of.container),
        }
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        const next = try operator.deref(c, &s, base) orelse return c.fault(e, .mismatched_types, base, of.container);
        if (mut) try operator.mutable(c, e, base);
        try c.adjust(x.value, .{ .deref = if (mut) .mut else .not }, next);
        base = next;
    }
    return error.FieldDerefDepth;
}

/// Points a failure at the loop and the member that caused it.
pub fn blame(c: anytype) void {
    const f = if (c.failure) |*f| f else return;
    const who = c.table.loops.culprit orelse return;
    switch (f.code) {
        .unsatisfied_bound, .no_method, .invalid_operand, .projection_mismatch => {},
        else => return,
    }
    f.origin = who.loop;
    f.name = who.field;
    f.member = true;
    f.b = who.ty;
}

/// No row outside a loop may have a type that stands for its members.
pub fn contained(c: anytype) !void {
    if (c.table.loops.items.items.len == 0) return;
    const columns = .{ .{ c.expr_ty, "expr" }, .{ c.pat_ty, "pat" }, .{ c.local_ty, "local" } };
    inline for (columns) |column| for (column[0], 0..) |t, i| {
        if (!c.ts.flags(t).has_param) continue;
        for (c.table.loops.items.items) |l| {
            const first = @field(l.unroll.first, column[1]);
            const last = @field(l.unroll.last, column[1]);
            if (i >= first and i < last) continue;
            if (!try members.mentions(c.ts, t, .{ .key = l.key, .value = l.value })) continue;
            const origin = switch (comptime column[1][0]) {
                'e' => c.b.expr_origins[i],
                'p' => c.b.pat_origins[i],
                'l' => c.b.locals[i].origin,
                else => comptime unreachable,
            };
            return c.report(origin, .member_escapes, t, .err);
        }
    };
}
