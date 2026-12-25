//! Types of `inline for` and `x.[f]`, once for all members.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const typed = @import("../typed.zig");
const hir = @import("../hir.zig");
const members = @import("../../types/members.zig");
const calls = @import("calls.zig");
const operator = @import("operator.zig");
const solver = @import("../../types/solve/root.zig");
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;
const E = hir.Expr;
const ops = @import("ops.zig");

pub fn domainType(c: anytype, e: E, path: *const hir.Path) anyerror!T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.MemberFacts;
    const args = path.args[0].explicit;
    if (args.len != 1) return c.fault(e, .wrong_generic_count, .err, .err);
    if (args[0] != .ty) return c.fault(e, .type_annotations_needed, .err, .err);
    const container = try calls.known(c, try c.written(args[0].ty, .{ .expr = e }));
    return members.domainOf(c.ts, c.q, container, path.base.lang == .blaze_variants);
}

fn bound(c: anytype, e: E, container: T, comptime item: @import("../../types/query.zig").LangItem) !void {
    const tr = c.q.lang(item) orelse return error.MissingMemberBound;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    const goal = try s.traitGoal(tr, try c.ts.list(&.{.of(.ty, container)}));
    const result = try s.prove(goal);
    switch (result.status) {
        .yes => {},
        .no => return c.fault(e, .unsatisfied_bound, goal, result.failed orelse .err),
        .ambiguous => return c.fault(e, .undecided_bound, goal, .err),
        .overflow => return c.fault(e, .endless_goal, goal, .err),
    }
}

pub fn metadata(c: anytype, e: E, x: @FieldType(hir.Node, "field"), base: T) !?T {
    // A payload loop binds the field borrow directly, without a separate key.
    const l = c.table.loops.find(base) orelse blk: {
        if (c.ts.tag(base) != .ref) return null;
        const subject = c.table.shallow(c.ts.field(base, .ref, .ty));
        for (c.table.loops.items.items) |*candidate| {
            if (candidate.payload and candidate.value == subject) break :blk candidate;
        }
        return null;
    };
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.MemberFacts;
    if (!l.active and
        !l.payload and
        !c.b.editionAt(l.origin).isBlaze() and
        hir.reflection(c.b.exprs[@backingInt(l.unroll.domain)]) == null)
    {
        return null;
    }
    if (c.lambda.scope != null) return error.GapMemberCapture;
    if (c.resolution[@backingInt(x.value)] != .local) return error.GapMemberExpression;
    if (operator.mutating(c, e)) return c.fault(e, .invalid_place, base, .err);
    const slot = std.meta.stringToEnum(hir.Metadata, c.q.text(x.name)) orelse return c.fault(e, .no_field, base, .err);
    const variants = c.q.lang(.blaze_variants) == c.ts.field(l.domain, .adt, .def);
    switch (slot) {
        .index => return T.prim(.usize),
        .name => {},
        .payload => {
            if (!l.active) return c.fault(e, .no_field, base, .err);
            return try ops.reference(c.ts, base, .not);
        },
        .value => {
            if (!variants) return c.fault(e, .no_field, base, .err);
            const container = l.container(c.ts);
            try bound(c, e, container, .blaze_unit_enum);
            return container;
        },
        .tag, .lower, .snake, .kebab, .screaming => if (!variants) return c.fault(e, .no_field, base, .err),
        .ty_name, .type_tag => if (variants) return c.fault(e, .no_field, base, .err),
        .offset, .size, .@"align" => {
            if (variants) return c.fault(e, .no_field, base, .err);
            return T.prim(.usize);
        },
    }
    return try ops.reference(c.ts, .prim(.str), .not);
}

// Each loop owns fresh parameters. Keep their bounds for deferred goals too.
fn assumeFields(c: anytype, container: T, value: T) !void {
    const env = try calls.environment(c);
    var extra: std.ArrayList(ty.Arg) = .empty;
    defer extra.deinit(c.a);
    for (c.ts.items(env)) |fact| {
        const k = c.ts.get(fact.term());
        if (k != .each_field or c.ts.items(k.each_field.args)[0].term() != container) continue;
        try extra.append(c.a, .of(.ty, try members.instance(c.ts, k.each_field, value)));
    }
    // Only the tail can be unsized, and then the container is unsized too.
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, env);
    inline for (.{ .sized, .meta_sized }) |lang| {
        if (c.q.lang(lang)) |tr| {
            const goal = try s.traitGoal(tr, try c.ts.list(&.{.of(.ty, container)}));
            if ((try s.prove(goal)).status == .yes) {
                try extra.append(c.a, .of(.ty, try s.traitGoal(tr, try c.ts.list(&.{.of(.ty, value)}))));
            }
        }
    }
    if (extra.items.len != 0) c.env = try solver.concat(c.ts, c.ts.items(env), extra.items);
}

pub fn loop(c: anytype, e: E, x: *const hir.Unroll) anyerror!T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.MemberFacts;
    if (c.nesting != 0 or c.lambda.scope != null) return error.GapMemberLoopScope;
    var domain = c.table.shallow(try c.expr(x.domain, null));
    if (c.pending.items.len != 0) {
        try calls.solve(c, false);
        domain = c.table.shallow(domain);
    }
    // A borrowed enum chooses one variant. Its payload token ranges over
    // shared field borrows, with the same view as Variant::fields.
    var active = false;
    var payload = false;
    if (c.ts.tag(domain) == .ref) {
        const r = c.ts.get(try c.table.resolve(domain)).ref;
        if (r.mutability != .not) return error.GapMutableMemberLoop;
        const token = if (x.from_value) null else c.table.loops.find(r.ty);
        if (token) |outer| {
            if (!outer.active) return c.fault(x.domain, .not_iterable, domain, .err);
            if (!payloadSource(c, x.domain)) return error.GapMemberPayloadUse;
            payload = true;
            domain = try members.domainOf(c.ts, c.q, outer.value, false);
        } else {
            active = !x.from_value;
            domain = try x.borrowedDomain(c.ts, c.q, r.ty);
        }
    }
    const k = c.ts.get(domain);
    if (k == .infer) return c.fault(x.domain, .type_annotations_needed, domain, .err);
    const def = if (k == .adt) k.adt.def else return c.fault(x.domain, .not_iterable, domain, .err);
    const variants = c.q.lang(.blaze_variants) == def;
    if (!variants and c.q.lang(.blaze_fields) != def) return c.fault(x.domain, .not_iterable, domain, .err);
    const args = c.ts.items(k.adt.args);
    if (args.len != @as(usize, if (variants) 1 else 2) or args[0].sort != .ty) return error.MemberDomainArguments;
    if (!variants) {
        if (args[1].sort != .ty) return error.MemberDomainArguments;
        if (c.table.shallow(args[1].term()) != T.unit) return error.GapMemberFilter;
    }
    domain = try c.table.resolve(domain);
    const container = c.ts.items(c.ts.field(domain, .adt, .args))[0].term();
    const direct = x.from_value or active or hir.reflection(c.b.exprs[@backingInt(x.domain)]) != null;
    const tag = c.ts.tag(container);
    if (tag == .infer) return c.fault(x.domain, .type_annotations_needed, domain, .err);
    if (tag == .param or tag == .alias) {
        if (!try c.table.loops.inside(c.ts, container)) {
            if (!direct and !c.b.editionAt(c.b.expr_origins[@backingInt(e)]).isBlaze()) return error.GapGenericMembers;
            if (variants) {
                try bound(c, x.domain, container, .blaze_enum);
            } else {
                try bound(c, x.domain, container, .blaze_struct);
            }
        }
    } else if (direct) {
        if (variants) {
            if (try members.enumerable(c.ts, c.q, container) != true) {
                return c.fault(x.domain, .not_iterable, container, .err);
            }
        } else if (tag != .tuple and
            (tag != .adt or (try c.q.adt(c.ts.field(container, .adt, .def))).kind != .struct_))
        {
            return c.fault(x.domain, .not_iterable, container, .err);
        }
    }
    if (!variants and try members.reflectable(c.ts, c.q, container, c.b.owner) == false) {
        return c.fault(x.domain, .private, container, .err);
    }
    const own = try members.params(c.ts, (try c.q.generics(c.b.owner)).count(), x.index);
    try c.table.loops.items.append(c.table.a, .{
        .unroll = x,
        .origin = c.b.expr_origins[@backingInt(e)],
        .domain = domain,
        .active = active,
        .payload = payload,
        .key = own.key,
        .value = own.value,
    });
    if (!variants and !payload and (c.ts.flags(container).has_param or tag == .alias)) {
        try assumeFields(c, container, own.value);
    }
    try c.loops.append(c.a, .{ .label = e, .ty = .unit });
    try @import("pattern.zig").pattern(
        c,
        x.pat,
        if (payload) try ops.reference(c.ts, own.value, .not) else own.key,
        .move,
    );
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
    if (c.q.lang(.blaze_fields) != c.ts.field(of.domain, .adt, .def)) return c.fault(x.member, .no_field, key, .err);
    const container = of.container(c.ts);
    if (c.resolution[@backingInt(x.member)] != .local) return error.GapMemberExpression;
    var base = c.table.shallow(try c.expr(x.value, null));
    const mut = operator.mutating(c, e);
    for (0..@import("../../recursion.zig").of(c.q)) |_| {
        const snap = c.table.snapshot();
        if (try eq(&c.table, base, container)) {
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
            .adt, .param, .dynamic, .alias => {},
            .infer => return error.InferredFieldReceiver,
            else => return c.fault(e, .mismatched_types, base, container),
        }
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        const next = try operator.deref(c, &s, e, base) orelse return c.fault(e, .mismatched_types, base, container);
        try operator.step(c, e, x.value, base, next, if (mut) .mut else .not);
        base = next;
    }
    return error.FieldDerefDepth;
}

/// `fault`, pointed at the loop and the member that caused it.
pub fn blamed(c: anytype, fault: typed.Fault) typed.Fault {
    var f = fault;
    const who = c.table.loops.culprit orelse return f;
    switch (f.code) {
        .unsatisfied_bound,
        .undecided_bound,
        .call_inputs,
        .call_arity,
        .closure_kind,
        .no_method,
        .invalid_operand,
        .assigned_operand,
        .unary_operand,
        .not_indexable,
        .not_dereferencable,
        .projection_mismatch,
        => {},
        else => return f,
    }
    f.origin = who.loop;
    f.name = who.field;
    f.member = true;
    f.b = who.ty;
    return f;
}

// The token denotes the match bindings, not a first-class reference to the
// payload. Only a direct projection or its immutable local can name them.
fn payloadSource(c: anytype, e: E) bool {
    const i = @backingInt(e);
    if (c.b.exprs[i] == .field) return true;
    if (c.resolution[i] != .local) return false;
    for (c.b.stmts) |stmt| {
        if (stmt != .let) continue;
        const pat = c.b.pats[@backingInt(stmt.let.pat)];
        if (pat != .bind or pat.bind.local != c.resolution[i].local or pat.bind.mode.is_mut) continue;
        const init = stmt.let.init.unwrap() orelse return false;
        return c.b.exprs[@backingInt(init)] == .field;
    }
    return false;
}

fn payloadUse(c: anytype, e: E) bool {
    for (c.table.loops.items.items) |l| if (l.payload and l.unroll.domain == e) return true;
    if (c.b.exprs[@backingInt(e)] != .field) return false;
    for (c.b.stmts) |stmt| {
        if (stmt != .let or stmt.let.init.unwrap() != e) continue;
        const pat = c.b.pats[@backingInt(stmt.let.pat)];
        return pat == .wild or
            (pat == .bind and !pat.bind.mode.is_mut and !pat.bind.mode.by_ref and pat.bind.sub == .none);
    }
    return false;
}

/// No row outside a loop may have a type that stands for its members.
pub fn contained(c: anytype) !void {
    if (c.table.loops.items.items.len == 0) return;
    const columns = .{ .{ c.expr_ty, "expr" }, .{ c.pat_ty, "pat" }, .{ c.local_ty, "local" } };
    inline for (columns) |column| {
        for (column[0], 0..) |t, i| {
            if (!c.ts.flags(t).has_param) continue;
            for (c.table.loops.items.items) |l| {
                const first = @field(l.unroll.first, column[1]);
                const last = @field(l.unroll.last, column[1]);
                if (i >= first and i < last) {
                    if (comptime column[1][0] == 'e') {
                        if (l.active and
                            c.ts.tag(t) == .ref and
                            c.ts.field(t, .ref, .ty) == l.key and
                            !payloadUse(c, @fromBackingInt(@as(u32, @intCast(i)))))
                        {
                            return error.GapMemberPayloadUse;
                        }
                    }
                    continue;
                }
                if (!try members.mentions(c.ts, t, .{ .key = l.key, .value = l.value })) continue;
                const origin = switch (comptime column[1][0]) {
                    'e' => c.b.expr_origins[i],
                    'p' => c.b.pat_origins[i],
                    'l' => c.b.locals[i].origin,
                    else => comptime unreachable,
                };
                return c.report(origin, .member_escapes, t, .err);
            }
        }
    }
}
