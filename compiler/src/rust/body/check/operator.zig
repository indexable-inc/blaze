//! Desugar only after checking operand types. A numeric inference variable
//! must stay numeric until fallback, even with no language items in scope.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const h = @import("../hir.zig");
const L = @import("../../types/query.zig").LangItem;
const calls = @import("calls.zig");
const ops = @import("ops.zig");
const T = ty.Term;
const E = h.Expr;
const Def = @import("../../ids.zig").Def;
const eq = @import("../../types/relate.zig").eq;
const associated = @import("associated.zig");

const Pair = struct { regular: L, assign: L };
const pairs = std.enums.directEnumArrayDefault(h.Op, ?Pair, null, 0, .{
    .eq = null,
    .ne = null,
    .lt = null,
    .le = null,
    .gt = null,
    .ge = null,
    .and_ = null,
    .or_ = null,
    .add = .{ .regular = .add, .assign = .add_assign },
    .sub = .{ .regular = .sub, .assign = .sub_assign },
    .mul = .{ .regular = .mul, .assign = .mul_assign },
    .div = .{ .regular = .div, .assign = .div_assign },
    .rem = .{ .regular = .rem, .assign = .rem_assign },
    .bit_and = .{ .regular = .bitand, .assign = .bitand_assign },
    .bit_or = .{ .regular = .bitor, .assign = .bitor_assign },
    .bit_xor = .{ .regular = .bitxor, .assign = .bitxor_assign },
    .shl = .{ .regular = .shl, .assign = .shl_assign },
    .shr = .{ .regular = .shr, .assign = .shr_assign },
});

const Operand = struct {
    at: E,
    ty: T,
};
const Borrow = enum { value, shared, mutable };
pub const Operator = struct {
    trait: L,
    method: ?[]const u8 = null,
    lhs: Borrow = .value,
    rhs: Borrow = .value,
    project: bool = false,
};

/// `&&` and `||` have no trait.
pub fn of(op: h.Op, assign: bool) Operator {
    return switch (op) {
        .and_, .or_ => unreachable,
        .eq, .ne, .lt, .le, .gt, .ge => .{
            .trait = if (op == .eq or op == .ne) .eq else .partial_ord,
            .method = @tagName(op),
            .lhs = .shared,
            .rhs = .shared,
        },
        else => blk: {
            const pair = pairs[@backingInt(op)].?;
            break :blk .{ .trait = if (assign) pair.assign else pair.regular, .lhs = if (assign) .mutable else .value };
        },
    };
}

pub fn traitOf(q: anytype, item: L) ?Def {
    return switch (item) {
        inline .add,
        .sub,
        .mul,
        .div,
        .rem,
        .bitand,
        .bitor,
        .bitxor,
        .shl,
        .shr,
        .add_assign,
        .sub_assign,
        .mul_assign,
        .div_assign,
        .rem_assign,
        .bitand_assign,
        .bitor_assign,
        .bitxor_assign,
        .shl_assign,
        .shr_assign,
        .eq,
        .partial_ord,
        .index,
        .index_mut,
        .neg,
        .not,
        .deref,
        .deref_mut,
        => |tag| q.lang(tag),
        else => null,
    };
}

/// Decide before looking for an impl, without solving a general variable to make it scalar.
pub fn compared(c: anytype, e: E, value: T) !T {
    var scalar = value;
    while (c.ts.tag(scalar) == .ref) scalar = c.table.shallow(c.ts.field(scalar, .ref, .ty));
    if (scalar == value) return value;
    const k = c.ts.get(scalar);
    if (ops.class(c.ts, scalar) == .other and k != .arbitrary_int and !(k == .infer and k.infer.kind != .general)) {
        return value;
    }
    var t = value;
    while (t != scalar) {
        t = c.table.shallow(c.ts.field(t, .ref, .ty));
        try c.adjust(e, .{ .deref = null }, t);
    }
    return scalar;
}

pub fn binary(c: anytype, e: E, x: anytype, left: T, right: T, comptime assign: bool) anyerror!T {
    const op = of(x.op, assign);
    return apply(c, e, op, .{ .at = x.lhs, .ty = left }, .{ .at = x.rhs, .ty = right });
}

/// The right side that the only impl for `left` takes, to which the operand then coerces:
/// `string + &other` passes a `&str`.
pub fn takes(c: anytype, op: h.Op, assign: bool, left: T) !?T {
    if (open(c, left)) return null;
    // Without the trait no impl says what it takes.
    return accepted(c, traitOf(c.q, of(op, assign).trait) orelse return null, left);
}

fn accepted(c: anytype, tr: Def, left: T) !?T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
    // `it.next() == Some(b"")` knows the item only after the goals on it.
    if ((try c.table.holds(left)).has_infer) try calls.solve(c, false);
    const right = try c.table.fresh(.ty, .general);
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    // The operator itself proves the goal and owes what that takes.
    const mark = c.table.owed.items.len;
    defer c.table.owed.shrinkRetainingCapacity(mark);
    var goals: std.ArrayList(T) = .empty;
    defer goals.deinit(c.a);
    if (try s.expand(try between(c, tr, left, right), &goals) == null) return null;
    // `&[u8]: PartialOrd<&?B>` leaves `[u8]: PartialOrd<?B>`, which has one answer too.
    var i: usize = 0;
    while (i < goals.items.len and i < 8 and (try c.table.holds(right)).has_infer) : (i += 1) {
        const goal = try c.table.resolve(goals.items[i]);
        if (c.ts.tag(goal) == .is_trait and goal.isLocal()) _ = try s.expand(goal, &goals);
    }
    return if (open(c, right)) null else try c.table.resolve(right);
}

pub fn between(c: anytype, tr: Def, left: T, right: T) !T {
    return c.ts.traitGoal(tr, try c.ts.list(&.{ .of(.ty, left), .of(.ty, right) }));
}

/// Whether `e` itself is changed. What a `*` above it reads the pointer from starts shared: that `*` then asks for
/// the mutable form of each step that has one, which a raw pointer does not need.
pub fn mutating(c: anytype, e: E) bool {
    var i = c.depth - 1;
    var child = e;
    while (i != 0) {
        i -= 1;
        const parent = c.stack[i];
        switch (c.b.exprs[@backingInt(parent)]) {
            inline .assign, .assign_op => |x| return x.lhs == child,
            .borrow => |x| return x.mutability == .mut,
            .field => {},
            inline .index, .member => |x| if (x.value != child) return false,
            else => return false,
        }
        child = parent;
    }
    return false;
}

pub fn unary(c: anytype, e: E, x: @FieldType(h.Node, "unary"), value: T) anyerror!T {
    const op: Operator = switch (x.op) {
        .neg => .{ .trait = .neg },
        .not => .{ .trait = .not },
        .deref => if (mutating(c, e))
            .{ .trait = .deref_mut, .lhs = .mutable, .project = true }
        else
            .{ .trait = .deref, .lhs = .shared, .project = true },
    };
    return apply(c, e, op, .{ .at = x.value, .ty = value }, null);
}

pub fn index(c: anytype, e: E, x: @FieldType(h.Node, "index"), base: T, written: T) anyerror!T {
    const mark = c.table.owed.items.len;
    defer calls.place(c, mark, e);
    // A loop variable has its type only after the iterator is solved.
    var idx = try calls.known(c, written);
    var current = base;
    const mut = mutating(c, e);
    for (0..recursion.of(c.q) + 1) |_| {
        current = try calls.known(c, current);
        const k = c.ts.get(current);
        if (k == .array or k == .slice) {
            if (idx == T.usize or (c.ts.tag(idx) == .infer and c.ts.field(idx, .infer, .kind) == .int)) {
                _ = try ops.coerce(c, x.index, idx, .usize);
                return if (k == .array) k.array.elem else k.slice.elem;
            }
            break;
        }
        if (k == .ref) {
            current = c.table.shallow(k.ref.ty);
            try c.adjust(x.value, .{ .deref = null }, current);
            continue;
        }
        // `x[1]` with `x: &_`: the steps from `x` to what has elements are part of the program.
        if (k == .infer and k.infer.kind == .general and current != c.table.shallow(base)) {
            return c.fault(e, .type_annotations_needed, base, .err);
        }
        if (k != .adt and k != .param and k != .dynamic and !(k == .alias and k.alias.kind == .opaque_)) break;
        if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        // An index implementation on the wrapper takes precedence over
        // dereferencing it. Probe the shared operation before requiring mutation.
        if (c.q.lang(.index)) |tr| {
            switch ((try s.prove(try between(c, tr, current, idx))).status) {
                .yes => break,
                .ambiguous => {
                    var candidates = c.q.implsOf(c.table.home, tr, .of(c.ts, current));
                    if (k != .adt or candidates.next() != null) break;
                    for (c.ts.items(s.env)) |arg| {
                        const pred = c.ts.get(arg.term());
                        if (pred == .is_trait and pred.is_trait.trait == tr) return error.AmbiguousIndex;
                    }
                },
                // `map[id]` with a `&&K` passes the `&K` that the only impl takes.
                .no => if (c.ts.tag(idx) == .ref) if (try accepted(c, tr, current)) |to| if (c.ts.tag(to) == .ref) {
                    idx = try ops.coerce(c, x.index, idx, to);
                    break;
                },
                .overflow => return c.fault(e, .endless_goal, try between(c, tr, current, idx), .err),
            }
        }
        const next = try deref(c, &s, e, current) orelse break;
        try step(c, e, x.value, current, next, mutability(if (mut) .mutable else .shared));
        current = next;
    } else return c.fault(e, .endless_deref, base, .err);
    const op: Operator = if (mut)
        .{ .trait = .index_mut, .lhs = .mutable, .project = true }
    else
        .{ .trait = .index, .lhs = .shared, .project = true };
    return apply(c, e, op, .{ .at = x.value, .ty = current }, .{ .at = x.index, .ty = idx });
}

fn mutability(mode: Borrow) ty.Mutability {
    return if (mode == .mutable) .mut else .not;
}

fn argument(c: anytype, input: Operand, expected: T, mode: Borrow) !void {
    const actual = if (mode == .value) input.ty else try ops.reference(c.ts, input.ty, mutability(mode));
    if (!try eq(&c.table, actual, expected)) return c.fault(input.at, .mismatched_types, actual, expected);
}

/// An operator whose operands inference had not decided when it was checked.
pub const Use = struct {
    at: E,
    op: Operator,
    lhs: Operand,
    rhs: ?Operand,

    fn borrow(u: Use, c: anytype) !void {
        const operands = [_]struct { ?Operand, Borrow }{ .{ u.lhs, u.op.lhs }, .{ u.rhs, u.op.rhs } };
        for (operands) |entry| {
            const mode = entry[1];
            const input = entry[0] orelse continue;
            if (mode == .value) continue;
            const m = mutability(mode);
            try c.adjust(
                input.at,
                .{ .borrow = .{ .mutability = m, .two_phase = mode == .mutable and !u.op.project } },
                try ops.reference(c.ts, input.ty, m),
            );
        }
    }
};

fn open(c: anytype, t: T) bool {
    const k = c.ts.get(c.table.shallow(t));
    return k == .infer and k.infer.kind == .general;
}

/// The goals of a deferred operator hold by now, for primitive operands through
/// the impls that forward to the built-in meaning. Those take that meaning.
pub fn decide(c: anytype) !void {
    for (c.operators.items) |u| {
        const primitive = ops.class(c.ts, c.table.shallow(u.lhs.ty)) != .other and
            (u.rhs == null or ops.class(c.ts, c.table.shallow(u.rhs.?.ty)) != .other);
        if (primitive) c.resolution[@backingInt(u.at)] = .builtin else try u.borrow(c);
    }
}

pub fn method(q: anytype, tr: Def, name: []const u8) !Def {
    for ((try q.trait(tr)).items) |id| {
        if (q.kind(id) == .assoc_fn and std.mem.eql(u8, q.text(q.name(id)), name)) return id;
    }
    return error.OperatorMethod;
}

/// The call that compares a string with a pattern.
pub fn textual(ts: ty.Types, q: anytype) !@FieldType(@import("../typed.zig").Resolution, "item") {
    const tr = q.lang(.eq) orelse return error.MissingOperatorTrait;
    return .{ .def = try method(q, tr, "eq"), .args = try ts.list(&.{ .of(.ty, .prim(.str)), .of(.ty, .prim(.str)) }) };
}

fn apply(c: anytype, e: E, op: Operator, left: Operand, right: ?Operand) anyerror!T {
    const d = traitOf(c.q, op.trait) orelse return error.MissingOperatorTrait;
    const name = op.method orelse @tagName(op.trait);
    const item = try method(c.q, d, name);
    const args = try c.ts.list(if (right) |r|
        &.{ ty.Arg.of(.ty, left.ty), ty.Arg.of(.ty, r.ty) }
    else
        &.{ty.Arg.of(.ty, left.ty)});
    if ((try c.q.generics(item)).count() != c.ts.items(args).len) return error.OperatorGenerics;
    try associated.traitBound(c, e, d, args);
    try calls.bounds(c, e, d, args);
    try calls.bounds(c, e, item, args);
    const sig = try calls.deferProjections(c, e, try calls.signature(c, item, args));
    const terms = c.ts.items(c.ts.field(sig, .sig, .tys));
    if (terms.len != c.ts.items(args).len + 1) return error.OperatorArity;
    try argument(c, left, terms[0].term(), op.lhs);
    if (right) |r| try argument(c, r, terms[1].term(), op.rhs);
    const use: Use = .{ .at = e, .op = op, .lhs = left, .rhs = right };
    if (open(c, left.ty) or (right != null and open(c, right.?.ty))) {
        try c.operators.append(c.a, use);
    } else {
        try use.borrow(c);
    }
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = item, .args = args } };
    const out = terms[terms.len - 1].term();
    if (!op.project) return out;
    const k = c.ts.get(out);
    if (k != .ref) return error.OperatorResult;
    return k.ref.ty;
}

/// What a box owns. The language itself reaches it, so it can be borrowed in part and moved out.
pub fn contents(c: anytype, t: T) ?T {
    const kind = c.ts.get(t);
    if (kind != .adt or (c.q.lang(.owned_box) orelse return null) != kind.adt.def) return null;
    return c.table.shallow(c.ts.items(kind.adt.args)[0].term());
}

/// Record that `at` is dereferenced from `base` to `next`. A type that inference had not decided must still turn out to
/// have it.
pub fn step(c: anytype, e: E, at: E, base: T, next: T, mut: ty.Mutability) !void {
    const built_in = contents(c, base) != null;
    if (mut == .mut and !built_in) try mutable(c, e, base);
    try c.adjust(at, .{ .deref = if (built_in) null else mut }, next);
    if (built_in or !base.isLocal()) return;
    const args = try c.ts.list(&.{.of(.ty, base)});
    if (c.q.lang(.deref)) |tr| try associated.traitBound(c, e, tr, args);
    // What `deref` asked for was idle.
    if (c.q.lang(.deref_target)) |target| {
        try c.pending.append(c.a, .{
            .at = e,
            .pred = try c.ts.make(.{ .is_projection = .{
                .regions = 0,
                .def = target,
                .args = args,
                .term = .of(.ty, next),
            } }),
        });
    }
}

pub fn deref(c: anytype, s: anytype, at: E, base: T) anyerror!?T {
    if (contents(c, base)) |t| return t;
    // Without the trait nothing can overload `*`.
    const tr = c.q.lang(.deref) orelse return null;
    if (c.ts.tag(base) == .adt and !try associated.headed(c, s.env, tr, base)) return null;
    const target = c.q.lang(.deref_target) orelse return error.MissingDerefTarget;
    // A step that is not taken owes nothing, and its debts would name variables that nothing decides.
    const mark = c.table.owed.items.len;
    var taken = false;
    defer if (taken) calls.place(c, mark, at) else c.table.owed.shrinkRetainingCapacity(mark);
    const next = try c.table.fresh(.ty, .general);
    const args = try c.ts.list(&.{.of(.ty, base)});
    const goal = try c.ts.make(.{ .is_projection = .{
        .regions = 0,
        .def = target,
        .args = args,
        .term = .of(.ty, next),
    } });
    switch ((try s.prove(goal)).status) {
        .yes => {
            taken = true;
            return c.table.shallow(next);
        },
        .no => return null,
        // The fresh output keeps a projection local even for a concrete
        // non-dereferenceable type. Ask about the input alone before stalling.
        .ambiguous => switch ((try s.require(tr, base)).status) {
            .no => return null,
            .yes, .ambiguous => {
                // What `Cow<?B>` derefs to follows from its only impl. Whether that applies is the step's goal.
                if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.AmbiguousDerefTarget;
                var goals: std.ArrayList(T) = .empty;
                defer goals.deinit(c.a);
                var to = (try s.expand(goal, &goals) orelse {
                    // Which impl of several it is can wait for a goal: `Matrix<T, <Shape as Same<N, N>>::Rows, ..>`.
                    try calls.solve(c, false);
                    const now = try c.table.resolve(base);
                    return if (now != base) deref(c, s, at, now) else error.AmbiguousDerefTarget;
                }).value.?;
                if ((try s.normalize(&to)).status != .yes) {
                    // A field's `ArrayVec<S::Stack>` has a variable for `S::Stack` until its goal is solved.
                    try calls.solve(c, false);
                    const now = try c.table.resolve(base);
                    if (now != base) return deref(c, s, at, now);
                    // `&SmallVec<?A>` is a `&[?X]`, and `?A` says what `?X` is once it has a type.
                    const asked = c.pending.items.len;
                    to = try calls.deferProjections(c, at, to);
                    // `step` asks for all of it if the step is taken. A method can be found before it.
                    if (base.isLocal()) for (c.pending.items[asked..]) |*g| g.rest();
                }
                if (!try eq(&c.table, next, to)) return error.AmbiguousDerefTarget;
                taken = true;
                return c.table.shallow(next);
            },
            .overflow => return c.fault(at, .endless_goal, goal, .err),
        },
        .overflow => return c.fault(at, .endless_goal, goal, .err),
    }
}

pub fn mutable(c: anytype, e: E, base: T) !void {
    const tr = c.q.lang(.deref_mut) orelse return error.MissingMutableDeref;
    const args = try c.ts.list(&.{.of(.ty, base)});
    try associated.traitBound(c, e, tr, args);
}

/// The place that `e` is a part of or is reached through.
pub fn beneath(c: anytype, e: E) ?E {
    return switch (c.b.exprs[@backingInt(e)]) {
        .field => |x| x.value,
        .member => |x| x.value,
        .index => |x| x.value,
        .unary => |x| if (x.op == .deref) x.value else null,
        else => null,
    };
}

/// The place `top` turned out to be borrowed to change it, so each overloaded step to it must allow that.
/// A step whose type has no mutable form stays shared, and the access check refuses the borrow.
/// `to` is where the changes of `top` and of what is below it end.
pub fn mutate(c: anytype, s: anytype, at: E, top: E, to: usize) !void {
    var e = top;
    const from = c.spans[@backingInt(top)].from;
    // The changes of a place come after those of the places below it.
    var k = to;
    // The operator that borrows `e`, once it is a mutable one.
    var borrower: ?E = null;
    while (true) {
        // A dereference is decided by the type before it, which the change before it holds.
        var open_step: ?usize = null;
        scan: while (k > from) : (k -= 1) {
            const change = &c.changes.items[k - 1];
            if (change.expr != e) {
                var below = beneath(c, e);
                while (below) |b| : (below = beneath(c, b)) if (change.expr == b) break :scan;
                continue;
            }
            if (open_step) |i| try stepMutable(c, s, at, change.adjustment.target, i);
            open_step = null;
            switch (change.adjustment.kind) {
                .deref => |overloaded| if (overloaded) |m| {
                    if (m == .not) open_step = k - 1;
                },
                .borrow => |*b| if (borrower != null) {
                    b.mutability = .mut;
                    change.adjustment.target = try ops.reference(
                        c.ts,
                        c.ts.field(change.adjustment.target, .ref, .ty),
                        .mut,
                    );
                    borrower = null;
                },
                else => {},
            }
        }
        if (open_step) |i| try stepMutable(c, s, at, c.expr_ty[@backingInt(e)], i);
        // Its operand types are still open, so its borrows are not recorded yet.
        if (borrower) |b| {
            for (c.operators.items) |*u| {
                if (u.at == b) {
                    u.op.lhs = .mutable;
                }
            }
        }
        borrower = null;
        const next = beneath(c, e) orelse return;
        const tr: ?L = switch (c.b.exprs[@backingInt(e)]) {
            .index => .index_mut,
            .unary => .deref_mut,
            else => null,
        };
        const r = c.resolution[@backingInt(e)];
        if (tr) |l| {
            if (r == .item) {
                if (try mutableItem(c, s, at, l, r.item.args)) |item| {
                    c.resolution[@backingInt(e)] = .{ .item = .{ .def = item, .args = r.item.args } };
                    borrower = e;
                }
            }
        }
        e = next;
    }
}

/// The same for a place whose own conversions already allow the change.
pub fn mutateValue(c: anytype, e: E) !void {
    if (beneath(c, e) == null) return;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    try mutate(c, &s, e, e, c.spans[@backingInt(e)].to);
}

fn stepMutable(c: anytype, s: anytype, at: E, base: T, i: usize) !void {
    if (try mutableItem(c, s, at, .deref_mut, try c.ts.list(&.{.of(.ty, base)})) != null) {
        c.changes.items[i].adjustment.kind.deref = .mut;
    }
}

/// The method of the operator trait `l` for these operands, which then must hold, or null where it cannot.
fn mutableItem(c: anytype, s: anytype, at: E, l: L, args: T) !?Def {
    const tr = traitOf(c.q, l) orelse return error.MissingOperatorTrait;
    var seen: @import("../../map.zig").Map(T, bool) = .empty;
    if (!try s.mayApply(try s.traitGoal(tr, args), &seen)) return null;
    try associated.traitBound(c, at, tr, args);
    return try method(c.q, tr, @tagName(l));
}

const solver = @import("../../types/solve/root.zig");
const recursion = @import("../../recursion.zig");

pub fn field(c: anytype, e: E, x: @FieldType(h.Node, "field"), initial: T) anyerror!T {
    const mark = c.table.owed.items.len;
    defer calls.place(c, mark, e);
    if (c.table.loops.items.items.len != 0) {
        if (try @import("comptime.zig").metadata(c, e, x, c.table.shallow(initial))) |value| return value;
    }
    var base = initial;
    const mut = mutating(c, e);
    // A field that this body may not name does not stand in the way of one behind a deref.
    var hidden: ?T = null;
    for (0..recursion.of(c.q) + 1) |_| {
        base = try calls.known(c, base);
        switch (c.ts.get(base)) {
            .tuple => |tuple| {
                const text = c.q.text(x.name);
                if (tuple.names != .empty) {
                    var names = std.mem.splitScalar(u8, c.q.text(tuple.names)[1..], ',');
                    for (c.ts.items(tuple.elems), 0..) |elem, i| {
                        if (!std.mem.eql(u8, text, names.next().?)) continue;
                        c.resolution[@backingInt(e)] = .{ .field = @intCast(i) };
                        return elem.term();
                    }
                    return c.fault(e, .no_field, base, .err);
                }
                if (text.len > 1 and text[0] == '0') return c.fault(e, .no_field, base, .err);
                for (text) |ch| if (!std.ascii.isDigit(ch)) return c.fault(e, .no_field, base, .err);
                const i = std.fmt.parseUnsigned(u32, text, 10) catch return c.fault(e, .no_field, base, .err);
                const elems = c.ts.items(tuple.elems);
                if (i >= elems.len) return c.fault(e, .no_field, base, .err);
                c.resolution[@backingInt(e)] = .{ .field = i };
                return elems[i].term();
            },
            .adt => {
                if (try @import("mod.zig").project(c, e, base, x.name)) |found| switch (found) {
                    .value => |value| return value,
                    .private => if (hidden == null) {
                        hidden = base;
                    },
                };
            },
            .ref => |r| {
                base = c.table.shallow(r.ty);
                try c.adjust(x.value, .{ .deref = null }, base);
                continue;
            },
            .param, .dynamic, .alias => {},
            .infer => return error.InferredFieldReceiver,
            else => return missing(c, e, base, hidden),
        }
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        const next = try deref(c, &s, e, base) orelse return missing(c, e, base, hidden);
        try step(c, e, x.value, base, next, mutability(if (mut) .mutable else .shared));
        base = next;
    }
    return c.fault(e, .endless_deref, initial, .err);
}

fn missing(c: anytype, e: E, last: T, hidden: ?T) !T {
    return if (hidden) |t| c.fault(e, .private, t, .err) else c.fault(e, .no_field, last, .err);
}

/// Whether dereferencing `from` arrives at what the reference `to` points at.
pub fn reaches(c: anytype, e: E, from: T, to: T) anyerror!bool {
    const dest = c.ts.get(to);
    if (dest != .ref or c.ts.tag(from) != .ref) return false;
    const target = try calls.known(c, dest.ref.ty);
    const target_kind = c.ts.get(target);
    if (target_kind == .infer and target_kind.infer.kind == .general) return false;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var base = from;
    for (0..recursion.of(c.q) + 1) |_| {
        base = switch (c.ts.get(base)) {
            .ref => |r| if (dest.ref.mutability == .mut and r.mutability != .mut)
                return false
            else
                c.table.shallow(r.ty),
            .adt, .param, .dynamic, .alias => try deref(c, &s, e, base) orelse return false,
            else => return false,
        };
        base = try calls.known(c, base);
        const base_kind = c.ts.get(base);
        if (base_kind == .infer and base_kind.infer.kind == .general) return false;
        if (try eq(&c.table, base, target)) return true;
    }
    return c.fault(e, .endless_deref, from, .err);
}

pub fn coerceReference(c: anytype, e: E, from: T, to: T) anyerror!T {
    const dest = c.ts.get(to).ref;
    var base = from;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    for (0..recursion.of(c.q) + 1) |_| {
        switch (c.ts.get(base)) {
            .ref => |r| {
                if (dest.mutability == .mut and r.mutability != .mut) break;
                base = c.table.shallow(r.ty);
                try c.adjust(e, .{ .deref = null }, base);
            },
            .adt, .param, .dynamic, .alias => {
                const next = try deref(c, &s, e, base) orelse break;
                try step(c, e, e, base, next, dest.mutability);
                base = next;
            },
            else => break,
        }
        // `ManuallyDrop<<S as Class>::Inner>`: a projection inside is a variable until its goal is solved.
        base = try calls.known(c, base);
        if (try eq(&c.table, base, dest.ty)) {
            try c.adjust(e, .{ .borrow = .{ .mutability = dest.mutability, .two_phase = false } }, to);
            return to;
        }
    } else return c.fault(e, .endless_deref, from, .err);
    return c.fault(e, .mismatched_types, from, to);
}
