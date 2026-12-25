//! Which error a bound that failed or stayed open is: rustc names one of an operator, of a call or of `Self` as such.
const h = @import("../hir.zig");
const ty = @import("../../types/ty.zig");
const solver = @import("../../types/solve/root.zig");
const eq = @import("../../types/relate.zig").eq;
const Code = @import("../typed.zig").Code;
const Lang = @import("../../types/query.zig").LangItem;
const calls = @import("calls.zig");
const closure = @import("closure.zig");
const operator = @import("operator.zig");
const T = ty.Term;

pub const Refusal = struct { code: Code, left: T, right: T = .err };

/// The bound `pred` at `e` does not hold, because `failed` does not when that is a type. Null when no more is to be
/// said.
pub fn of(c: anytype, e: h.Expr, pred: T, failed: T) !?Refusal {
    if (try fixed(c, e, pred)) |own| return own;
    if (try operands(c, e, pred)) |own| return own;
    if (coercion(c, e, pred, failed)) |own| return own;
    if (failed != T.err) if (try callable(c, failed)) |own| return own;
    return callable(c, pred);
}

/// `Rc<T>` dereferences and `HashMap` indexes, though not to change what is there.
fn fixed(c: anytype, e: h.Expr, pred: T) !?Refusal {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
    if (operator.beneath(c, e) == null) return null;
    const goal = c.ts.get(try c.table.resolve(pred));
    if (goal != .is_trait) return null;
    const shared: Lang = for ([_][2]Lang{ .{ .deref_mut, .deref }, .{ .index_mut, .index } }) |pair| {
        if (operator.traitOf(c.q, pair[0]) == goal.is_trait.trait) break pair[1];
    } else return null;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var seen: @import("../../map.zig").Map(T, bool) = .empty;
    const mark = c.table.owed.items.len;
    defer c.table.owed.shrinkRetainingCapacity(mark);
    if (!try s.mayApply(try s.traitGoal(operator.traitOf(c.q, shared) orelse return null, goal.is_trait.args), &seen)) {
        return null;
    }
    return .{
        .code = if (assigned(c, e)) .fixed_assignment else .fixed_borrow,
        .left = c.ts.items(goal.is_trait.args)[0].term(),
    };
}

/// Whether an assignment writes to the place `e` or to a part of it. An operator with an impl borrows instead.
fn assigned(c: anytype, e: h.Expr) bool {
    for (c.b.exprs, c.resolution) |x, r| {
        var place: ?h.Expr = switch (x) {
            .assign => |a| a.lhs,
            .assign_op => |a| if (r == .item) null else a.lhs,
            else => null,
        };
        while (place) |p| : (place = operator.beneath(c, p)) if (p == e) return true;
    }
    return false;
}

/// The trait of the operator `e` has no impl for this left side, whatever the right one is. Another right side
/// could fit when there is one, so then only the bound failed.
fn operands(c: anytype, e: h.Expr, pred: T) !?Refusal {
    const goal = c.ts.get(try c.table.resolve(pred));
    if (goal != .is_trait) return null;
    const code: Code, const traits: [2]?Lang = switch (c.b.exprs[@backingInt(e)]) {
        .unary => |x| switch (x.op) {
            .neg => .{ .unary_operand, .{ .neg, null } },
            .not => .{ .unary_operand, .{ .not, null } },
            .deref => .{ .not_dereferencable, .{ .deref, .deref_mut } },
        },
        .index => .{ .not_indexable, .{ .index, .index_mut } },
        inline .binary, .assign_op => |x, tag| if (x.op == .and_ or x.op == .or_)
            return null
        else
            .{
                if (tag == .assign_op) .assigned_operand else .invalid_operand,
                .{ operator.of(x.op, tag == .assign_op).trait, null },
            },
        else => return null,
    };
    const tr = goal.is_trait.trait;
    for (traits) |l| {
        if (l != null and operator.traitOf(c.q, l.?) == tr) break;
    } else return null;
    const args = c.ts.items(goal.is_trait.args);
    const left = args[0].term();
    // The operator was chosen before its left side had a type, so only the bound on it failed.
    for (c.operators.items) |u| if (u.at == e and c.ts.tag(u.lhs.ty) == .infer) return null;
    if (args.len == 1) return .{ .code = code, .left = left };
    if (comptime @hasField(@TypeOf(c.q.*), "db")) {
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        // `map[k]` has its impl, which asks too much of `k`. Whether it can also be changed there is another question.
        const reads = operator.traitOf(c.q, traits[0].?) orelse tr;
        if (code == .not_indexable and try @import("associated.zig").headed(c, s.env, reads, left)) return null;
        const mark = c.table.owed.items.len;
        defer c.table.owed.shrinkRetainingCapacity(mark);
        var seen: @import("../../map.zig").Map(T, bool) = .empty;
        if (try s.mayApply(try operator.between(c, reads, left, try c.table.fresh(.ty, .general)), &seen)) return null;
    }
    return .{ .code = code, .left = left, .right = args[1].term() };
}

/// A value has another type when nothing can turn it into the one its place expects. When only a trait of the object
/// is missing, that is the error.
fn coercion(c: anytype, e: h.Expr, pred: T, failed: T) ?Refusal {
    // The function `e` names can have such a bound itself.
    if (c.ts.tag(c.table.shallow(c.expr_ty[@backingInt(e)])) == .fn_def) return null;
    for ([_]T{ pred, failed }) |t| {
        if (t != T.err) {
            const k = c.ts.get(t);
            if (k != .is_trait) return null;
            // An object loses traits and gains none.
            if (t == failed and c.ts.tag(c.table.shallow(c.ts.items(k.is_trait.args)[0].term())) == .dynamic) continue;
            if (k.is_trait.trait != c.q.lang(.coerce_unsized) and k.is_trait.trait != c.q.lang(.unsize)) return null;
        }
    }
    const args = c.ts.items(c.ts.field(pred, .is_trait, .args));
    return .{ .code = .mismatched_types, .left = args[0].term(), .right = args[1].term() };
}

/// `F: Fn(A)` for something that can be called, only not so.
fn callable(c: anytype, pred: T) !?Refusal {
    const goal = try c.table.resolve(pred);
    if (c.ts.tag(goal) != .is_trait) return null;
    const b = try closure.useBound(c, goal) orelse return null;
    const input = c.ts.get(b.input);
    if (input != .tuple or b.is_async) return null;
    var kind: ty.ClosureKind = .fn_;
    const sig = c.ts.get(switch (c.ts.get(b.self)) {
        .closure => |x| blk: {
            const own = c.table.closures.get(x.def) orelse return null;
            kind = own.kind;
            break :blk own.signature.sig;
        },
        .fn_def => |x| try calls.signature(c, x.def, x.args),
        .fn_ptr => |x| try fold.erase(c.ts, x.sig),
        else => return null,
    }).sig;
    if (sig.flags.is_unsafe) return null;
    const wanted = c.ts.items(input.tuple.elems);
    const taken = c.ts.items(sig.tys);
    const said: Refusal = .{ .code = .call_arity, .left = b.self, .right = goal };
    if (wanted.len + 1 != taken.len) return said;
    for (wanted, taken[0..wanted.len]) |want, has| {
        if (!try eq(&c.table, try plain(c, want.term()), try plain(c, has.term())))
            return .{ .code = .call_inputs, .left = has.term(), .right = want.term() };
    }
    return if (@backingInt(kind) > @backingInt(b.kind))
        .{ .code = .closure_kind, .left = b.self, .right = goal }
    else
        null;
}

fn plain(c: anytype, t: T) !T {
    return fold.erase(c.ts, try calls.normalized(c, t));
}

const fold = @import("../../types/fold.zig");

/// The goals that nothing decided. That a type has a size is asked of each, so it is the reason only when no other goal
/// waits.
pub fn undecided(c: anytype) !?struct { h.Expr, Refusal } {
    var first: ?struct { h.Expr, Refusal } = null;
    for (c.waits.slots.items) |slot| {
        const g = slot.goal;
        if (slot.state == .done or g.idle) continue;
        const code: Code = switch (c.ts.get(g.pred)) {
            .is_trait => |p| if (slot.settled)
                .endless_goal
            else if (p.trait == c.q.lang(.sized))
                .type_annotations_needed
            else if (chosenBySelf(c, g.at, p))
                .undecided_self
            else
                .undecided_bound,
            .each_field, .const_holds => .undecided_bound,
            .is_projection, .const_has_type => .undecided_projection,
            else => .type_annotations_needed,
        };
        if (code == .undecided_bound) {
            if (resultFirst(c, g.at)) |of_result| {
                return .{ g.at, .{ .code = .undecided_projection, .left = of_result } };
            }
        }
        if (code != .type_annotations_needed) return .{ g.at, .{ .code = code, .left = g.pred } };
        first = first orelse .{ g.at, .{ .code = code, .left = g.pred } };
    }
    return first;
}

/// What a method or an operator gives is asked for before its bounds: `n % x.into()` does not know `<u32 as
/// Rem<_>>::Output`.
fn resultFirst(c: anytype, e: h.Expr) ?T {
    switch (c.b.exprs[@backingInt(e)]) {
        .method, .unary, .binary, .index => {},
        else => return null,
    }
    for (c.waits.slots.items) |slot| {
        if (slot.state != .done and
            !slot.goal.idle and
            slot.goal.at == e and
            c.ts.tag(slot.goal.pred) == .is_projection)
        {
            return slot.goal.pred;
        }
    }
    return null;
}

/// `Default::default()`: only the type that the trait is for says which function this is.
fn chosenBySelf(c: anytype, e: h.Expr, p: @FieldType(ty.Kind, "is_trait")) bool {
    const x = c.b.exprs[@backingInt(e)];
    if (x != .path or x.path.base != .res) return false;
    const r = c.resolution[@backingInt(e)];
    if (r != .item or c.q.parent(r.item.def) != p.trait) return false;
    return c.ts.tag(c.table.shallow(c.ts.items(p.args)[0].term())) == .infer;
}
