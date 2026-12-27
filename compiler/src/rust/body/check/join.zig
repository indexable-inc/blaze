//! The type that the arms of a `match`, the branches of an `if` or the elements of an array share when nothing expects
//! one. Order matters: the next value converts to the type so far, else everything so far converts to the next value's
//! type.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const relate = @import("../../types/relate.zig");
const eq = relate.eq;
const solver = @import("../../types/solve/root.zig");
const calls = @import("calls.zig");
const ops = @import("ops.zig");
const operator = @import("operator.zig");
const T = ty.Term;
const E = @import("../hir.zig").Expr;
const query = @import("../../types/query.zig");

pub const Join = struct {
    ty: T = .never,
    /// Some value so far is converted by more than a reborrow. Such a value cannot
    /// convert again: rustc has no program for `&A, &B, &C` where each derefs to the next.
    converted: bool = false,

    pub fn add(j: *Join, c: anytype, e: E, value: T) !void {
        if (value == j.ty or value == T.never or j.ty == T.err) return;
        errdefer j.ty = .err;
        // Reported already, and so is what does not fit with it.
        if (value == T.err) {
            j.ty = .err;
            return;
        }
        if (j.ty == T.never) {
            j.ty = value;
            return;
        }
        const have = try ops.outer(c, j.ty);
        const next = try ops.outer(c, value);
        if (try functions(c, have, next)) |both| {
            j.converted = j.converted or both != have;
            j.ty = both;
            return;
        }
        if (try fits(c, e, next, have)) |step| {
            j.converted = j.converted or step == .converts;
            return;
        }
        if (!j.converted) {
            if (try fits(c, e, have, next)) |step| {
                j.converted = step == .converts;
                j.ty = next;
                return;
            }
        }
        return c.report(end(c, e), .mismatched_types, next, have);
    }
};

/// As in rustc, a block that does not fit is wrong where it ends.
fn end(c: anytype, e: E) @import("../hir.zig").Origin {
    const whole = c.b.expr_origins[@backingInt(e)];
    if (c.b.exprs[@backingInt(e)] != .block) return whole;
    const x = c.b.exprs[@backingInt(e)].block;
    if (x.tail.unwrap()) |tail| return c.b.expr_origins[@backingInt(tail)];
    const stmts = c.b.list(x.stmts);
    return if (stmts.len == 0) whole else switch (stmts[stmts.len - 1]) {
        .expr => |s| c.b.expr_origins[@backingInt(s.value)],
        .let => |l| c.b.pat_origins[@backingInt(l.pat)],
        .item => whole,
    };
}

const Step = enum { reborrows, converts };

/// How a value of `from` becomes one of `to`. `ops.coerce` records the steps once the shared type is known.
fn fits(c: anytype, e: E, from: T, to: T) !?Step {
    const x = c.ts.get(from);
    const y = c.ts.get(to);
    // A coercion to a type that something else gives may choose lifetimes. Here neither type is given.
    if (x == .fn_ptr and y == .fn_ptr) {
        if (try relate.identical(&c.table, x, y)) return .reborrows;
    } else if (try eq(&c.table, from, to)) return .reborrows;
    switch (x) {
        .ref => |r| switch (y) {
            .ref => |s| {
                if (s.mutability == .mut and r.mutability != .mut) return null;
                if (try eq(&c.table, r.ty, s.ty)) return .reborrows;
                return if (try unsizes(c, r.ty, s.ty) or try operator.reaches(c, e, from, to)) .converts else null;
            },
            .ptr => |s| {
                if (s.mutability == .mut and r.mutability != .mut) return null;
                return if (try eq(&c.table, r.ty, s.ty) or try unsizes(c, r.ty, s.ty)) .converts else null;
            },
            else => return null,
        },
        .ptr => |r| {
            if (y != .ptr or y.ptr.mutability == .mut and r.mutability != .mut) return null;
            return if (try eq(&c.table, r.ty, y.ptr.ty) or try unsizes(c, r.ty, y.ptr.ty)) .converts else null;
        },
        .fn_def, .fn_ptr, .closure => {
            if (y != .fn_ptr) return null;
            const actual = try pointer(c, from) orelse return null;
            for ([_]T{ actual, try relaxed(c, actual, to) }) |t| {
                if (if (x == .closure) try eq(&c.table, t, to) else try relate.identical(&c.table, c.ts.get(t), y)) {
                    return .converts;
                }
            }
            return null;
        },
        .adt => |r| {
            if (y != .adt or r.def != y.adt.def) return null;
            // `Box<Empty<?T>>` is a `Box<dyn Iterator<Item = u8>>`, which says what `?T` is.
            return switch (try proof(c, .coerce_unsized, from, to)) {
                .yes => .converts,
                .ambiguous => for (c.ts.items(r.args), c.ts.items(y.adt.args)) |have, want| {
                    if (have.sort != .ty) continue;
                    const v = c.ts.get(c.table.shallow(have.term()));
                    if (v == .infer or c.ts.tag(c.table.shallow(want.term())) == .infer) break null;
                } else .converts,
                else => null,
            };
        },
        else => return null,
    }
}

fn unsizes(c: anytype, source: T, target: T) !bool {
    const from = try calls.known(c, source);
    const to = try calls.known(c, target);
    const x = c.ts.get(from);
    const y = c.ts.get(to);
    if (x == .infer and x.infer.kind == .general or y == .infer) return false;
    if (x == .array and y == .slice) return eq(&c.table, x.array.elem, y.slice.elem);
    // A sized value commits to the trait object; the bound it owes is checked later.
    if (y == .dynamic and x != .dynamic and x != .param) return x != .slice and from != T.prim(.str);
    if (y == .dynamic or x == .param or (x == .adt and y == .adt and x.adt.def == y.adt.def)) {
        return proves(c, .unsize, from, to);
    }
    return false;
}

pub fn proves(c: anytype, comptime item: query.LangItem, from: T, to: T) !bool {
    return try proof(c, item, from, to) == .yes;
}

pub fn refutes(c: anytype, comptime item: query.LangItem, from: T, to: T) !bool {
    return try proof(c, item, from, to) == .no;
}

fn proof(c: anytype, comptime item: query.LangItem, from: T, to: T) !@FieldType(solver.Result, "status") {
    const tr = c.q.lang(item) orelse return .no;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    const snap = c.table.snapshot();
    // `ops.coerce` states this goal again where the value is written.
    defer c.table.rollback(snap);
    return (try s.prove(try s.traitGoal(tr, try c.ts.list(&.{ .of(.ty, from), .of(.ty, to) })))).status;
}

/// Two different functions share a pointer type at once, an unsafe one if either is unsafe.
fn functions(c: anytype, a: T, b: T) !?T {
    for ([_]T{ a, b }) |v| switch (c.ts.tag(v)) {
        .fn_def, .closure => {},
        else => return null,
    };
    if (try eq(&c.table, a, b)) return a;
    const first = try pointer(c, a) orelse return null;
    const second = try pointer(c, b) orelse return null;
    if (try serves(c, first, second)) return first;
    const wide = try relaxed(c, first, second);
    return if (try serves(c, wide, try relaxed(c, second, first))) wide else null;
}

/// Whether two fn pointers are one type up to lifetimes. Flow asks whether the binders allow it.
fn serves(c: anytype, a: T, b: T) !bool {
    return eq(&c.table, try fold.erase(c.ts, c.ts.get(a).fn_ptr.sig), try fold.erase(c.ts, c.ts.get(b).fn_ptr.sig));
}

/// The pointer to a function or to a closure that captures nothing.
fn pointer(c: anytype, v: T) !?T {
    switch (c.ts.get(v)) {
        .fn_ptr => return v,
        // The length in `fn([u8; size_of::<u32>()])` is not a number yet.
        .fn_def => |f| return if (!calls.addressed(c.q, f.def))
            null
        else
            try calls.normalized(c, try calls.pointer(c, f.def, f.args)),
        .closure => |f| {
            const s = try c.lambda.get(f.def);
            if (s.captures.len != 0 or c.lambda.mentioned.contains(f.def)) return null;
            // The closure's own signature has its lifetimes erased, and a pointer says which are any.
            var sig = c.ts.get(s.signature.sig).sig;
            if (s.signature.bound != T.no_args) sig.tys = s.signature.bound;
            return try c.ts.make(.{ .fn_ptr = .{
                .regions = s.signature.regions,
                .sig = try c.ts.make(.{ .sig = sig }),
            } });
        },
        else => return null,
    }
}

fn relaxed(c: anytype, v: T, other: T) !T {
    var f = c.ts.get(v).fn_ptr;
    var sig = c.ts.get(f.sig).sig;
    const flags = c.ts.field(c.ts.field(other, .fn_ptr, .sig), .sig, .flags);
    sig.flags.is_unsafe = sig.flags.is_unsafe or flags.is_unsafe;
    sig.flags.pure = sig.flags.pure and flags.pure;
    f.sig = try c.ts.make(.{ .sig = sig });
    return c.ts.make(.{ .fn_ptr = f });
}
