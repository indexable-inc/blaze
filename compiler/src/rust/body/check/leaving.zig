//! The errors that leave a body, for a function that returns `Result<T, _>`: see `items/error_set.zig`.
//!
//! The body is checked with the place of the errors open. Each value that is returned gets a variable of its own there, so
//! that no two of them have to agree, and a `?` gives the errors of what it is applied to. A closure returns to
//! itself, so what leaves one is not among them. Nothing else comes of this check: once the set is known, the body is
//! checked against it as if it had been written, and that decides whether the set is right.
const std = @import("std");
const h = @import("../hir.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const calls = @import("calls.zig");
const error_set = @import("../../items/error_set.zig");
const T = ty.Term;
const E = h.Expr;

pub const Leaving = struct {
    /// What the body returns, with a variable in the place of the errors that nothing ever binds.
    output: T = .err,
    /// The types of errors, and those of residuals that hold one.
    found: std.ArrayList(struct { at: E, ty: T, residual: bool }) = .empty,

    /// Opens the place of the errors in `t`.
    pub fn open(l: *Leaving, c: anytype, t: T) !T {
        l.output = try error_set.filled(c.ts, t, try c.fresh(.general));
        return l.output;
    }

    /// Whether `e` is a value that is returned, not one whose parts are.
    pub fn takes(l: *const Leaving, c: anytype, e: E, expected: ?T) bool {
        if (l.output == T.err or expected == null or expected.? != l.output) return false;
        return switch (c.b.exprs[@backingInt(e)]) {
            .block, .if_, .match, .loop => false,
            else => true,
        };
    }

    pub fn value(l: *Leaving, c: anytype, e: E) anyerror!T {
        if (converted(c, e)) |residual| {
            try l.found.append(c.a, .{ .at = e, .ty = try c.expr(residual, null), .residual = true });
            return l.output;
        }
        const errors = try c.fresh(.general);
        try l.found.append(c.a, .{ .at = e, .ty = errors, .residual = false });
        const got = try c.expr(e, try error_set.filled(c.ts, l.output, errors));
        return if (got == T.err) got else l.output;
    }

    /// What `?` hands to `FromResidual`.
    fn converted(c: anytype, e: E) ?E {
        var node = c.b.exprs[@backingInt(e)];
        // The optional trace hook wraps the conversion at the same syntax
        // node. A written call around a question mark has its own origin.
        if (node == .call and node.call.args.len == 2) {
            const first = c.b.list(node.call.args)[0];
            const outer = c.b.expr_origins[@backingInt(e)].place;
            const inner = c.b.expr_origins[@backingInt(first)].place;
            if (outer.buffer != inner.buffer or outer.node != inner.node) return null;
            node = c.b.exprs[@backingInt(first)];
        }
        if (node != .call or node.call.args.len != 1) return null;
        const callee = c.b.exprs[@backingInt(node.call.callee)];
        if (callee != .path or callee.path.base != .lang or callee.path.base.lang != .from_residual) return null;
        return c.b.list(node.call.args)[0];
    }

    /// Each type once, in the order of the source, with `'static` for the lifetimes that a body does not know: its
    /// check against the signature says whether they last that long.
    pub fn types(l: *const Leaving, c: anytype) ![]const ty.Ty {
        var out: std.array_hash_map.Auto(ty.Ty, void) = .empty;
        for (l.found.items) |x| {
            const v = try c.table.resolve(x.ty);
            const errors = if (x.residual) errorOf(c, v) orelse continue else v;
            if (c.ts.tag(errors) == .infer) {
                if (!try asked(c, errors)) continue;
                return c.fault(x.at, .type_annotations_needed, errors, .err);
            }
            if (errors.isLocal()) return c.fault(x.at, .type_annotations_needed, errors, .err);
            if (c.ts.flags(errors).has_err) return error.UnwrittenBodyType;
            if (errors == T.never) continue;
            const walk: Lasting = .{ .ts = c.ts };
            try out.put(c.a, try walk.visit(try fold.erase(c.ts, errors)), {});
        }
        return out.keys();
    }

    /// Of `Result<!, E>`. The residual of another type is no error of this function: `?` on it is judged later.
    fn errorOf(c: anytype, residual: T) ?T {
        const k = c.ts.get(residual);
        if (k != .adt or k.adt.def != error_set.result(c.q)) return null;
        return c.ts.items(k.adt.args)[1].term();
    }

    /// Whether more than its size is asked of an error that nothing names. `Ok(1)` says nothing of one, and
    /// `Err(x.into())` does not say enough.
    fn asked(c: anytype, v: T) !bool {
        var it = c.waits.on(c.table.root(v) orelse return false);
        while (it.next()) |goal| {
            const p = c.ts.get(goal.pred);
            if (p != .is_trait or p.is_trait.trait != c.q.lang(.sized)) return true;
        }
        return false;
    }
};

const Lasting = struct {
    ts: ty.Types,
    pub fn visit(w: *const Lasting, t: T) (ty.Error)!T {
        if (t == T.re_erased) return .re_static;
        if (!w.ts.flags(t).has_hidden) return t;
        return fold.mapChildren(w.ts, t, w);
    }
};
