//! `T ! _` or `Result<T, _>` as what a function returns: the body says the errors.
//!
//! `Worker.outline` is the signature with `!` in the place of the errors, so it needs no body, and `Worker.errorSet` is
//! what `errors` in `body/stored.zig` finds in the body. The signature is the one filled with the other, as if the set
//! had been written there, and the body is checked against that. The set is an answer of its own, so an edit of the
//! body that leaves the set as it was does not reach who calls the function.
const ty = @import("../types/ty.zig");
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const query = @import("../types/query.zig");
const Def = ids.Def;
const Error = query.Error;

/// The error argument of the return type, including a written set. `path` names the type, which `T ! E` does not.
pub fn argument(q: anytype, d: Def) ?struct { path: tree.Index, arg: tree.Index } {
    const n = q.node(d);
    if (n != .item_fn) return null;
    const src = q.source(d);
    const tr = &src.tree;
    const f = n.item_fn;
    if (tr.fails(f.ret)) |x| return .{ .path = .none, .arg = x.err };
    var ret = f.ret;
    while (ret != .none and tr.tag(ret) == .ty_paren) ret = tr.as(.ty_paren, ret).ty;
    if (ret == .none or tr.tag(ret) != .ty_path) return null;
    const path = tr.as(.ty_path, ret).path;
    const whole = tr.as(.path, path);
    if (whole.qself != .none or whole.segments.len == 0) return null;
    const segments = tr.list(whole.segments);
    const given = tr.as(.segment, segments[segments.len - 1]).args;
    if (given == .none or tr.tag(given) != .angle_args) return null;
    const args = tr.list(tr.as(.angle_args, given).args);
    if (args.len != 2) return null;
    return .{ .path = path, .arg = args[1] };
}

/// The `_`, where the function `d` leaves its errors to its body.
pub fn hole(q: anytype, d: Def) Error!?tree.Index {
    const info = argument(q, d) orelse return null;
    const arg = info.arg;
    const path = info.path;
    const src = q.source(d);
    const tr = &src.tree;
    if (tr.tag(arg) != .ty_infer) return null;
    const f = q.node(d).item_fn;
    if (!src.tokens.editionAt(@backingInt(tr.token(arg))).isBlaze()) return null;
    if (path != .none) {
        const named = q.path(d, path) orelse return null;
        if (named.unresolved != 0 or named.res != .def or named.res.def != result(q) orelse return null) return null;
    }
    const owner = q.parent(d);
    if (f.body == .none or owner != null and q.kind(owner.?) == .foreign_mod)
        return q.failAt(
            d,
            arg,
            "E0121 this function has no body here that says its errors: write them in place of `_`",
        );
    if (@import("lower.zig").ofTrait(q, d))
        return q.failAt(
            d,
            arg,
            "E0121 who calls a trait's method does not know which body runs: write its errors in place of `_`",
        );
    return arg;
}

/// The enum whose variants are `Ok` and `Err`.
pub fn result(q: anytype) ?Def {
    return holder(q, .Err);
}

/// The enum whose variants are `Some` and `None`.
pub fn option(q: anytype) ?Def {
    return holder(q, .Some);
}

fn holder(q: anytype, comptime item: query.LangItem) ?Def {
    const variant = q.lang(item) orelse return null;
    return if (q.kind(variant) == .variant) q.parent(variant) else if (q.parent(variant)) |v| q.parent(v) else null;
}

/// The `Result` type `t` with `errors` for its errors.
pub fn filled(ts: ty.Types, t: ty.Ty, errors: ty.Ty) !ty.Ty {
    const k = ts.get(t).adt;
    const args = ts.items(k.args);
    std.debug.assert(args.len == 2);
    return ts.make(.{ .adt = .{ .def = k.def, .args = try ts.list(&.{ args[0], .of(.ty, errors) }) } });
}

pub fn errorSet(q: anytype, d: Def) Error!ty.Ty {
    const above = q.db.above orelse return q.fail(d, "body source unavailable");
    return above.errors(q, d);
}

/// The question about `d` met itself: the first of the functions on the way is told so, whoever asked first.
pub fn endless(q: anytype, d: Def) Error {
    const path = if (q.why) |f| f.path else return error.Cycle;
    var first: ?Def = null;
    var asks = false;
    for (path) |step| {
        if (step.topic == .errorSet) {
            asks = asks or step.def == d;
            if (first == null or step.def.raw() < first.?.raw()) first = step.def;
        }
    }
    if (!asks) return error.Cycle;
    var text: std.Io.Writer.Allocating = .init(q.a);
    defer text.deinit();
    say(&text.writer, q, path, first.?) catch return error.OutOfMemory;
    return q.failAt(first.?, try hole(q, first.?) orelse .none, text.written());
}

/// Whether `f` is a cycle that `endless` reports in words of its own. A question on the way keeps it as it was met.
pub fn told(f: @import("../types/cache.zig").Fault) bool {
    return for (f.path) |step| {
        if (step.topic == .errorSet) break true;
    } else false;
}

fn say(w: *std.Io.Writer, q: anytype, path: anytype, first: Def) !void {
    try w.print("E0391 the errors of `{s}` depend on themselves", .{q.text(q.name(first))});
    // The path ends where it began.
    const steps = path[0 .. path.len - 1];
    const start = for (steps, 0..) |step, i| {
        if (step.def == first and step.topic == .errorSet) break i;
    } else 0;
    var others: usize = 0;
    for (1..steps.len) |i| {
        const step = steps[(start + i) % steps.len];
        if (step.topic != .errorSet or step.def == first) continue;
        try w.print("{s} `{s}`", .{ if (others == 0) " through" else " and", q.text(q.name(step.def)) });
        others += 1;
    }
    try w.writeAll(": write them in place of `_`");
}
