//! When a constant in a type has a value. The value always comes from the
//! evaluator that code generation uses, over the checked body.
const ty = @import("../ty.zig");
const fold = @import("../fold.zig");
const Def = @import("../../ids.zig").Def;
const Error = @import("../query.zig").Error;
const cache = @import("../cache.zig");
const Answer = @import("../query.zig").Answer;

/// Null while the value depends on a parameter or an inference variable.
pub fn value(q: anytype, term: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "typeOf") or !@hasField(@TypeOf(q.*), "db")) return null;
    const above = q.db.above orelse return null;
    const v = ts.get(term).ct_unevaluated;
    const parent = q.parent(v.def);
    const chosen = q.kind(v.def) == .assoc_const and parent != null and q.kind(parent.?) == .trait;
    // Most constants need none of the arguments in scope. One answer then
    // serves every use, also where the arguments are still open.
    if (!chosen) if (try settle(q, v.def, try written(q, v.def))) |t| return t;
    if (v.args == ty.Term.no_args) return null;
    const args = try fold.erase(ts, v.args);
    const f = ts.flags(args);
    if (f.has_infer or f.has_param or f.has_placeholder or f.has_err) return null;
    return settle(q, v.def, try above.constant(q, v.def, args));
}

/// Of a trait's constant that the impl for `args` leaves to the trait. Null when its value depends on a parameter.
pub fn own(q: anytype, d: Def, args: ty.List) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "typeOf") or !@hasField(@TypeOf(q.*), "db")) return null;
    const above = q.db.above orelse return null;
    // The trait's text alone knows nothing of `Self`; the type can have an impl for what it asks.
    return try settle(q, d, try written(q, d)) orelse settle(q, d, try above.constant(q, d, args));
}

fn settle(q: anytype, d: Def, answer: Answer) Error!?ty.Term {
    return switch (answer) {
        .value => |t| t,
        .open => null,
        .cycle => error.Cycle,
        .fault => |f| q.repeat(d, f),
    };
}

/// The value of a constant that has no argument of its own to wait for.
pub fn written(q: anytype, d: Def) Error!Answer {
    if (q.stack.items.len >= 96) return q.gap(d, "constant definition depth");
    return (try cache.ask(q, d, .scalar, compute)).*;
}

fn compute(q: anytype, d: Def) Error!Answer {
    const args = fold.erase(q.types, try q.identity(d)) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else q.failed(d, err);
    const answer = try q.db.above.?.constant(q, d, args);
    return if (answer == .cycle) error.Cycle else answer;
}
