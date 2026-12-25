//! The rows that callback parameters set for what is passed.
const std = @import("std");
const effect = @import("../../effect.zig");
const ty = @import("../../types/ty.zig");
const Queue = @import("../mod.zig").Queue;
const T = ty.Term;

/// A row on the parameter limits the argument even when this instance never calls it.
pub fn check(queue: *Queue) !void {
    const q = queue.q;
    for (queue.jobs.items) |job| {
        const f = queue.ts.get(job.key).fn_def;
        if (f.args == T.no_args or f.def.isMade()) continue;
        if (q.kind(f.def) != .fn_ and q.kind(f.def) != .assoc_fn) continue;
        const node = q.node(f.def);
        if (node != .item_fn or !node.item_fn.flags.callback_limit) continue;
        queue.out.at = f.def;
        const g = try q.generics(f.def);
        const args = queue.ts.items(f.args);
        for (g.own, g.start..) |param, i| {
            if (!param.synthetic or param.sort != .ty) continue;
            const bound = q.node(param.def).ty_impl;
            if (bound.callback == .none) continue;
            const range = bound.effects;
            var allowed: effect.Row = if (range.start == range.end)
                effect.all
            else
                try @import("../../items/effects.zig").written(q, param.def, range);
            if (q.source(param.def).tree.as(.ty_fn, bound.callback).flags.pure) allowed = 0;
            if (allowed == effect.all) continue;
            if (i >= args.len) return error.GapOpenInstance;
            const forbidden = (try callbackRow(queue, args[i].term())) & ~allowed;
            if (forbidden == 0) continue;
            const bit: effect.Effect = @fromBackingInt(@intCast(@ctz(forbidden)));
            queue.out.fault = try std.fmt.allocPrint(queue.a, "Forbidden effect {s} in callback to {s}", .{
                effect.word(bit),
                q.text(q.name(f.def)),
            });
            return error.EffectViolation;
        }
    }
}

fn callbackRow(queue: *Queue, given: T) !effect.Row {
    const ts = queue.ts;
    var arg = ts.get(given);
    while (arg == .ref) arg = ts.get(arg.ref.ty);
    if (arg == .fn_ptr and ts.get(arg.fn_ptr.sig).sig.flags.pure) return 0;
    if (arg != .closure and arg != .fn_def) return effect.all;
    const key = if (arg == .closure)
        try ts.make(.{ .fn_def = .{ .def = arg.closure.def, .args = arg.closure.args } })
    else
        try ts.make(arg);
    if (queue.ids.get(key)) |target| {
        if (target.symbol() == null) return queue.out.effects[target.id];
    }
    const item = ts.get(key).fn_def;
    return @import("reach.zig").instanceRow(queue, item.def, item.args);
}
