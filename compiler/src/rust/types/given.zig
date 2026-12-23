//! The bounds that hold in the body of a definition.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("ty.zig");
const fold = @import("fold.zig");

/// What a body in `owner` may take as given. `copies` gets the type parameters that are `Copy`.
pub fn of(a: std.mem.Allocator, ts: ty.Types, q: anytype, owner: ids.Def, copies: ?*std.ArrayList(ty.Term)) !ty.List {
    const copy = q.lang(.copy) orelse return .no_args;
    var preds: std.ArrayList(ty.Arg) = .empty;
    var d = owner;
    for (0..64) |_| {
        for (try q.predicates(d)) |pred| {
            try preds.append(a, .of(.ty, try @import("outlives.zig").eraseBound(ts, pred)));
            const k = ts.get(pred);
            if (k != .is_trait) continue;
            const bound = k.is_trait;
            if (bound.trait != copy or bound.polarity != .positive or bound.regions != 0) continue;
            const args = ts.items(bound.args);
            if (args.len != 1 or args[0].sort != .ty) return error.GapCopyPredicate;
            const subject = args[0].term();
            if (ts.tag(subject) == .param) if (copies) |to| try to.append(a, subject);
        }
        d = q.parent(d) orelse break;
        switch (q.kind(d)) {
            // The bound on Self in a default body is implicit.
            .trait => try preds.append(a, .of(.ty, try ts.make(.{ .is_trait = .{ .regions = 0, .trait = d, .args = try fold.erase(ts, try q.identity(d)), .polarity = .positive, .constness = .not } }))),
            .impl, .assoc_fn, .fn_, .assoc_const => {},
            else => break,
        }
    } else return error.GapCopyPredicateDepth;
    return ts.list(preds.items);
}
