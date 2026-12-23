//! Which impls another crate may add, by the orphan rules.
const ids = @import("../../ids.zig");
const query = @import("../query.zig");
const ty = @import("../ty.zig");

pub const Coverage = enum { local, uncovered, foreign };

/// `t` is resolved. An inference variable stands for any type a downstream
/// crate could write, like a parameter of the impl. A projection without a value counts as `alias`.
pub fn coverage(q: anytype, ts: ty.Types, home: ids.Crate, t: ty.Term, alias: Coverage, depth: u32) anyerror!Coverage {
    if (depth == ty.nesting_limit) return error.FoldOverflow;
    return switch (ts.get(t)) {
        .param => .uncovered,
        .infer => |v| if (v.kind == .general) .uncovered else .foreign,
        .ref => |r| coverage(q, ts, home, r.ty, alias, depth + 1),
        .adt => |a| {
            if (a.def.owner() == home) return .local;
            if ((try q.adt(a.def)).flags.fundamental) {
                for (ts.items(a.args)) |arg| {
                    if (arg.sort != .ty) continue;
                    const found = try coverage(q, ts, home, arg.term(), alias, depth + 1);
                    if (found != .foreign) return found;
                }
            }
            return .foreign;
        },
        .foreign => |f| if (f.def.owner() == home) .local else .foreign,
        .dynamic => if (query.SelfKey.of(ts, t).dynamic) |tr|
            (if (tr.owner() == home) Coverage.local else Coverage.foreign)
        else
            .foreign,
        .alias => alias,
        inline .pattern, .via => |p| coverage(q, ts, home, p.ty, alias, depth + 1),
        else => .foreign,
    };
}

/// Whether an impl that is missing now stays missing: neither an upstream nor
/// a downstream crate may add it. `args` are resolved.
pub fn knowable(q: anytype, ts: ty.Types, home: ids.Crate, tr: ids.Def, args: ty.List) anyerror!bool {
    const flags = (try q.trait(tr)).flags;
    if (flags.deny_explicit_impl) return true;
    var local = tr.owner() == home or flags.fundamental;
    for (ts.items(args)) |arg| {
        if (arg.sort != .ty) continue;
        switch (try coverage(q, ts, home, arg.term(), .uncovered, 0)) {
            .local => local = true,
            .uncovered => return false,
            .foreign => {},
        }
    }
    return local;
}
