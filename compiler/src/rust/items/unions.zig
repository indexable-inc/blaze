//! A written `A | B`: its members in canonical order.
const ty = @import("../types/ty.zig");
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const unions = @import("../types/unions.zig");
const Error = @import("../types/query.zig").Error;
const Context = @import("context.zig").Context;
const Arg = ty.Arg;

// Insertion order in a concurrent type interner cannot determine variant tags.
fn order(ts: ty.Types, t: ty.Term) ?u64 {
    return switch (ts.get(t)) {
        .prim => |p| @backingInt(p),
        .arbitrary_int => |v| (@as(u64, 1) << 32) | @as(u32, @bitCast(v.value)),
        .adt => |a| if (a.args == ty.Term.no_args) (@as(u64, 2) << 32) | a.def.raw() else null,
        .tuple => if (t == ty.Term.unit) @as(u64, 3) << 32 else null,
        else => null,
    };
}

pub fn lower(q: anytype, d: ids.Def, c: *Context, elems: tree.List) Error!ty.Term {
    const list = q.source(d).tree.list(elems);
    const types = try q.a.alloc(ty.Ty, list.len);
    defer q.a.free(types);
    for (list, types) |child, *t| t.* = try @import("lower.zig").lower(q, d, c, child);
    return merged(q, d, types);
}

/// The one type of all unions that have the members of `types`.
pub fn merged(q: anytype, d: ids.Def, types: []const ty.Ty) Error!ty.Term {
    const ts = q.types;
    const def = q.lang(.error_union) orelse return q.fail(d, "missing lang error_union");
    var sorted: [unions.capacity]Arg = undefined;
    var keys: [unions.capacity]u64 = undefined;
    var n: usize = 0;
    for (types) |t| {
        if (!ground(ts, t)) return q.gap(d, "non-ground error union member");
        const one = [_]Arg{.of(.ty, t)};
        for (unions.members(ts, def, t) orelse &one) |arg| {
            if (arg.term() == ty.Term.never) continue;
            const key = order(ts, arg.term()) orelse return q.gap(d, "unsupported error union member shape");
            var i: usize = 0;
            while (i < n and keys[i] < key) i += 1;
            if (i < n and sorted[i].id == arg.id) continue;
            if (n == unions.capacity) return q.fail(d, "error union exceeds twelve unions.members");
            std.mem.copyBackwards(Arg, sorted[i + 1 .. n + 1], sorted[i..n]);
            std.mem.copyBackwards(u64, keys[i + 1 .. n + 1], keys[i..n]);
            keys[i] = key;
            sorted[i] = arg;
            n += 1;
        }
    }
    return unions.of(ts, def, sorted[0..n]);
}

/// Whether `t` says all of a member: no parameter, lifetime or alias is left in it.
fn ground(ts: ty.Types, t: ty.Ty) bool {
    const flags = ts.flags(t);
    return !(flags.has_param or flags.has_infer or flags.has_alias or flags.has_region or flags.has_unevaluated);
}
