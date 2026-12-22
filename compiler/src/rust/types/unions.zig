const std = @import("std");
const ty = @import("ty.zig");
const ids = @import("../ids.zig");
const Arg = ty.Arg;

// The library supplies tuple representations through arity twelve.
pub const capacity = 12;

pub fn members(ts: ty.Types, def: ids.Def, t: ty.Term) ?[]const Arg {
    const k = ts.get(t);
    return if (k == .adt and k.adt.def == def) set(ts, t) else null;
}

/// The members of a type already known to be a union.
pub fn set(ts: ty.Types, t: ty.Term) ?[]const Arg {
    const args = ts.items(ts.field(t, .adt, .args));
    if (args.len != 1 or args[0].sort != .ty) return null;
    const tuple = ts.get(args[0].term());
    if (tuple != .tuple) return null;
    const elems = ts.items(tuple.tuple.elems);
    return if (elems.len >= 2 and elems.len <= capacity) elems else null;
}

fn tupleOf(ts: ty.Types, args: []const Arg) !ty.Term {
    return ts.make(.{ .tuple = .{ .elems = try ts.list(args) } });
}

// `args` is in canonical order and has no duplicate.
pub fn of(ts: ty.Types, def: ids.Def, args: []const Arg) !ty.Term {
    if (args.len == 0) return .never;
    if (args.len == 1) return args[0].term();
    const tuple = try tupleOf(ts, args);
    return ts.make(.{ .adt = .{ .def = def, .args = try ts.list(&.{.of(.ty, tuple)}) } });
}

// Inject indexes a variant by nesting the unit type in one-tuples.
pub fn injection(ts: ty.Types, def: ids.Def, dst: ty.Term, src: ty.Term) !?ty.Term {
    const to = members(ts, def, dst) orelse return null;
    const one = [_]Arg{.of(.ty, src)};
    const from = members(ts, def, src) orelse &one;
    if (from.len >= to.len) return null;
    var paths: [capacity]Arg = undefined;
    for (from, 0..) |member, i| {
        var path: ty.Term = .unit;
        for (to) |target| {
            if (target == member) break;
            path = try tupleOf(ts, &.{.of(.ty, path)});
        } else return null;
        paths[i] = .of(.ty, path);
    }
    return if (from.len == 1) paths[0].term() else try tupleOf(ts, paths[0..from.len]);
}

/// The member of `t` whose constructors belong to `owner`.
pub fn memberOf(ts: ty.Types, t: ty.Term, owner: ids.Def) ?ty.Term {
    for (set(ts, t) orelse return null) |arg| {
        const k = ts.get(arg.term());
        if (k == .adt and k.adt.def == owner) return arg.term();
    }
    return null;
}

pub const Selected = struct { index: u32, count: u32 };

/// The union a pattern looks inside.
pub fn projected(ts: ty.Types, chain: []const ty.Term) ?ty.Term {
    if (chain.len == 0) return null;
    const last = chain[chain.len - 1];
    return if (ts.tag(last) == .adt) last else null;
}

pub fn position(ts: ty.Types, on: ty.Term, held: ty.Term) ?Selected {
    const all = set(ts, on) orelse return null;
    for (all, 0..) |arg, i| if (arg.term() == held) return .{ .index = @intCast(i), .count = @intCast(all.len) };
    return null;
}
