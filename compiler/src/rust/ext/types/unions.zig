const std = @import("std");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const Error = @import("../../items/query.zig").Error;
const Context = @import("../../items/context.zig").Context;
const Arg = ty.Arg;

// The library supplies tuple representations through arity twelve.
const capacity = 12;

fn members(ts: ty.Types, def: ids.Def, t: ty.Term) ?[]const Arg {
    const k = ts.get(t);
    if (k != .adt or k.adt.def != def) return null;
    const args = ts.items(k.adt.args);
    if (args.len != 1 or args[0].sort != .ty) return null;
    const tuple = ts.get(args[0].term());
    if (tuple != .tuple) return null;
    const elems = ts.items(tuple.tuple.elems);
    return if (elems.len >= 2 and elems.len <= capacity) elems else null;
}

fn tupleOf(ts: ty.Types, args: []const Arg) !ty.Term {
    return ts.make(.{ .tuple = .{ .elems = try ts.list(args) } });
}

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
    const ts = q.types;
    const def = q.lang(.error_union) orelse return q.fail(d, "missing lang error_union");
    var set: [capacity]Arg = undefined;
    var keys: [capacity]u64 = undefined;
    var n: usize = 0;
    for (q.source(d).tree.list(elems)) |child| {
        const t = try @import("../../items/lower.zig").lower(q, d, c, child);
        const flags = ts.flags(t);
        if (flags.has_param or flags.has_infer or flags.has_alias or flags.has_region or flags.has_unevaluated)
            return q.fail(d, "non-ground error union member");
        const one = [_]Arg{.of(.ty, t)};
        for (members(ts, def, t) orelse &one) |arg| {
            if (arg.term() == ty.Term.never) continue;
            const key = order(ts, arg.term()) orelse return q.fail(d, "unsupported error union member shape");
            var i: usize = 0;
            while (i < n and keys[i] < key) i += 1;
            if (i < n and set[i].id == arg.id) continue;
            if (n == capacity) return q.fail(d, "error union exceeds twelve members");
            std.mem.copyBackwards(Arg, set[i + 1 .. n + 1], set[i..n]);
            std.mem.copyBackwards(u64, keys[i + 1 .. n + 1], keys[i..n]);
            keys[i] = key;
            set[i] = arg;
            n += 1;
        }
    }
    if (n == 0) return .never;
    if (n == 1) return set[0].term();
    const tuple = try tupleOf(ts, set[0..n]);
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

test "rust.ext_types canonical sets and injection paths" {
    const check = @import("../../types/solve/source_test.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"error_union\"] struct U<M>(M); #[lang=\"error_union_from\"] trait Fits<T>{type P;} struct A; struct B; struct C;";
    const bound = " fn need<X: Fits<Y>,Y>(_:X,_:Y){}";
    const route = " enum Route { #[lang=\"Continue\"] Value(u8), #[lang=\"Break\"] Stop(A) } #[lang=\"branch\"] fn split(x:u8)->Route {loop{}} #[lang=\"from_residual\"] fn residual<X: Fits<A>>(x:A)->X {loop{}}";
    const Case = struct { []const u8, ?@import("../../body/typed.zig").Code };
    for ([_]Case{
        .{ "fn f(x:u8,y:A|B)->B|A{let _=x?;y}" ++ defs ++ route, null },
        .{ "fn f(x:u8,y:C|B)->C|B{let _=x?;y}" ++ defs ++ route, .unsatisfied_bound },
        .{ "fn f(x:A | B)->B | (A | B){x}" ++ defs, null },
        .{ "fn f(x:A | !)->A{x}" ++ defs, null },
        .{ "fn f(x:A)->A|B{x}" ++ defs ++ " #[lang=\"error_union_widen\"] fn w<X,Y:Fits<X>>(x:X)->Y{loop{}}", null },
        .{ "fn f(x:A | A)->A{x}" ++ defs, null },
        .{ "fn f(x:A | B)->A | C{x}" ++ defs, .mismatched_types },
        .{ "fn f(x:A | B){need(x,A)}" ++ defs ++ bound, null },
        .{ "fn f(x:A | B){need(x,C)}" ++ defs ++ bound, .unsatisfied_bound },
        .{ "fn f(x:A | B | C,y:C | A){need(x,y)}" ++ defs ++ bound, null },
        .{ "fn f(x:A | B,y:B | C){need(x,y)}" ++ defs ++ bound, .unsatisfied_bound },
        .{ "fn f(x:u8 | u16){need(x)}" ++ defs ++ "fn need<X: Fits<u16,P=((),)>>(_:X){}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0]));
    }
}
