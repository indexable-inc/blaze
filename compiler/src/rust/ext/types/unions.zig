const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const Error = @import("../../items/query.zig").Error;
const Context = @import("../../items/context.zig").Context;
const Arg = ty.Arg;

// The library supplies tuple representations through arity twelve.
const capacity = 12;

fn members(ts: ty.Types, def: ids.Def, t: ty.Term) ?[]const Arg {
    const k = ts.get(t);
    return if (k == .adt and k.adt.def == def) set(ts, t) else null;
}

/// The members of a type already known to be a union.
pub fn set(ts: ty.Types, t: ty.Term) ?[]const Arg {
    const args = ts.items(ts.get(t).adt.args);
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
    var sorted: [capacity]Arg = undefined;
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
            if (i < n and sorted[i].id == arg.id) continue;
            if (n == capacity) return q.fail(d, "error union exceeds twelve members");
            std.mem.copyBackwards(Arg, sorted[i + 1 .. n + 1], sorted[i..n]);
            std.mem.copyBackwards(u64, keys[i + 1 .. n + 1], keys[i..n]);
            keys[i] = key;
            sorted[i] = arg;
            n += 1;
        }
    }
    return of(ts, def, sorted[0..n]);
}

// `args` is in canonical order and has no duplicate.
fn of(ts: ty.Types, def: ids.Def, args: []const Arg) !ty.Term {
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

/// The member a pattern tests for. A plain binding tests nothing: it takes what is left.
pub fn tested(b: *const hir.Body, ts: ty.Types, t: *const typed.Typed, p: hir.Pat) ?Selected {
    const i = @backingInt(p);
    const node = b.pats[i];
    if (i >= t.pat_derefs.len or (node == .bind and node.bind.sub == .none)) return null;
    const on = projected(ts, t.pat_derefs[i]) orelse return null;
    return position(ts, on, t.pat_ty[i]);
}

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

/// What the arms seen so far take from each union a match looks at. A binding in a later arm
/// has the type of the rest.
pub const Covered = struct {
    places: IdMap(Key, u32) = .empty,
    taken: IdMap(struct { place: u32, member: u32 }, void) = .empty,
    variants: IdMap(struct { place: u32, member: u32, variant: u32 }, void) = .empty,
    counts: IdMap(struct { place: u32, member: u32 }, usize) = .empty,

    const Key = struct { base: u32, variant: u32, field: u64 };
    const At = struct {
        place: u32 = 0,
        /// Nothing else in the arm can fail, so a match here takes the value.
        sole: bool,
        /// Inside `|`, where every alternative binds one type.
        alternative: bool = false,
        borrowed: bool = false,
    };

    pub fn arm(z: *Covered, c: anytype, a: hir.Arm) !void {
        try z.walk(c, a.pat, .{ .sole = a.guard == .none }, 0);
    }

    fn total(c: anytype, p: hir.Pat) bool {
        return @import("../../body/passes/patterns.zig").irrefutable(c.b, p, 0) catch false;
    }

    fn child(z: *Covered, c: anytype, at: At, variant: u32, field: u64, siblings: []const bool, i: usize) !At {
        const slot = try z.places.getOrPut(c.a, .{ .base = at.place, .variant = variant, .field = field });
        if (!slot.found_existing) slot.value_ptr.* = z.places.count();
        var out = at;
        out.place = slot.value_ptr.*;
        for (siblings, 0..) |passes, j| if (i != j and !passes) {
            out.sole = false;
        };
        return out;
    }

    fn walk(z: *Covered, c: anytype, p: hir.Pat, start: At, depth: u32) anyerror!void {
        if (depth > 256) return error.PatternDepth;
        const i = @backingInt(p);
        const node = c.b.pats[i];
        var at = start;
        at.borrowed = at.borrowed or c.pat_derefs[i].len > @intFromBool(projected(c.ts, c.pat_derefs[i]) != null);
        const on = projected(c.ts, c.pat_derefs[i]);
        if (on) |u| {
            const held = (position(c.ts, u, c.pat_ty[i]) orelse return error.UnionPatternMember).index;
            if (at.sole) try z.take(c, p, at.place, held);
            at = try z.child(c, at, held, member_field, &.{}, 0);
        }
        switch (node) {
            .bind => |b| if (b.sub.unwrap()) |sub| try z.walk(c, sub, at, depth + 1) else {
                if (!at.alternative) try z.narrow(c, p, at);
            },
            .ref => |r| {
                at.borrowed = true;
                try z.walk(c, r.pat, at, depth + 1);
            },
            .or_ => |r| for (c.b.list(r)) |alternative| {
                var inner = at;
                inner.alternative = true;
                try z.walk(c, alternative, inner, depth + 1);
            },
            .tuple => |r| try z.children(c, at, 0, c.b.list(r), depth),
            .tuple_struct => |x| try z.children(c, at, c.pat_resolution[i].variant, c.b.list(x.elems), depth),
            .struct_ => |x| {
                const fields = c.b.list(x.fields);
                const passes = try c.a.alloc(bool, fields.len);
                for (fields, passes) |f, *pass| pass.* = total(c, f.pat);
                for (fields, 0..) |f, j|
                    try z.walk(c, f.pat, try z.child(c, at, c.pat_resolution[i].variant, @backingInt(f.name), passes, j), depth + 1);
            },
            .wild, .value, .range, .path, .slice, .rest, .deref, .box, .guard, .never, .err => {},
        }
    }

    // Beyond every declared field and tuple index.
    const member_field = std.math.maxInt(u64);

    fn children(z: *Covered, c: anytype, at: At, variant: u32, ps: []const hir.Pat, depth: u32) !void {
        const passes = try c.a.alloc(bool, ps.len);
        for (ps, passes) |p, *pass| pass.* = total(c, p);
        var after = false;
        for (ps, 0..) |p, i| {
            if (c.b.pats[@backingInt(p)] == .rest) {
                after = true;
                continue;
            }
            // A field counted from the end is its own place, which only loses narrowing.
            const field = if (after) (@as(u64, 1) << 40) + ps.len - i else (@as(u64, 1) << 32) + i;
            try z.walk(c, p, try z.child(c, at, variant, field, passes, i), depth + 1);
        }
    }

    fn take(z: *Covered, c: anytype, pat: hir.Pat, place: u32, held: u32) !void {
        var p = pat;
        const i = for (0..256) |_| switch (c.b.pats[@backingInt(p)]) {
            .bind => |b| p = b.sub.unwrap() orelse return,
            .path => if (c.pat_resolution[@backingInt(p)] == .variant) break @backingInt(p) else return,
            .tuple_struct => |x| {
                for (c.b.list(x.elems)) |e| if (!total(c, e)) return;
                break @backingInt(p);
            },
            .struct_ => |x| {
                for (c.b.list(x.fields)) |f| if (!total(c, f.pat)) return;
                break @backingInt(p);
            },
            else => return,
        } else return error.PatternDepth;
        const def = c.ts.get(c.pat_ty[i]).adt.def;
        const adt = try c.q.adt(def);
        if (adt.kind == .enum_) {
            if (adt.flags.non_exhaustive and def.crate != c.b.owner.crate) return;
            if ((try z.variants.getOrPut(c.a, .{ .place = place, .member = held, .variant = c.pat_resolution[i].variant })).found_existing) return;
            const seen = try z.counts.getOrPutValue(c.a, .{ .place = place, .member = held }, 0);
            seen.value_ptr.* += 1;
            if (seen.value_ptr.* != adt.variants.len) return;
        }
        try z.taken.put(c.a, .{ .place = place, .member = held }, {});
    }

    fn narrow(z: *Covered, c: anytype, p: hir.Pat, at: At) !void {
        const i = @backingInt(p);
        const def = c.q.lang(.error_union) orelse return;
        // Binding a reference to a union can borrow the one member left instead.
        var on = c.pat_ty[i];
        var mode = c.pat_mode[i];
        var chain: std.ArrayList(ty.Term) = .empty;
        if (mode == .move) while (c.ts.tag(on) == .ref) {
            const r = c.ts.get(on).ref;
            if (mode == .move or r.mutability == .not) mode = .{ .ref = r.mutability };
            try chain.append(c.a, on);
            on = c.table.shallow(r.ty);
        };
        const all = members(c.ts, def, on) orelse return;
        var left: [capacity]Arg = undefined;
        var n: usize = 0;
        for (all, 0..) |arg, j| if (!z.taken.contains(.{ .place = at.place, .member = @intCast(j) })) {
            left[n] = arg;
            n += 1;
        };
        // No member left means an arm that cannot run: its type does not matter.
        if (n == all.len or n == 0) return;
        const by_ref = mode == .ref;
        // A smaller union is another value. Only one member can be borrowed in place.
        if (n > 1 and (by_ref or at.borrowed)) return;
        const rest = try of(c.ts, def, left[0..n]);
        c.pat_derefs[i] = try std.mem.concat(c.a, ty.Term, &.{ c.pat_derefs[i], chain.items, &.{on} });
        c.pat_ty[i] = rest;
        c.pat_mode[i] = mode;
        c.local_ty[@backingInt(c.b.pats[i].bind.local)] = if (by_ref)
            try c.ts.make(.{ .ref = .{ .ty = rest, .region = .re_erased, .mutability = mode.ref } })
        else
            rest;
    }
};

test "rust.ext_types canonical sets and injection paths" {
    const check = @import("../../types/solve/source_test.zig").check;
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"error_union\"] struct U<M>(M); #[lang=\"error_union_from\"] trait Fits<T>{type P;} struct A; struct B; struct C; enum M{P,Q(u8)} enum R<T,E>{V(T),W(E)}";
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
        .{ "fn f(x:A|M)->u8{match x{A=>0,M::P=>1,M::Q(v)=>v}}" ++ defs, null },
        .{ "fn f(x:A|M)->u8{match x{A=>0,M::P=>1}}" ++ defs, .non_exhaustive },
        .{ "fn f(x:&(A|M))->u8{match x{A=>0,M::P=>1,M::Q(v)=>*v}}" ++ defs, null },
        .{ "fn f(x:A|B)->u8{match x{A=>0,C=>1,B=>2}}" ++ defs, .mismatched_types },
        .{ "fn f(x:A|B|C)->B|C{match x{A=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|B|C)->B|C{match x{A if true=>loop{},rest=>rest}}" ++ defs, .mismatched_types },
        .{ "fn f(x:A|M|C)->M|C{match x{A=>loop{},M::P=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|M|C)->C{match x{A=>loop{},M::P|M::Q(_)=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:A|M|C)->M|C{match x{A=>loop{},M::Q(1)=>loop{},rest=>rest}}" ++ defs, null },
        .{ "fn f(x:R<u8,A|B|C>)->B|C{match x{R::V(_)=>loop{},R::W(A)=>loop{},R::W(e)=>e}}" ++ defs, null },
        .{ "fn f(x:(A|B,A|C))->A|C{match x{(A,A)=>loop{},(_,e)=>e}}" ++ defs, null },
        .{ "fn f(x:&(A|B))->&B{match x{A=>loop{},b=>b}}" ++ defs, null },
        .{ "fn f(x:A|B)->B{match x{a @ A=>{let _:A=a;loop{}},b=>b}}" ++ defs, null },
        .{ "fn f(x:u8 | u16){need(x)}" ++ defs ++ "fn need<X: Fits<u16,P=((),)>>(_:X){}", null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try std.testing.expectEqual(case[1], try check(case[0]));
    }
}
