//! Reaching a member of an error union. The value is field 0 of the lang item: an enum whose
//! variant `i` holds member `i`.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const g = @import("../../flow/graph.zig");
const unions = @import("unions.zig");

pub const Storage = struct { repr: ty.Ty, tag: ty.Ty };

pub const Facts = struct {
    storage: IdMap(ty.Ty, Storage) = .empty,
    widen: ?ids.Def = null,

    /// Returns the members of a union met for the first time: a remainder moves them.
    pub fn collect(f: *Facts, a: std.mem.Allocator, q: anytype, solver: anytype, chain: []const ty.Ty) ![]const ty.Arg {
        const ts = solver.ts;
        const on = unions.projected(ts, chain) orelse return &.{};
        const slot = try f.storage.getOrPut(a, on);
        if (slot.found_existing) return &.{};
        f.widen = q.lang(.error_union_widen);
        const outer = ts.get(on).adt;
        const wrapper = try q.adt(outer.def);
        if (wrapper.variants.len != 1 or wrapper.variants[0].fields.len != 1) return error.InvalidUnionStorage;
        var repr = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(wrapper.variants[0].fields[0]), outer.args));
        if ((try solver.normalize(&repr)).status != .yes or ts.tag(repr) != .adt) return error.GapUnionStorage;
        const inner = ts.get(repr).adt;
        const info = try q.adt(inner.def);
        const all = unions.set(ts, on).?;
        if (info.kind != .enum_ or info.variants.len != all.len) return error.InvalidUnionStorage;
        for (info.variants, all) |v, arg| {
            if (v.discriminant == .explicit or v.fields.len != 1) return error.InvalidUnionStorage;
            const held = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(v.fields[0]), inner.args));
            if (held != arg.term()) return error.InvalidUnionStorage;
        }
        slot.value_ptr.* = .{ .repr = repr, .tag = .prim(info.repr.int orelse .isize) };
        return all;
    }
};

fn payload(s: anytype, enum_place: g.Place, index: u32, member: ty.Ty) !g.Place {
    return s.project(try s.project(enum_place, .{ .downcast = index }), .{ .field = .{ .index = 0, .ty = member } });
}

/// The part of the union at `place` that the pattern `p` applies to. With `miss`, goes there
/// when another member is held; without it the caller knows the member.
pub fn enter(s: anytype, place: g.Place, on: ty.Ty, p: hir.Pat, miss: ?g.Block) !g.Operand {
    const i = @backingInt(p);
    const held = s.t.pat_ty[i];
    const o = s.h.pat_origins[i];
    const st = s.facts.unions.storage.get(on) orelse return error.GapUnionStorage;
    const inner = try s.project(place, .{ .field = .{ .index = 0, .ty = st.repr } });
    const at = unions.position(s.ts, on, held) orelse return remainder(s, inner, on, st, held, o);
    if (miss) |no| {
        const mark = s.active.items.len;
        const tag = try s.temp(st.tag, o);
        try s.assign(tag, .{ .discriminant = inner }, o);
        const pass = try s.block();
        const fail = try s.block();
        try s.branch(.{ .copy = tag }, st.tag, at.index, pass, fail, o);
        s.start(fail);
        try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        s.start(pass);
        try s.end(mark, o);
    }
    return s.read(held, try payload(s, inner, at.index, held));
}

// Moves whichever remaining member is held into the smaller union `to`.
fn remainder(s: anytype, inner: g.Place, on: ty.Ty, st: Storage, to: ty.Ty, o: hir.Origin) !g.Operand {
    const widen = s.facts.unions.widen orelse return error.MissingUnionWiden;
    const dest = try s.temp(to, o);
    const tag = try s.temp(st.tag, o);
    try s.assign(tag, .{ .discriminant = inner }, o);
    const join = try s.block();
    for (unions.set(s.ts, to) orelse return error.InvalidUnionStorage) |arg| {
        const at = unions.position(s.ts, on, arg.term()) orelse return error.InvalidUnionStorage;
        const pass = try s.block();
        const next = try s.block();
        try s.branch(.{ .copy = tag }, st.tag, at.index, pass, next, o);
        s.start(pass);
        const ft = try s.ts.make(.{ .fn_def = .{ .def = widen, .args = try s.ts.list(&.{ arg, .of(.ty, to) }) } });
        const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
        try s.operands.append(s.a, try s.read(arg.term(), try payload(s, inner, at.index, arg.term())));
        s.finish(.{ .call = .{ .callee = .{ .constant = .{ .ty = ft, .value = .zero_sized } }, .args = .{ .start = start, .len = 1 }, .dest = dest, .target = join, .unwind = s.unwind(s.active.items.len) } }, o);
        s.start(next);
    }
    // The checker narrowed `to` to what the earlier arms leave.
    s.finish(.unreachable_, o);
    s.start(join);
    return s.read(to, dest);
}

test "rust.ext_types member match reaches the held value" {
    const lib = " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);}" ++
        " #[lang=\"error_union\"] struct U<M:Ms>(M::Repr); trait Ms{type Repr;}" ++
        " enum Of2<X,Y>{A(X),B(Y)} enum Of3<X,Y,Z>{A(X),B(Y),C(Z)}" ++
        " impl<X,Y> Ms for (X,Y){type Repr=Of2<X,Y>;} impl<X,Y,Z> Ms for (X,Y,Z){type Repr=Of3<X,Y,Z>;}" ++
        " #[lang=\"error_union_from\"] trait Fits<T>{type P;} #[lang=\"error_union_widen\"] fn widen<X,Y:Fits<X>>(x:X)->Y{loop{}}" ++
        " struct A(u8); struct B(u8); struct C(u8); struct D(u8); impl Dr for C{fn drop(&mut self){}} enum M{P,Q(u8)}";
    // Source, discriminants read, calls to `widen` or `drop`.
    const Case = struct { []const u8, usize, usize };
    for ([_]Case{
        .{ "fn f(x:A|B)->u8{match x{A(v)=>v,B(v)=>v}}", 2, 0 },
        .{ "fn f(x:&(A|B))->u8{match x{A(v)=>*v,B(v)=>*v}}", 2, 0 },
        .{ "fn f(x:A|M)->u8{match x{A(v)=>v,M::P=>0,M::Q(v)=>v}}", 5, 0 },
        .{ "fn f(x:A|B)->B{match x{A(_)=>loop{},b=>b}}", 1, 0 },
        .{ "fn f(x:&(A|B))->&B{match x{A(_)=>loop{},b=>b}}", 1, 0 },
        .{ "fn f(x:A|B|D)->B|D{match x{A(_)=>loop{},rest=>rest}}", 2, 2 },
        // The normal and the unwind drop of `x` each read the member and call its `drop`.
        .{ "fn f(x:A|C)->u8{match x{A(v)=>v,C(v)=>v}}", 4, 2 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const r = try @import("../../flow/test.zig").single(a, try std.mem.concat(a, u8, &.{ case[0], lib }));
        const result = try r.out;
        try std.testing.expect(result == .body);
        const out = result.body;
        var tags: usize = 0;
        for (out.statements) |st| if (st == .assign and st.assign.value == .discriminant) {
            tags += 1;
        };
        var calls: usize = 0;
        for (out.blocks) |b| if (b.terminator == .call) {
            calls += 1;
        };
        try std.testing.expectEqual(case[1], tags);
        try std.testing.expectEqual(case[2], calls);
    }
}
