const std = @import("std");
const t = std.testing;
const items = @import("mod.zig");
const fixture = @import("fixture.zig");
const ty = @import("../types/ty.zig");
const DB = items.Database(fixture.Crate);
fn database(a: std.mem.Allocator, source: []const u8) !DB {
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const c = try a.create(fixture.Crate);
    c.* = try fixture.parse(a, symbols, source);
    return DB.init(a, symbols, global, &.{c}, &.{c.count()}, 2);
}

test "rust.items signatures and definitions through parser tables" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A { type X; fn get(&self) -> Self::X; }
        \\#[repr(C)] struct B<T,U=T>(T,U);
        \\type C = B<u8>;
        \\fn f<'a>(x:&'a u8)->&u8 { x }
        \\impl A for C { type X=u8; fn get(&self)->u8 {0} }
        \\fn g<T:A>(x:T)->T::X { x.get() }
    );
    var q = db.worker(a, 0);
    const c = db.crates[0];
    errdefer for (q.faults.items) |f| std.debug.print("{s} {t} {s}\n", .{ q.text(q.name(f.def)), q.kind(f.def), f.reason });
    for (db.definitions) |d| try q.answer(d);
    try q.buildIndex();
    try t.expect((try q.adt(c.named("B"))).repr.c);
    const args = q.types.items(q.types.get(try q.typeOf(c.named("C"))).adt.args);
    try t.expectEqual(2, args.len);
    try t.expectEqual(args[0], args[1]);
    const sig = try q.signature(c.named("f"));
    try t.expectEqual(1, sig.regions);
    const ts = q.types.items(q.types.get(sig.sig).sig.tys);
    try t.expectEqual(ts[0], ts[1]);
    const impl = c.first(.impl);
    try items.check.orphan(&q, impl);
    try items.check.coherence(&q, impl);
    try items.check.wellFormed(&q, c.named("B"));
    try t.expectError(error.Reported, q.callable(c.named("f")));
    try t.expectError(error.Reported, q.coroutine(c.named("f")));
}

test "rust.items defaults, constants, objects, bounds and opacities" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A {type X;}
        \\auto trait M {}
        \\struct Buf<const N: usize = 4>([u8; N]);
        \\type Four = Buf;
        \\type Three = Buf<3>;
        \\type Pair = [u8;2];
        \\#[repr(u16)] enum E { One=1, Two, Three(u32) }
        \\type Obj<'a> = &'a (dyn A<X=u32> + M);
        \\fn from<T:A>(x:T)-><T as A>::X { loop {} }
        \\fn copy(x:impl A<X=u8>)->impl A<X=u8> { x }
    );
    var q = db.worker(a, 0);
    const c = db.crates[0];
    errdefer for (q.faults.items) |f| std.debug.print("{s} {t} {s}\n", .{ q.text(q.name(f.def)), q.kind(f.def), f.reason });
    for (db.definitions) |d| try q.answer(d);
    for ([_]u32{ 4, 3 }, [_][]const u8{ "Four", "Three" }) |expected, name| {
        const args = q.types.get(try q.typeOf(c.named(name))).adt.args;
        try t.expectEqual(expected, q.types.get(q.types.items(args)[0].term()).ct_int.w0);
    }
    const adt = try q.adt(c.named("E"));
    try t.expectEqual(3, adt.variants.len);
    try t.expectEqual(ty.Term.prim(.u16), try q.typeOf(adt.variants[0].discriminant.explicit));
    const ref = q.types.get(try q.typeOf(c.named("Obj"))).ref;
    const obj = q.types.get(ref.ty).dynamic;
    try t.expectEqual(ref.region, obj.region);
    try t.expectEqual(3, q.types.items(obj.preds).len);
    try t.expect((try q.generics(c.named("copy"))).own[0].synthetic);
    try t.expect((try q.itemBounds(c.first(.opaque_type))).len >= 2);
}

test "rust.items errors are cached with paths and distinct pass codes" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\type A=B; type B=A;
        \\struct D { me:D }
        \\trait Tr {} impl Tr for D {} impl Tr for D {}
        \\impl i32 {}
    );
    var q = db.worker(a, 0);
    const c = db.crates[0];
    try t.expectError(error.Cycle, q.typeOf(c.named("A")));
    try t.expectError(error.Cycle, q.typeOf(c.named("B")));
    try t.expectEqual(1, q.faults.items.len);
    try t.expectEqual(3, q.faults.items[0].path.len);
    try q.buildIndex();
    try t.expectError(error.Reported, items.check.wellFormed(&q, c.named("D")));
    const defs = db.definitions;
    try t.expectError(error.Reported, items.check.coherence(&q, defs[defs.len - 2]));
    try t.expectError(error.Reported, items.check.orphan(&q, defs[defs.len - 1]));
    for (q.faults.items[1..], [_][]const u8{ "E0072", "E0119", "E0390" }) |f, code| try t.expectEqualStrings(code, f.reason);
}
