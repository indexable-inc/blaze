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
