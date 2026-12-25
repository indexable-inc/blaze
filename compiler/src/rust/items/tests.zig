const std = @import("std");
const t = std.testing;
const items = @import("mod.zig");
const fixture = @import("fixture.zig");
const ty = @import("../types/ty.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const DB = items.Database(fixture.Crate);

fn database(a: mem.Allocator, source: []const u8) !DB {
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const c = try a.create(fixture.Crate);
    c.* = try fixture.parse(a, symbols, source);
    return DB.init(a, symbols, global, &.{c}, &.{c.count()}, 2, null);
}

test "rust.items signatures and definitions through parser tables" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A<T> { type X; fn get(&self) -> Self::X; fn pair(&self) -> (Self::X,u8); }
        \\#[repr(C)] struct B<T,U=T>(T,U);
        \\type C = B<u8>;
        \\fn f<'a>(x:&'a u8)->&u8 { x }
        \\impl A<&u8> for C { type X=u8; fn get(&self)->Self::X {0} fn pair(&self)->(u8,u8) {loop{}} }
        \\fn g<T:A<u8>>(x:T)->T::X { x.get() }
    );
    var q = db.worker(a, 0);
    const c = db.crates.unkept[0];
    errdefer for (q.faults.items) |f|
        debug.print("{s} {t} {s}\n", .{ q.text(q.name(f.def)), q.kind(f.def), q.text(f.reason) });
    for (db.definitions) |d| try q.answer(d);
    try q.buildIndex();
    try t.expect((try q.adt(c.named("B"))).repr.c);
    const args = q.types.items(q.types.field(try q.typeOf(c.named("C")), .adt, .args));
    try t.expectEqual(2, args.len);
    try t.expectEqual(args[0], args[1]);
    const sig = try q.signature(c.named("f"));
    try t.expectEqual(1, sig.regions);
    const ts = q.types.items(q.types.field(sig.sig, .sig, .tys));
    try t.expectEqual(ts[0], ts[1]);
    const impl = c.first(.impl);
    try items.check.orphan(&q, impl);
    try items.check.coherence(&q, impl);
    try items.check.wellFormed(&q, impl);
    try items.check.wellFormed(&q, c.named("B"));
    try t.expectError(error.Reported, q.callable(c.named("f")));
    try t.expectError(error.Reported, q.coroutine(c.named("f")));
}

test "rust.items defaults, constants, objects, bounds and opacities" {
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    const c = db.crates.unkept[0];
    errdefer for (q.faults.items) |f|
        debug.print("{s} {t} {s}\n", .{ q.text(q.name(f.def)), q.kind(f.def), q.text(f.reason) });
    for (db.definitions) |d| try q.answer(d);
    for ([_]u32{ 4, 3 }, [_][]const u8{ "Four", "Three" }) |expected, name| {
        const args = q.types.field(try q.typeOf(c.named(name)), .adt, .args);
        try t.expectEqual(expected, q.types.field(q.types.items(args)[0].term(), .ct_int, .w0));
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
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\type A=B; type B=A;
        \\struct D { me:D }
        \\trait Tr {} impl Tr for D {} impl Tr for D {}
        \\impl i32 {}
    );
    var q = db.worker(a, 0);
    const c = db.crates.unkept[0];
    try t.expectError(error.Cycle, q.typeOf(c.named("A")));
    try t.expectError(error.Cycle, q.typeOf(c.named("B")));
    try t.expectEqual(1, q.faults.items.len);
    try t.expectEqual(3, q.faults.items[0].path.len);
    try q.buildIndex();
    try t.expectError(error.Reported, items.check.wellFormed(&q, c.named("D")));
    const defs = db.definitions;
    try t.expectError(error.Reported, items.check.coherence(&q, defs[defs.len - 2]));
    try t.expectError(error.Reported, items.check.orphan(&q, defs[defs.len - 1]));
    for (q.faults.items[1..], [_][]const u8{ "E0072", "E0119", "E0390" }) |f, code| {
        try t.expectEqualStrings(code, q.text(f.reason));
    }
}

test "rust.items incomplete headers preserve unrelated impl buckets" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\type A=B; type B=A;
        \\trait Tr {} struct D;
        \\impl A {} impl Tr for A {} impl Tr for D {} impl D {}
    );
    var q = db.worker(a, 0);
    const c = db.crates.unkept[0];
    try t.expectError(error.Reported, q.buildIndex());
    try t.expect(db.indexed);
    try t.expectError(error.Reported, q.buildIndex());
    try t.expectEqual(1, db.index.unplaced.items.len);
    try t.expectEqual(c.first(.impl), db.index.unplaced.items[0]);
    const key = @import("../types/query.zig").SelfKey{ .def = c.named("D") };
    try t.expectEqual(1, q.inherentImpls(key).len);
    var it = q.implsOf(null, c.named("Tr"), key);
    _ = try q.impl(it.next().?);
    try t.expectError(error.Cycle, q.impl(it.next().?));
    try t.expect(it.next() == null);
}

test "rust.items concurrent query views export as one relocatable record" {
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\struct R<T>(T);
        \\type Alias=R<u8>;
        \\fn f(x:&Alias)->&Alias { x }
    );
    // Global interning must use a thread-safe allocator even across shards.
    const global = try a.create(ty.Global);
    try global.init(heap.smp_allocator);
    defer global.deinit();
    db.types.global = global;
    const Lane = struct {
        arena: heap.ArenaAllocator = .init(heap.smp_allocator),
        result: ?*const @import("../types/query.zig").Generics = null,

        fn run(self: *@This(), shared: *DB, lane: u32) void {
            var q = shared.worker(self.arena.allocator(), lane);
            for (shared.definitions) |d| q.answer(d) catch return;
            self.result = q.generics(shared.crates.unkept[0].named("R")) catch return;
        }
    };
    var lanes: [2]Lane = .{ .{}, .{} };
    defer for (&lanes) |*lane| lane.arena.deinit();
    const thread = try std.Thread.spawn(.{}, Lane.run, .{ &lanes[1], &db, @as(u32, 1) });
    lanes[0].run(&db, 0);
    thread.join();
    try t.expect(lanes[0].result != null and lanes[0].result == lanes[1].result);
}

test "rust.items impl elision binds independent early regions across self and trait" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait Sized {}
        \\trait A<T> {}
        \\struct S<'a, T>(&'a T);
        \\impl<T> A<&T> for &S<'_, T> {}
        \\impl A<fn(&u8)> for u8 {}
        \\trait Ret { const B: &u8; fn get(self, x: &u8) -> &u8; }
        \\impl<'t> Ret for &'t u8 {
        \\    const B: &u8 = &0;
        \\    fn get(self, x: &u8) -> &u8 { x }
        \\}
        \\fn opaque(x: &u8) -> impl Ret + '_ { x }
    );
    var q = db.worker(a, 0);
    const d = db.crates.unkept[0].first(.impl);
    const g = try q.generics(d);
    try t.expectEqual(4, g.count());
    const header = try q.impl(d);
    const self = q.types.get(header.self).ref;
    const inner = q.types.items(q.types.field(self.ty, .adt, .args));
    const arg = q.types.items(header.trait.?.args)[1].term();
    try t.expectEqual(0, q.types.field(self.region, .re_param, .index));
    try t.expectEqual(1, q.types.field(inner[0].term(), .re_param, .index));
    try t.expectEqual(2, q.types.field(q.types.field(arg, .ref, .region), .re_param, .index));
    try t.expectEqual(3, q.types.field(inner[1].term(), .param, .index));
    for (db.definitions) |other| {
        switch (q.kind(other)) {
            .impl => if (other != d and q.types.tag((try q.impl(other)).self) == .prim)
                try t.expectEqual(0, (try q.generics(other)).count()),
            .assoc_const => try t.expectEqual(ty.Term.re_static, q.types.field(try q.typeOf(other), .ref, .region)),
            .assoc_fn => {
                const terms = q.types.items(q.types.field((try q.signature(other)).sig, .sig, .tys));
                try t.expectEqual(terms[1], terms[2]);
            },
            .opaque_type => {
                for (try q.itemBounds(other)) |pred| {
                    const k = q.types.get(pred);
                    if (k == .outlives_ty) {
                        try t.expectEqual(.re_param, q.types.tag(k.outlives_ty.region));
                        break;
                    }
                } else return error.MissingOpaqueRegion;
            },
            else => {},
        }
    }
}

test "rust.items inline constants keep their syntactic expectation after expansion" {
    const front = @import("../names/crate.zig");
    const Input = struct {
        fn read(_: mem.Allocator, _: []const u8) ![]const u8 {
            return
            \\macro_rules! check { () => { 1 }; (a) => { if false {} }; (b) => { { true } } }
            \\struct Wrapper<const N:usize>([u8; N]);
            \\fn custom<T,const B:bool>() {}
            \\const fn fill<const N:usize>() -> [u8; N] { [1; N] }
            \\type Bytes = [u8; ((5 - 2))];
            \\fn f() {
            \\    const { check!(); };
            \\    let _ = const { check!(a) };
            \\    let _ = const { check!(b) };
            \\    let _ = const { while false {} };
            \\    let _ = const { builtin # offset_of(Wrapper<2>, 0) };
            \\    if const { true } {}
            \\    let _ = [0; const { 2 }];
            \\    let _ = const { 3 };
            \\custom::<_,{true}>();
            \\    let _ = const { 3 as u32 };
            \\    let _ = const { Wrapper([1, 2, 3]) };
            \\    let _ = const { Wrapper([1; 3]) };
            \\    let _ = const { Wrapper(fill::<3>()) };
            \\}
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(front.Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const cr = try front.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .file = "lib.rs",
        .name = "input",
        .read = Input.read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, cr.faults().len);
    var db = try items.Database(front.Crate).init(a, symbols, global, &.{&cr}, &.{cr.rows.len}, 1, null);
    var q = db.worker(a, 0);
    const expected = [_]?ty.Term{ .unit, .unit, .bool, .unit, .usize, .bool, .usize, null, .bool, .prim(.u32) };
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .anon_const or
            q.kind(q.column(d, .parent)) != .fn_ or
            q.name(q.column(d, .parent)) != try q.symbol("f"))
        {
            continue;
        }
        if (count >= expected.len) {
            const result = q.types.get(try q.typeOf(d)).adt;
            const n = q.types.items(result.args)[0].term();
            try t.expectEqual(3, q.types.field(n, .ct_int, .w0));
        } else if (expected[count]) |term| {
            try t.expectEqual(term, try q.typeOf(d));
        } else {
            try t.expectError(error.Reported, q.typeOf(d));
        }
        count += 1;
    }
    try t.expectEqual(expected.len + 3, count);
    for (db.definitions) |d| {
        if (q.kind(d) == .type_alias) {
            const len = q.types.field(try q.typeOf(d), .array, .len);
            try t.expectEqual(.anon_const, q.kind(q.types.field(len, .ct_unevaluated, .def)));
        }
    }
}

// rustc says the same of each.
test "rust.items a lifetime that no header fixes is in no associated type" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { []const u8, bool }{
        .{ "impl<'a> A for () {type X=&'a ();}", false },
        .{ "impl<'a> A for () {type X=<&'a () as A>::X;}", false },
        .{ "impl<'a> A for &'a () {type X=&'a ();}", true },
        .{ "impl<'a,T:A<X=&'a u8>> A for (T,) {type X=&'a ();}", true },
        .{ "impl<'a> A for () {type X=();}", true },
        .{ "impl<'a> G for () {type Y<'b>=&'b ();}", true },
        .{ "impl<'a> G for () {type Y<'b>=(&'b (),&'a ());}", false },
        .{ "impl<'a> P for () {async fn f(self){}}", false },
        .{ "impl<'a> P for &'a () {async fn f(self){}}", true },
        .{ "impl<'a> Q for () {fn g(&self)->impl S{}}", false },
        .{ "impl<'a> Q for () {fn g(&self)->u8{0}}", true },
        .{ "impl<'a> R for () {fn g(&self)->u8{0}}", true },
        .{ "impl<'a> (u8,) {async fn f(self){}}", true },
    }) |row| {
        var db = try database(a, try mem.concat(a, u8, &.{
            "#[lang=\"sized\"] trait S {} #[lang=\"future_trait\"] trait F{#[lang=\"future_output\"] type Output;} trait A {type X;} trait G {type Y<'b>;} trait P {async fn f(self);} trait Q {fn g(&self)->impl S;} trait R {fn g(&self)->u8;} ",
            row[0],
        }));
        var q = db.worker(a, 0);
        errdefer debug.print("{s}\n", .{row[0]});
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        try q.buildIndex();
        const d = db.crates.unkept[0].first(.impl);
        _ = try q.impl(d);
        if (items.check.wellFormed(&q, d)) try t.expect(row[1]) else |err| {
            try t.expect(!row[1]);
            try t.expectEqual(error.Reported, err);
            try t.expectEqualStrings("E0207", q.text(q.faults.items[0].reason));
        }
    }
}

// rustc says the same of each.
test "rust.items a type uses its parameters and an alias keeps them" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const recursive = "parameter that only the type itself uses";
    // One more than the variance of a type holds.
    var many: std.ArrayList(u8) = .empty;
    try many.appendSlice(a, "struct D<");
    for (0..34) |n| try many.print(a, "P{d},", .{n});
    try many.appendSlice(a, ">(u8");
    for (0..33) |n| try many.print(a, ",*const P{d}", .{n});
    for ([_]struct { []const u8, []const u8 }{
        .{ "struct D<T>;", "E0392" },
        .{ "struct D<'a>(u8);", "E0392" },
        .{ "struct D<'a,T>(&'a T);", "" },
        .{ "struct D<'a,T,U>(u8);", "E0392 E0392 E0392" },
        .{ "enum D<T>{}", "E0392" },
        .{ "struct D<const N:usize>;", "" },
        .{ "struct D<T>(Owns<T>);", "" },
        .{ "struct D<T>(fn(T));", "" },
        // Only in itself.
        .{ "struct D<T>(*const D<T>);", recursive },
        .{ "struct D<T>(*const E<T>); struct E<T>(*const D<T>);", recursive },
        .{ "struct D<T>(D<T>);", "E0072 " ++ recursive },
        .{ "struct D<T>(fn(D<T>));", recursive },
        // Exact places use it.
        .{ "struct D<T>(*mut D<T>);", "" },
        .{ "struct D<T>(fn(*mut D<T>));", "" },
        .{ "struct D<T>(*mut E<T>); struct E<T>(*const D<T>);", "" },
        .{ "struct D<T:A>(T::X);", "" },
        .{ "struct D<I:A<X=T>,T>(I);", "" },
        .{ "struct D<I:A<X=T>,T>(T);", "E0392" },
        .{ try mem.concat(a, u8, &.{ many.items, ",*const P33);" }), "" },
        .{ try mem.concat(a, u8, &.{ many.items, ");" }), "E0392" },
        .{ "type D<T>=u8;", "E0091" },
        .{ "type D<T,U>=(U,);", "E0091" },
        .{ "type D<T>=E<T>; type E<T>=u8;", "E0091" },
        .{ "type D<T>=*const T;", "" },
        .{ "type D<T>=<T as A>::X;", "" },
        .{ "type D<'a,const N:usize>=u8;", "" },
    }) |row| {
        var db = try database(
            a,
            try mem.concat(
                a,
                u8,
                &.{
                    row[0],
                    " #[lang=\"sized\"] trait S {} #[lang=\"phantom_data\"] struct Owns<T>; trait A {type X;}",
                },
            ),
        );
        var q = db.worker(a, 0);
        errdefer debug.print("{s}\n", .{row[0]});
        try q.buildIndex();
        const d = for (db.definitions) |d| {
            if (mem.eql(u8, q.text(q.name(d)), "D")) break d;
        } else unreachable;
        items.check.wellFormed(&q, d) catch {};
        var got: std.ArrayList(u8) = .empty;
        for (q.faults.items, 0..) |f, i| try got.print(a, "{s}{s}", .{ if (i == 0) "" else " ", q.text(f.reason) });
        try t.expectEqualStrings(row[1], got.items);
    }
}

test "rust.items associated type equalities constrain impl parameters in dependency order" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{
        "impl<P,T,U> B for P where T:A<X=U>, P:A<X=(T,)> {}",
        "impl<P,T,U> B for P where T:A<X=U>, U:A<X=T> {}",
    }, 0..) |source, i| {
        var db = try database(a, try mem.concat(a, u8, &.{
            "#[lang=\"sized\"] trait S {} trait A { type X; } trait B {} ",
            source,
        }));
        var q = db.worker(a, 0);
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        try q.buildIndex();
        const result = items.check.wellFormed(&q, db.crates.unkept[0].first(.impl));
        if (i == 0) {
            try result;
        } else {
            try t.expectError(error.Reported, result);
            try t.expectEqualStrings("E0207", q.text(q.faults.items[0].reason));
        }
    }
}

test "rust.items disjoint impl heads need no array length evaluation" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A<T> {}
        \\impl<T> A<T> for T {}
        \\impl A<[u8; 1 + 2]> for u32 {}
        \\impl A<u32> for [u8; 1 + 2] {}
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .impl) continue;
        try items.check.coherence(&q, d);
        count += 1;
    }
    try t.expectEqual(3, count);
}

test "rust.items match closed constant arguments by resolved expression" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ "2", "4" }, 0..) |arg, i| {
        var db = try database(a, try mem.concat(a, u8, &.{
            "#[lang=\"sized\"] trait S {} const fn f<T>(n:usize)->usize { n } trait A<T> { fn g(t:T); } ",
            "impl A<[u8; {f::<u8>(2) / 2}]> for u32 { fn g(t:[u8; {f::<u8>(",
            arg,
            ") / 2}]) {} }",
        }));
        var q = db.worker(a, 0);
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        try q.buildIndex();
        const result = items.check.wellFormed(&q, db.crates.unkept[0].first(.impl));
        if (i == 0) try result else try t.expectError(error.Reported, result);
    }
}

test "rust.items normalize method signatures under impl projection bounds" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A { type X; }
        \\trait B { fn f() -> u8; }
        \\impl<T:A<X=u8>> B for T { fn f()->T::X { loop {} } }
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    try items.check.wellFormed(&q, db.crates.unkept[0].first(.impl));
}

test "rust.items conditional const impl bounds permit ordinary overlap" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\const trait A {}
        \\impl A for u8 {}
        \\const trait B {}
        \\const impl<T: [const] A> B for T {}
        \\impl B for u8 {}
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    try t.expectError(error.Reported, items.check.coherence(&q, db.definitions[db.definitions.len - 1]));
    try t.expectEqualStrings("E0119", q.text(q.faults.items[0].reason));
}

test "rust.items compare impl headers around the associated types in them" {
    const prefix =
        \\#[lang="sized"] trait Sized {}
        \\struct Point<T>(T); struct W<T>(T);
        \\trait Copy {} trait Fun {} impl Fun for W<u16> {}
        \\trait Tr { type X; }
        \\impl<T:Copy> Tr for &[T] { type X=Point<T>; }
        \\impl<T:Tr> Tr for W<T> { type X=Point<T::X>; }
        \\impl Tr for u8 { type X=u8; }
        \\trait Off<S=Self> {} trait P<O> {}
        \\
    ;
    const Case = struct { []const u8, ?[]const u8 };
    for ([_]Case{
        // The value is known though `T: Copy` is open.
        .{ "impl<T> Off for &[T] {} impl<T:Copy> Off<<&[T] as Tr>::X> for &[T] {}", null },
        .{ "impl<T> Off<Point<T>> for &[T] {} impl<T:Copy> Off<<&[T] as Tr>::X> for &[T] {}", "E0119" },
        .{ "impl<T:Tr> Off for W<T> {} impl<T:Tr> Off<<W<T> as Tr>::X> for W<T> {}", null },
        // The value is open, and the bound on `F` keeps the impls apart.
        .{ "impl<F:Fun,O> P<O> for F {} impl<I:Tr> P<I::X> for Point<I> {}", null },
        // `W<I>: Fun` makes I the type u16, which has no `Tr`.
        .{ "impl<F:Fun,O> P<O> for F {} impl<I:Tr> P<I::X> for W<I> {}", null },
        .{ "impl Fun for W<u8> {} impl<F:Fun,O> P<O> for F {} impl<I:Tr> P<I::X> for W<I> {}", "E0119" },
        // What the rest of the header says gives the value.
        .{ "impl<I:Tr> P<I::X> for W<I> {} impl P<u16> for W<u8> {}", null },
        .{ "impl<I:Tr> P<I::X> for W<I> {} impl P<u8> for W<u8> {}", "E0119" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var db = try database(a, try mem.concat(a, u8, &.{ prefix, case[0] }));
        var q = db.worker(a, 0);
        errdefer debug.print("{s}\n", .{case[0]});
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        try q.buildIndex();
        var last = db.definitions[0];
        for (db.definitions) |d| {
            if (q.kind(d) == .impl) {
                last = d;
            }
        }
        const result = items.check.coherence(&q, last);
        if (case[1]) |reason| {
            try t.expectError(error.Reported, result);
            try t.expectEqualStrings(reason, q.text(q.faults.items[0].reason));
        } else try result;
    }
}

test "rust.items strict specialization inherits methods and forbids final overrides" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A { fn f(); fn g(); }
        \\impl<T> A for T { default fn f() {} fn g() {} }
        \\impl A for u8 { fn f() {} }
        \\impl A for u16 { fn g() {} }
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .impl) continue;
        try items.check.wellFormed(&q, d);
        if (count == 2) {
            try t.expectError(error.Reported, items.check.coherence(&q, d));
            try t.expectEqualStrings("E0520", q.text(q.faults.items[0].reason));
        } else try items.check.coherence(&q, d);
        count += 1;
    }
    try t.expectEqual(3, count);
}

test "rust.items compare abstract projections through a supertrait impl" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#[lang="sized"] trait S {}
        \\trait A { type X; }
        \\trait B: A { fn f(&self) -> Self::X; }
        \\struct W<T>(T);
        \\impl<T:A> A for W<T> { type X=T::X; }
        \\impl<T:A> B for W<T> { fn f(&self) -> T::X { loop {} } }
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    try q.buildIndex();
    for (db.definitions) |d| {
        if (q.kind(d) == .impl) try items.check.wellFormed(&q, d);
    }
}

test "rust.items predicate specialization requires strict implication" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ "B", "A" }, 0..) |bound, i| {
        var db = try database(a, try mem.concat(a, u8, &.{
            "#[lang=\"sized\"] trait S {} trait A {} trait B:A {} trait C { fn f(); fn g(); } ",
            "struct W<T>(T); impl<T:A> C for W<T> { default fn f() {} fn g() {} } ",
            "impl<U:",
            bound,
            "> C for W<U> { fn f() {} }",
        }));
        var q = db.worker(a, 0);
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        try q.buildIndex();
        var child = db.crates.unkept[0].first(.impl);
        for (db.definitions) |d| {
            if (q.kind(d) == .impl) child = d;
        }
        if (i == 0) {
            try items.check.coherence(&q, child);
            try items.check.wellFormed(&q, child);
        } else try t.expectError(error.Reported, items.check.coherence(&q, child));
    }
}

test "rust.items compiler attributes permit empty primitive impls only" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var db = try database(a,
        \\#![feature(never_type, rustc_attrs)]
        \\impl () {}
        \\impl ! {}
        \\impl u8 { #[rustc_allow_incoherent_impl] fn permitted() {} }
        \\impl i8 { fn denied() {} }
    );
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .impl) continue;
        if (count == 3) {
            try t.expectError(error.Reported, items.check.orphan(&q, d));
            try t.expectEqualStrings("E0390", q.text(q.faults.items[0].reason));
        } else try items.check.orphan(&q, d);
        count += 1;
    }
    try t.expectEqual(4, count);
}

test "rust.items outlives bounds of impls and fields hold or are refused" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const decl =
        " #[lang=\"sized\"] trait S {} trait Long: 'static {} trait Tied<'a>: 'a {} trait Over: Long {} trait Far: Over {} trait Knot<'a>: Tied<'a> {} trait Out { type X: 'static; } trait Get { type Y; } struct Own<T>(T); struct Lent<'a, T>(&'a T); struct Held<'a, T: 'a>(&'a T); struct Kept<T: 'static>(T); trait Lend { type X<'w>: 'w where Self: 'w; } trait Give<'a> { type Y<'w, U: 'w>: 'w; } trait Both { type Z<U: 'static>: 'static; }";
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "impl Long for u8 {}", null },
        .{ "impl<T> Long for Own<T> {}", "E0310" },
        .{ "impl<T: 'static> Long for Own<T> {}", null },
        .{ "impl<T: Long> Long for Own<T> {}", null },
        .{ "impl<'a> Long for Own<&'a u8> {}", "E0478" },
        .{ "impl<'a: 'static> Long for Own<&'a u8> {}", null },
        // Also what the traits above the implemented one say.
        .{ "impl<'a> Over for &'a u8 {} impl<T: Over> Long for T {}", "E0478" },
        .{ "impl Over for &'static u8 {} impl<T: Over> Long for T {}", null },
        .{ "impl<'a> Far for &'a u8 {} impl<T: Far> Over for T {} impl<T: Far> Long for T {}", "E0478" },
        .{ "impl<T> Over for T {} impl<T: Over> Long for T {}", "E0310" },
        .{ "impl<T: 'static> Over for T {} impl<T: Over> Long for T {}", null },
        .{ "impl<'a, 'b> Knot<'a> for &'b u8 {} impl<'a, T: Knot<'a>> Tied<'a> for T {}", "E0478" },
        .{ "impl<'a, 'b: 'a> Knot<'a> for &'b u8 {} impl<'a, T: Knot<'a>> Tied<'a> for T {}", null },
        // A field's reference proves the bound that the header needs.
        .{ "impl<'a, T> Tied<'a> for Lent<'a, T> {}", null },
        .{ "impl<'a, T> Tied<'a> for Held<'a, T> {}", null },
        .{ "impl<'a, T> Tied<'a> for Own<T> {}", "E0309" },
        .{ "impl<'a, 'b: 'a> Tied<'a> for &'b u8 {}", null },
        .{ "impl<'a, 'b> Tied<'a> for &'b u8 {}", "E0478" },
        .{ "impl Out for u8 { type X = u8; }", null },
        .{ "impl<T> Out for Own<T> { type X = T; }", "E0310" },
        .{ "impl<'a> Out for &'a u8 { type X = &'a u8; }", "E0477" },
        // The parameters of a generic associated type are the impl's own.
        .{ "impl Lend for Own<u8> { type X<'w> = &'w mut Self; }", null },
        .{ "impl<T> Lend for Own<T> { type X<'w> = &'w mut Self where Self: 'w; }", null },
        .{ "impl<T> Lend for Own<T> { type X<'w> = &'w T where T: 'w; }", null },
        .{ "impl<T: Lend> Lend for Own<T> { type X<'w> = T::X<'w> where Self: 'w; }", null },
        .{ "impl<T> Lend for Own<T> { type X<'w> = T where Self: 'w; }", null },
        .{ "impl<T> Lend for Own<T> { type X<'w> = Own<T>; }", "E0309" },
        .{ "impl<'a> Lend for &'a u8 { type X<'w> = &'a u8 where Self: 'w; }", null },
        .{ "impl<'a> Lend for &'a u8 { type X<'w> = &'a u8; }", "E0477" },
        .{ "impl Lend for Own<u8> { type X<'w> = &'static u8; }", null },
        .{ "impl Lend for Own<u8> { type X<'other> = &'other u8; }", null },
        .{ "impl<'a, T> Give<'a> for Own<T> { type Y<'w, U: 'w> = (&'w U, &'w u8); }", null },
        .{ "impl<'a, T> Give<'a> for Own<T> { type Y<'w, U: 'w> = (U, T); }", "E0309" },
        .{ "impl<'a, T> Give<'a> for Own<T> { type Y<'w, U: 'w> = &'a u8; }", "E0477" },
        .{ "impl<'a, T> Give<'a> for Own<T> { type Y<'w, U: 'w> = U; }", null },
        .{ "impl<T> Both for Own<T> { type Z<U: 'static> = U; }", null },
        .{ "impl<T> Both for Own<T> { type Z<U: 'static> = Own<T>; }", "E0310" },
        .{ "struct A<'a, 'b, T>(&'a &'b T, Held<'a, T>);", null },
        .{ "struct A<T>(&'static T);", "E0310" },
        .{ "struct A<T>(Kept<T>);", "E0310" },
        .{ "struct A<T: 'static>(Kept<T>, &'static T);", null },
        // The code is the one that rustc's own tests expect. Its program says E0477 for some of these.
        .{ "struct V<'a, 'b>(&'static dyn Two<&'a &'b u8>); trait Two<X> {}", "E0491" },
        .{ "struct V<'a>(&'static dyn Two<'a>); trait Two<'a> {}", "E0491" },
        .{ "struct V<'b>(&'static dyn Get<Y = &'b u8>);", "E0491" },
        .{ "struct V<'a>(Own<*const (dyn Two<&'a u8> + 'static)>); trait Two<X> {}", null },
        .{ "struct V<'a, 'b>(&'a dyn Two<&'b u8>); trait Two<X> {}", null },
        .{ "struct V<'b>(&'static fn(&'b u8));", "E0491" },
        .{ "struct V<X>(&'static dyn Two<X>); trait Two<X> {}", "E0310" },
        .{ "struct V<X>(&'static fn(X));", "E0310" },
        .{ "fn f<T>(x: &T) -> &Own<T> { loop {} }", null },
        .{ "fn f<'a, T>(x: T) -> &'a T { loop {} }", null },
        .{ "fn f<'a, T: 'a>(x: T) -> Held<'a, T> { loop {} }", null },
        .{ "fn f<T>(x: T) -> Kept<T> { loop {} }", null },
        .{ "fn f<'a, T: Get>(x: &'a T) -> &'a T::Y { loop {} }", null },
        .{ "fn f(x: &u8) -> &dyn Get<Y = u8> { loop {} }", null },
        .{ "fn f<'a>(x: u8) -> &'a fn(&u8) { loop {} }", null },
    }) |case| {
        errdefer debug.print("source: {s}\n", .{case[0]});
        var db = try database(a, try mem.concat(a, u8, &.{ case[0], decl }));
        var q = db.worker(a, 0);
        try q.buildIndex();
        const d = db.crates.unkept[0].first(if (case[0][0] == 'i')
            .impl
        else if (case[0][0] == 's')
            .struct_
        else
            .fn_);
        const result = items.check.wellFormed(&q, d);
        errdefer for (q.faults.items) |f| debug.print("{s}\n", .{q.text(f.reason)});
        if (case[1]) |code| {
            try t.expectError(error.Reported, result);
            try t.expectEqualStrings(code, q.text(q.faults.items[0].reason));
        } else try result;
    }
}
