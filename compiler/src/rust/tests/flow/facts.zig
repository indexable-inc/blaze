const std = @import("std");
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const collect = @import("../../flow/build/facts.zig").collect;

test "rust.flow an instance sees Copy and Drop from the crate supplying the type" {
    const reduced = @import("../../mono/mod.zig").reduced;
    const dep = comptime reduced[0..std.mem.indexOf(u8, reduced, "pub const fn identity").?] ++
        \\#[lang="drop"] pub trait Drop {fn drop(&mut self);}
        \\#[lang="drop_glue"] pub fn drop_glue<T>(_:&mut T){}
        \\pub fn copied<T:Duplicable>(x:&T)->T{*x}
        \\pub fn twice<T:Duplicable>(x:T)->(T,T){(x,x)}
        \\pub fn discard<T>(_x:T){}
    ;
    const caller =
        \\#![no_main] #[blaze::linear] struct Token;
        \\struct Id(i32);
        \\impl dep::Duplicable for Id{}
        \\struct Write<'a>(&'a mut i32,Id);
        \\impl dep::Drop for Write<'_>{fn drop(&mut self){*self.0=self.1.0;}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let id=Id(42);
        \\    let mut out=0;
        \\    dep::discard(Write(&mut out,dep::twice(dep::copied(&id)).1));
        \\    out
        \\}
    ;
    try @import("../programs.zig").expectAcross(dep, caller, .{ .rust2024, .rust2024 }, 42);
}

test "rust.flow overloaded index returns a borrowed place and assignment reserves the receiver" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\fn f<T:C>(mut x:V,y:T)->u32 { let _p=(y,y); x+=1u32; x[0u32] }
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {}
            \\#[lang="add_assign"] trait B<R> { fn add_assign(&mut self, r:R); }
            \\#[lang="index"] trait I<R> { fn index(&self, r:R)->&u32; }
            \\struct V(u32);
            \\impl B<u32> for V { fn add_assign(&mut self,r:u32) {self.0+=r;} }
            \\impl I<u32> for V { fn index(&self,i:u32)->&u32 {&self.0} }
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Fixture.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1, &rust.mono.above);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const checked = try rust.body.check(a, ts, &q, &h);
    var cache: types.solve.Cache = .{};
    const facts = try collect(a, ts, &q, &cache, &h, &checked, .prim(.u32), .whole);
    const built = try @import("../../flow/build/mod.zig").withFacts(a, ts, &h, &checked, .prim(.u32), true, facts);
    const out = try @import("../../flow/mod.zig").runWithItems(a, ts, &q, &cache, &h, &checked, .prim(.u32), .rust2024, true);
    try std.testing.expect(out == .body);
    var calls: usize = 0;
    for (out.body.blocks) |block| {
        if (block.terminator == .call) calls += 1;
    }
    try std.testing.expectEqual(2, calls);
    for (built.statements) |st| {
        if (st == .assign and st.assign.value == .ref and st.assign.value.ref.kind == .two_phase) return;
    }
    return error.MissingReservation;
}
