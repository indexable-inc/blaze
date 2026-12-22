const std = @import("std");

test "rust.code clone of tuples, closures and functions" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable:Dup {} #[lang="drop"] trait Dispose {fn drop(&mut self);}
        \\#[lang="clone"] trait Dup:Sized {fn clone(&self)->Self; fn clone_from(&mut self,o:&Self){*self=o.clone()}}
        \\impl Dup for i32{fn clone(&self)->i32{*self}} impl Duplicable for i32{}
        \\struct N(i32); impl Dup for N{fn clone(&self)->N{N(self.0+1)}}
        \\#[lang="fn_ptr_trait"] trait Pointer:Duplicable {fn code(self)->Address; unsafe fn back(p:Address)->Self;} struct Address(*const u8); impl Dup for Address{fn clone(&self)->Address{*self}} impl Duplicable for Address{}
        \\fn twice<T:Dup>(x:&T)->T{let y=x.clone(); y.clone()}
        \\fn g()->i32{37}
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var failed: usize = 0;
    for ([_][]const u8{
        "let t=twice(&(1i32,2i32)); t.0+t.1+34",
        // Each field runs its own `clone`, also one tuple down.
        "let t=twice(&(10i32,N(20),(N(1),2i32))); t.0+t.1.0+(t.2).0.0+(t.2).1",
        "let n=N(33); let c=move||{let m=&n; m.0}; let d=twice(&c); d()+c()-31",
        "let n=33i32; let c=move|x:i32|n+x; twice(&c)(4)",
        "let p:fn()->i32=g; twice(&p)()",
        "twice(&g)()",
        "let p:fn()->i32=g; let a=p.code(); if a.0 as usize==p as usize {let q:fn()->i32=unsafe{Pointer::back(a)}; q()} else {0}",
        "twice(&()); let mut t=(N(1),0i32); t.clone_from(&(N(35),1)); t.0.0+t.1",
    }) |case| dispatch.expectSource(try std.mem.concat(arena.allocator(), u8, &.{ prelude, "fn f()->i32{", case, "} " }), 37) catch |err| {
        std.debug.print("clone case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
