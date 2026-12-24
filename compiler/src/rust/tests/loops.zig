//! Which loops of a source program end as code that takes many bytes at a time.
const std = @import("std");
const opt = @import("../../ir/opt.zig");
const compile = @import("../compile.zig");
const mono = @import("../mono/mod.zig");

const library = mono.fixture_items ++
    \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop {} #[lang="tuple_trait"] trait Tuple {}
    \\impl<'a, T: PointeeSized> Copy for &'a T {} impl Copy for usize {} impl Copy for u8 {} impl Copy for bool {}
    \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A:Tuple>{#[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output;}
    \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A:Tuple>:FnOnce<A>{extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output;}
    \\#[lang="fn"] #[rustc_paren_sugar] trait Fn<A:Tuple>:FnMut<A>{extern "rust-call" fn call(&self,a:A)->Self::Output;}
    \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
    \\#[lang="panic_const_add_overflow"] fn overflow()->!{loop{}}
    \\#[lang="panic_const_sub_overflow"] fn below()->!{loop{}} #[lang="panic_const_mul_overflow"] fn above_all()->!{loop{}} #[lang="panic_const_div_by_zero"] fn none()->!{loop{}} #[lang="panic_const_rem_by_zero"] fn no_rest()->!{loop{}}
    \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
    \\impl<T> [T] { #[inline] fn len(&self)->usize{ptr_metadata(self as *const [T])} }
    \\enum Maybe<T>{None,Some(T)}
    \\struct Steps<'a>{x:&'a [u8],i:usize}
    \\impl<'a> Steps<'a>{ #[inline] fn next(&mut self)->Maybe<&'a u8>{ if self.i<self.x.len() {let v=&self.x[self.i];self.i+=1;Maybe::Some(v)} else {Maybe::None} } }
    \\#[rustc_intrinsic] const unsafe fn offset<P,D>(p:P,by:D)->P;
    \\struct Walk<'a,T>{p:*const T,e:*const T,of:&'a [T]}
    \\impl<'a,T> Walk<'a,T>{
    \\    #[inline] fn of(x:&'a [T])->Walk<'a,T>{ let p=x as *const [T] as *const T; Walk{p:p,e:unsafe{offset(p,x.len())},of:x} }
    \\    #[inline] fn to(x:&'a [T],n:usize)->Walk<'a,T>{ let mut w=Walk::of(x); w.e=unsafe{offset(w.p,n)}; w }
    \\    #[inline] fn next(&mut self)->Maybe<&'a T>{ if self.p==self.e {Maybe::None} else {let old=self.p; self.p=unsafe{offset(old,1usize)}; Maybe::Some(unsafe{&*old})} }
    \\}
    \\#[inline] fn skip_while(bytes: &[u8], at: usize, passes: impl Fn(u8) -> bool) -> usize {
    \\    let mut at = at;
    \\    while at < bytes.len() && passes(bytes[at]) { at += 1; }
    \\    at
    \\}
    \\
;

/// How many vectors the last function of `source` has in the code for a processor with them.
fn vectors(source: []const u8) !usize {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    errdefer std.debug.print("{s}\nfault {?s}\n", .{ source, product.fault });
    const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ let x=[9u8,8,7,6]; kept(&x,3) as i32 }";
    try compile.single(a, try std.mem.concat(a, u8, &.{ library, source, entry }), null, &product);
    _ = try opt.optimizeModule(a, &product.module);
    for (product.module.functions.items) |*f| {
        if (f.attrs.inlining != .never) continue;
        const lowered = try opt.lowerLoops(a, f);
        const g = if (lowered.function) |*g| g else f;
        var count: usize = 0;
        for (g.insts.items(.op)) |op| count += @intFromBool(op == .v128 or op == .vector);
        return count;
    }
    return error.NoFunction;
}

test "rust.loops a search and a count in the plain form read many bytes at a time" {
    const sources = [_][]const u8{
        "#[inline(never)] fn kept(b:&[u8],at:usize)->usize{ skip_while(b, at, |b| b != 0x1b) }",
        "#[inline(never)] fn kept(b:&[u8],at:usize)->usize{ skip_while(b, 1, |b| b != 0x07 && b != 0x1b) }",
        "#[inline(never)] fn kept(b:&[u8],at:usize)->usize{ let w=at as u8; skip_while(b, 0, |b| !(b < 0x20 || b == 0x5c || b == w)) }",
        "#[inline(never)] fn kept(b:&[u8],_:usize)->usize{ let mut n=0usize; let mut s=Steps{x:b,i:0}; loop { match s.next() { Maybe::Some(x)=>{ n += (*x == 10) as usize; } Maybe::None=>{ return n; } } } }",
        "#[inline(never)] fn kept(b:&[u8],want:usize)->usize{ let mut n=0usize; let mut i=0usize; let w=want as u8; while i<b.len() { if b[i]==w { n+=1; } i+=1; } n }",
        "#[inline(never)] fn kept(b:&[u8],want:usize)->usize{ let mut n=0usize; let w=want as u8; let mut s=Walk::of(b); loop { match s.next() { Maybe::Some(x)=>{ n += (*x == w) as usize; } Maybe::None=>{ return n; } } } }",
        "#[inline(never)] fn kept(b:&[u8],want:usize)->usize{ let mut n=0usize; let w=want as u8; let mut s=Walk::of(b); loop { match s.next() { Maybe::Some(x)=>{ if *x == w {return n;} n += 1; } Maybe::None=>{ return n; } } } }",
    };
    for (sources) |s| {
        errdefer std.debug.print("{s}\n", .{s});
        try std.testing.expect(try vectors(s) != 0);
    }
    // Not all bytes that pass can be told from the bytes alone.
    try std.testing.expectEqual(0, try vectors("#[inline(never)] fn kept(b:&[u8],at:usize)->usize{ let mut n=at; let mut i=0usize; while i<b.len() && (b[i] as usize) < n { n = b[i] as usize + 1; i+=1; } i }"));
}

test "rust.loops a walk by addresses gives what it did for every length" {
    const source =
        \\impl Copy for u32 {} impl Copy for u64 {}
        \\#[inline(never)] fn count(b:&[u8],n:usize,w:u8)->usize{ let mut s=Walk::to(b,n); let mut c=0usize; loop { match s.next() { Maybe::Some(x)=>{ c += (*x == w) as usize; } Maybe::None=>{ return c; } } } }
        \\#[inline(never)] fn place(b:&[u8],n:usize,w:u8)->usize{ let mut s=Walk::to(b,n); let mut c=0usize; loop { match s.next() { Maybe::Some(x)=>{ if *x == w { return c; } c += 1; } Maybe::None=>{ return c; } } } }
        \\#[inline(never)] fn sum(b:&[u32],n:usize)->u64{ let mut s=Walk::to(b,n); let mut c=0u64; loop { match s.next() { Maybe::Some(x)=>{ c += *x as u64; } Maybe::None=>{ return c; } } } }
        \\#[inline(never)] fn above(b:&[u64],n:usize,w:u64)->usize{ let mut s=Walk::to(b,n); let mut c=0usize; loop { match s.next() { Maybe::Some(x)=>{ if *x > w { return c; } c += 1; } Maybe::None=>{ return c; } } } }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let mut b=[200u8;150]; let mut w=[0u32;150]; let mut d=[0u64;150]; let mut i=0usize;
        \\    while i<150 { if i%3==0 { b[i]=10; } w[i]=i as u32 + 4294967000; d[i]=i as u64; i+=1; }
        \\    let mut n=0usize;
        \\    while n<=150 {
        \\        if count(&b,n,10) != (n+2)/3 || count(&b,n,200) != n-(n+2)/3 || count(&b,n,7) != 0 { return 1; }
        \\        if place(&b,n,7) != n || place(&b,n,200) != (if n<1 {n} else {1}) { return 2; }
        \\        let k=n as u64; if sum(&w,n) != k*4294967000 + (if n==0 {0} else {k*(k-1)/2}) { return 3; }
        \\        if above(&d,n,40) != (if n<41 {n} else {41}) { return 4; }
        \\        n+=1;
        \\    }
        \\    0
        \\}
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    errdefer std.debug.print("fault {?s}\n", .{product.fault});
    try compile.single(a, library ++ source, null, &product);
    try @import("../../codegen/tests/calling.zig").optimize(a, &product.module);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &product.module);
    defer code.deinit();
    try std.testing.expectEqual(0, (try code.getFn(*const fn () callconv(.c) i32, product.entry))());
}
