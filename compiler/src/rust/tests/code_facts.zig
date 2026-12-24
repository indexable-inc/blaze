//! What the front end proved and hands to the optimizer. Each fact has a program that needs it and one that lacks it.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const mono = @import("../mono/mod.zig");
const t = std.testing;

const items = @import("programs.zig").items ++
    \\#[lang="copy"] trait Copy {}
    \\#[lang="drop"] trait Drop {}
    \\enum Maybe<T>{No,Yes(T)} enum Three{A,B,C}
    \\
;

/// The code of `probe` as the front end writes it. It is the first function that `main` calls.
fn probe(a: std.mem.Allocator, source: []const u8) !*const ssa.Function {
    return probeIn(a, .rust2024, source);
}
fn probeIn(a: std.mem.Allocator, edition: @import("../ids.zig").Edition, source: []const u8) !*const ssa.Function {
    const product = try a.create(mono.Product);
    product.* = .{};
    try @import("../compile.zig").singleEdition(a, try std.mem.concat(a, u8, &.{ items, source }), null, product, edition);
    return &product.module.functions.items[1];
}

fn count(f: *const ssa.Function, op: ssa.Op) usize {
    return std.mem.countScalar(ssa.Op, f.insts.items(.op), op);
}

test "rust.code facts a match over every variant tests one variant less" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const main = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{";
    const reference = try probe(a, "fn probe(x:Maybe<&i32>)->i32{match x{Maybe::Yes(p)=>*p,Maybe::No=>3}}" ++ main ++ "probe(Maybe::Yes(&37))}");
    try t.expectEqual(1, count(reference, .branch));
    // The tag of a reference is its test against null, and no number is made of it.
    try t.expectEqual(0, count(reference, .select));
    const three = try probe(a, "fn probe(x:Three)->i32{match x{Three::A=>1,Three::B=>2,Three::C=>3}}" ++ main ++ "probe(Three::A)+probe(Three::B)+probe(Three::C)}");
    try t.expectEqual(2, count(three, .branch));
    // Without `_` the type would have other values. With it, every value that is written has its test.
    const open = try probe(a, "fn probe(x:i32)->i32{match x{1=>1,2=>2,_=>3}}" ++ main ++ "probe(1)+probe(2)+probe(9)}");
    try t.expectEqual(2, count(open, .branch));
    // A claim that there is no other value is no proof.
    const claimed = try probe(a, "#[rustc_intrinsic] const unsafe fn unreachable()->!; fn probe(x:i32)->i32{match x{1=>1,2=>2,_=>unsafe{unreachable()}}}" ++ main ++ "probe(1)+probe(2)}");
    try t.expectEqual(2, count(claimed, .branch));
}

test "rust.code facts one part of a constant table is read where the table lies" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const table = "#[lang=\"panic_bounds_check\"] fn bounds(_:usize,_:usize)->!{loop{}} const T:[u64;32]=[7;32]; #[unsafe(no_mangle)] pub extern \"C\" fn main(n:i32,_:*const u8)->i32{probe(n as usize) as i32} ";
    for ([_]struct { []const u8, bool }{
        .{ "fn probe(i:usize)->u64{T[i]}", false },
        .{ "fn probe(i:usize)->u64{let x=T[i]; x+T[3]}", false },
        .{ "fn probe(i:usize)->u64{match T[i] {7=>1,_=>2}}", false },
        .{ "fn probe(i:usize)->u64{[7;32][i]}", false },
        // Each of these writes to a table of its own.
        .{ "fn probe(i:usize)->u64{T[i]=9; 1}", true },
        .{ "fn probe(i:usize)->u64{let r=&mut T[i]; *r+=1; *r}", true },
        .{ "fn probe(i:usize)->u64{let mut t=T; t[i]=9; t[1]}", true },
    }) |case| {
        const f = try probe(a, try std.mem.concat(a, u8, &.{ table, case[0] }));
        var copied = false;
        for (f.insts.items(.op), f.insts.items(.lhs)) |op, size| copied = copied or op == .stack_alloc and size >= 256;
        try t.expectEqual(case[1], copied);
    }
}

test "rust.code facts a unique borrow is alone unless its target must not move, and a slice has its length beside it" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const f = try probe(a,
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang="coerce_unsized"] trait CoerceUnsized<T>{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'a T{}
        \\#[lang="unpin"] auto trait Unpin{} struct Two{a:u64,b:u64} struct Pinned{a:u64} impl !Unpin for Pinned{}
        \\fn call(){} fn probe(x:&mut Two,y:&mut Pinned,z:&Two,w:&mut [u64],v:&[u32])->u64{x.a=1;y.a=2;call();z.b}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let mut x=Two{a:0,b:0};let mut y=Pinned{a:0};let z=Two{a:0,b:3};probe(&mut x,&mut y,&z,&mut [],&[]) as i32
        \\}
    );
    // The words are x, y, z, w and its length, v and its length.
    try t.expectEqual(0b0001001, f.param_noalias_mask);
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op != .param) continue;
        const proof = f.borrow(@intCast(i)) orelse {
            try t.expect(x.aux == 4 or x.aux == 6);
            continue;
        };
        try t.expectEqual(x.aux == 3 or x.aux == 5, proof.counted);
        try t.expectEqual(@as(u8, switch (x.aux) {
            3, 1 => 8,
            5 => 4,
            else => 16,
        }), proof.bytes);
        try t.expectEqual(@as(u64, if (proof.counted) 0 else proof.bytes), proof.whole());
    }
}

test "rust.code facts a struct that is nothing but a unique borrow is one" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const f = try probe(arena.allocator(),
        \\#[lang="unpin"] auto trait Unpin{} #[lang="manually_drop"] struct Keep<T>(T); struct Two{a:u64,b:u64} struct Pinned{a:u64} impl !Unpin for Pinned{}
        \\union Raw<'a>{some:&'a Two,none:()} struct Mark; struct Cursor<'a>{two:&'a mut Two,mark:Mark} struct Around<'a>{inner:Cursor<'a>} struct Still<'a>{p:&'a mut Pinned}
        \\fn call(){} fn probe(x:Cursor<'_>,y:Around<'_>,z:Still<'_>,w:Keep<&mut Two>,v:&Two,o:Maybe<Cursor<'_>>,u:Raw<'_>)->u64{x.two.a=1;y.inner.two.a=2;z.p.a=3;call();w.0.b+v.a+match o{Maybe::Yes(o)=>o.two.b,Maybe::No=>4}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let mut x=Two{a:0,b:0};let mut y=Two{a:0,b:0};let mut z=Pinned{a:0};let mut w=Two{a:0,b:3};let v=Two{a:0,b:0};
        \\    probe(Cursor{two:&mut x,mark:Mark},Around{inner:Cursor{two:&mut y,mark:Mark}},Still{p:&mut z},Keep(&mut w),&v,Maybe::No,Raw{none:()}) as i32
        \\}
    );
    try t.expectEqual(0b00011, f.param_noalias_mask);
    for (0..2) |k| {
        const at = for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] == .param and f.insts.items(.aux)[i] == k) break i;
        } else return error.NoParameter;
        try t.expectEqual(16, f.borrow(@intCast(at)).?.bytes);
    }
    // The last two are words around a reference as well, but here they hold none.
    for (5..7) |k| {
        const at = for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] == .param and f.insts.items(.aux)[i] == k) break i;
        } else return error.NoParameter;
        try t.expectEqual(null, f.borrow(@intCast(at)));
    }
    // No body names what is behind it, so nothing else asks for its size.
    const only = try probe(arena.allocator(),
        \\#[lang="unpin"] auto trait Unpin{} struct Far{a:u64,b:u64,c:u64} struct Cursor<'a>{far:&'a mut Far} fn use_up(x:Cursor<'_>)->u64{0} fn probe(x:Cursor<'_>)->u64{use_up(x)}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{let f:fn(Cursor<'_>)->u64=probe;(f as usize==0) as i32}
    );
    const at = std.mem.findScalar(ssa.Op, only.insts.items(.op), .param).?;
    try t.expect(only.borrow(@intCast(at)).?.exclusive);
    try t.expectEqual(24, only.borrow(@intCast(at)).?.bytes);
}

/// The ways that the front end proved are never taken.
fn proofs(f: *const ssa.Function) usize {
    var n: usize = 0;
    for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| n += @intFromBool(op == .trap and aux == ssa.proved_away);
    return n;
}

test "rust.code facts only a proved condition on a result reaches the optimizer" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const caller = "#[lang=\"panic\"] fn failed(_:&'static str)->!{loop{}} fn probe(x:u64,y:u64)->u64{low(x,y)} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{probe(37,5) as i32}";
    for ([_]struct { []const u8, usize }{
        .{ "#[blaze::ensures(|out| *out < 16)] fn low(x:u64,y:u64)->u64{x&15}", 1 },
        .{ "#[blaze::ensures(|out| *out <= y)] fn low(x:u64,y:u64)->u64{if x<y {x} else {y}}", 1 },
        // Nobody says it, it is not so, or it was only tried.
        .{ "fn low(x:u64,y:u64)->u64{x&15}", 0 },
        .{ "#[blaze::ensures(|out| *out < 16)] fn low(x:u64,y:u64)->u64{x&31}", 0 },
        .{ "#[blaze::ensures(|out| *out < 2)] fn low(x:u64,y:u64)->u64{let z=x&255;(z*z)&3}", 0 },
        // The parameter no longer holds what the caller passed.
        .{ "#[blaze::ensures(|out| *out <= y)] fn low(x:u64,mut y:u64)->u64{y=x;x}", 0 },
        // The callee checks this one itself, whoever calls.
        .{ "#[blaze::requires(x < 99)] fn low(x:u64,y:u64)->u64{x}", 0 },
        // What a check of the body establishes counts. An older edition keeps the check and the fact.
        .{ "#[blaze::ensures(|out| *out <= y)] fn low(x:u64,y:u64)->u64{let mut n=0;while n<y {if n==x {return n;} n+=1;} n}", 1 },
    }) |row| for ([_]@import("../ids.zig").Edition{ .blaze, .rust2024 }) |edition| {
        const f = try probeIn(a, edition, try std.mem.concat(a, u8, &.{ caller, row[0] }));
        t.expectEqual(row[1], proofs(f)) catch |err| {
            std.debug.print("{t}: {s}\n", .{ edition, row[0] });
            return err;
        };
    };
}

test "rust.code facts the tag of an enum is below its number of variants" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const main = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{";
    for ([_]struct { []const u8, ?u32 }{
        .{ "fn probe(x:&Three)->i32{*x as i32} impl Copy for Three{}" ++ main ++ "probe(&Three::C)}", 3 },
        .{ "#[repr(u8)] enum Far{A=3,B=40} impl Copy for Far{} fn probe(x:&Far)->i32{*x as i32}" ++ main ++ "probe(&Far::B)}", 41 },
        // The width of the tag says as much, or a sign makes the numbers large.
        .{ "#[repr(u8)] enum Whole{A=3,B=255} impl Copy for Whole{} fn probe(x:&Whole)->i32{*x as i32}" ++ main ++ "probe(&Whole::B)}", null },
        .{ "#[repr(i8)] enum Below{A= -1,B=2} impl Copy for Below{} fn probe(x:&Below)->i32{*x as i32}" ++ main ++ "probe(&Below::B)}", null },
        // Nobody says what an ordinary byte is.
        .{ "fn probe(x:&u8)->i32{*x as i32}" ++ main ++ "probe(&2)}", null },
    }) |row| {
        const f = try probe(a, row[0]);
        const said: ?u32 = for (0..f.insts.len) |i| {
            const known = ssa.Known.decode(f.insts.get(i)) orelse continue;
            if (known.below != 0) break known.below;
        } else null;
        t.expectEqual(row[1], said) catch |err| {
            std.debug.print("{s}\n", .{row[0]});
            return err;
        };
    }
}

test "rust.code facts the length of a slice in memory is at most what half of memory holds" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const half = std.math.maxInt(i64);
    const main = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{";
    for ([_]struct { []const u8, ?u64 }{
        .{ "struct Piece<'a>{of:&'a [u8]} fn probe(x:&Piece<'_>)->usize{len(x.of)}" ++ main ++ "probe(&Piece{of:&[1,2]}) as i32}", half },
        .{ "struct Piece<'a>{of:&'a [u64]} fn probe(x:&Piece<'_>)->usize{len(x.of)}" ++ main ++ "probe(&Piece{of:&[1,2]}) as i32}", half / 8 },
        // Elements without bytes take no room, so there may be any number of them, and nobody checks a raw pointer.
        .{ "struct Piece<'a>{of:&'a [()]} fn probe(x:&Piece<'_>)->usize{len(x.of)}" ++ main ++ "probe(&Piece{of:&[(),()]}) as i32}", null },
        .{ "struct Piece{of:*const [u8]} fn probe(x:&Piece)->usize{len(x.of)}" ++ main ++ "probe(&Piece{of:&[1,2]}) as i32}", null },
    }) |row| {
        const f = try probe(a, try std.mem.concat(a, u8, &.{ "#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M; fn len<T>(x:*const [T])->usize{ptr_metadata(x)} ", row[0] }));
        const said: ?u64 = for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] != .load64) continue;
            const known = ssa.Known.decode(f.insts.get(i)) orelse continue;
            if (known.below != 0) break known.greatest();
        } else null;
        errdefer std.debug.print("{s}\n", .{row[0]});
        if (row[1]) |most| {
            // A bound that has no place of its own is the next one above it.
            try t.expect(said != null and said.? >= most and said.? - most <= most / 16384);
        } else try t.expectEqual(null, said);
    }
}

test "rust.code facts a load says which values its type leaves free" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const before =
        \\#[rustc_builtin_macro(pattern_type)] macro_rules! ranged {($($t:tt)*)=>{}} #[rustc_intrinsic] const unsafe fn transmute<A,B>(x:A)->B;
        \\struct Room(ranged!(usize is 0..=0x7fff_ffff_ffff_ffff)); impl Copy for Room{}
        \\struct Some_(ranged!(usize is 1..)); impl Copy for Some_{} struct Any(usize); impl Copy for Any{} union Either{a:Room,b:usize}
        \\struct Holds<T>{at:usize,held:T} impl<'a> Copy for Maybe<&'a i32>{}
        \\
    ;
    const main = " #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{";
    for ([_]struct { []const u8, ?ssa.Known }{
        .{ "fn probe(x:&Holds<Room>)->usize{unsafe{transmute(x.held)}}" ++ main ++ "probe(&Holds{at:1,held:unsafe{transmute(2usize)}}) as i32}", .upTo(std.math.maxInt(i64)) },
        .{ "fn probe(x:&Holds<Some_>)->usize{unsafe{transmute(x.held)}}" ++ main ++ "probe(&Holds{at:1,held:unsafe{transmute(2usize)}}) as i32}", .{ .nonzero = true } },
        .{ "fn probe<'a>(x:&Holds<&'a i32>)->&'a i32{x.held}" ++ main ++ "*probe(&Holds{at:1,held:&2})}", .{ .nonzero = true } },
        // Every word is a value of these.
        .{ "fn probe(x:&Holds<Any>)->usize{unsafe{transmute(x.held)}}" ++ main ++ "probe(&Holds{at:1,held:Any(2)}) as i32}", null },
        .{ "fn probe(x:&Holds<*const i32>)->*const i32{x.held}" ++ main ++ "unsafe{*probe(&Holds{at:1,held:&2})}}", null },
        // The gap holds `No`, or the other field was written.
        .{ "fn probe<'a>(x:&Holds<Maybe<&'a i32>>)->usize{unsafe{transmute(x.held)}}" ++ main ++ "probe(&Holds{at:1,held:Maybe::No}) as i32}", null },
        .{ "fn probe(x:&Holds<Either>)->usize{unsafe{x.held.b}}" ++ main ++ "probe(&Holds{at:1,held:Either{b:2}}) as i32}", null },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[0]});
        const f = try probe(a, try std.mem.concat(a, u8, &.{ before, row[0] }));
        const found: ?ssa.Known = for (0..f.insts.len) |i| {
            if (f.insts.items(.op)[i] == .load64) if (ssa.Known.decode(f.insts.get(i))) |known| break known;
        } else null;
        try t.expectEqual(row[1], found);
        try t.expect(count(f, .load64) != 0);
    }
}
