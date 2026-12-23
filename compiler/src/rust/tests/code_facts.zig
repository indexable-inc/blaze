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
    const product = try a.create(mono.Product);
    product.* = .{};
    try @import("../compile.zig").single(a, try std.mem.concat(a, u8, &.{ items, source }), null, product);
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
