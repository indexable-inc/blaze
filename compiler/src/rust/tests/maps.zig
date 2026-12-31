const std = @import("std");
const testing = std.testing;

/// Whether loops write with vectors, which they do on a target that has them in the IR.
fn wide(f: *const @import("../../ir/ssa/mod.zig").Function) bool {
    return std.mem.findScalar(@import("../../ir/ssa/mod.zig").Op, f.insts.items(.op), .store128) != null;
}

const host_vectors = @import("../../codegen/executable.zig").host_vectors;

test "rust.mono adjacent byte maps keep their order in vectors" {
    const native = @import("../../codegen/native.zig");
    const mono = @import("../mono/mod.zig");
    const compile = @import("../compile.zig");
    const source = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
        \\#[lang="panic_const_add_overflow"] fn overflow()->!{loop{}}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{}
        \\#[lang="coerce_unsized"] trait CoerceUnsized<T>{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T{}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\impl<T> [T] { #[inline] fn len(&self)->usize{ptr_metadata(self as *const [T])} }
        \\#[rustc_inherit_overflow_checks]
        \\fn flip(x:&mut [u8], mask:u8){let mut i=0usize;while i<x.len(){x[i]^=mask;i+=1;} i=0;while i<x.len(){x[i]|=5;i+=1;}}
        \\fn chain(x:&mut [u8], mask:u8){
        \\    let mut i=0usize;while i<x.len(){x[i]^=mask;i+=1;}
        \\    i=0;while i<x.len(){x[i]|=5;i+=1;}
        \\    i=0;while i<x.len(){x[i]&=31;i+=1;}
        \\}
        \\fn barrier(x:&mut [u8]){let mut i=0usize;while i<x.len(){x[i]^=1;i+=1;}x[0]=8;i=0;while i<x.len(){x[i]|=2;i+=1;}}
        \\fn prefix(x:&mut [u8],n:usize){let mut i=0usize;while i<x.len(){x[i]^=1;i+=1;}i=0;while i<n{x[i]|=8;i+=1;}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let mut x=[0u8;49];flip(&mut x,33);
        \\    let mut i=0usize;while i<49{if x[i]!=37{return 0;}i+=1;}
        \\    barrier(&mut x);if x[0]!=10 || x[48]!=38{return 0;}
        \\    prefix(&mut x,1);if x[0]!=11 || x[48]!=39{return 0;}
        \\    chain(&mut x,7);if x[0]!=13{return 0;}
        \\    i=1;while i<49{if x[i]!=5{return 0;}i+=1;} 37
        \\}
    ;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{ .cfg_flags = &.{"overflow_checks"} };
    try compile.single(a, source, null, &product);
    const view = try native.prepare(a, a, &product.module);
    var maps = false;
    for (view.functions.items) |*f| {
        try @import("../../ir/ssa/mod.zig").validateFunc(a, f, &view);
        maps = maps or wide(f);
    }
    try testing.expectEqual(host_vectors, maps);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
    try testing.expectEqual(37, run());
}

test "rust.mono exclusive array output vectorizes a separate input" {
    const source = @import("programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_bounds_check"] fn bounds(_:usize,_:usize)->!{loop{}}
        \\#[lang="panic_const_add_overflow"] fn overflow()->!{loop{}}
        \\fn transform(src:&[u8;49],dst:&mut [u8;49]){let mut i=0usize;while i<49{dst[i]=src[i]^31;i+=1;}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{
        \\    let x=[7u8;49];let mut y=[0u8;49];transform(&x,&mut y);
        \\    let mut i=0usize;while i<49{if y[i]!=24{return 0;}i+=1;} 24
        \\}
    ;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: @import("../mono/mod.zig").Product = .{};
    try @import("../compile.zig").single(a, source, null, &product);
    const view = try @import("../../codegen/native.zig").prepare(a, a, &product.module);
    const proved = for (view.functions.items, 0..) |*f, i| {
        try @import("../../ir/ssa/mod.zig").validateFunc(a, f, &view);
        if (f.param_noalias_mask == 2) break i;
    } else return error.NoProof;
    try testing.expectEqual(host_vectors, wide(&view.functions.items[proved]));
    // Without the proof the same loads may overlap the stores by one byte, so the groups have to ask first.
    for (product.module.functions.items) |*f| f.param_noalias_mask = 0;
    const unknown = try @import("../../codegen/native.zig").prepare(a, a, &product.module);
    try testing.expectEqual(host_vectors, wide(&unknown.functions.items[proved]));
    if (host_vectors) {
        try testing.expect(unknown.functions.items[proved].insts.len > view.functions.items[proved].insts.len);
    }
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
    try testing.expectEqual(24, run());
}
