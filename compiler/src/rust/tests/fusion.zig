const std = @import("std");
test "rust.mono adjacent byte maps fuse" {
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
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    try compile.single(a, source, null, &product);
    const view = try native.prepare(a, a, &product.module);
    var maps: usize = 0;
    const ssa = @import("../../ir/ssa/mod.zig");
    for (view.functions.items) |*f| {
        try @import("../../ir/opt/validate.zig").validateFunc(a, f, &view);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .vector and ssa.VectorOp.decode(aux) == .vstore128) maps += 1;
        }
    }
    try std.testing.expectEqual(2, maps);
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
    try std.testing.expectEqual(37, run());
}

test "rust.mono exclusive array output vectorizes a separate input" {
    const ssa = @import("../../ir/ssa/mod.zig");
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
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: @import("../mono/mod.zig").Product = .{};
    try @import("../compile.zig").single(a, source, null, &product);
    const view = try @import("../../codegen/native.zig").prepare(a, a, &product.module);
    var stores: usize = 0;
    for (view.functions.items) |*f| {
        try @import("../../ir/opt/validate.zig").validateFunc(a, f, &view);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .vector and ssa.VectorOp.decode(aux) == .vstore128) {
                try std.testing.expectEqual(2, f.param_noalias_mask);
                stores += 1;
            }
        }
    }
    try std.testing.expectEqual(1, stores);
    // Without the proof the same loads may overlap the stores by one byte.
    for (product.module.functions.items) |*f| f.param_noalias_mask = 0;
    const unknown = try @import("../../codegen/native.zig").prepare(a, a, &product.module);
    for (unknown.functions.items) |*f| {
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            try std.testing.expect(op != .vector or ssa.VectorOp.decode(aux) != .vstore128);
        }
    }
    var code = try @import("../../codegen/tests/calling.zig").publish(a, &view);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, product.entry);
    try std.testing.expectEqual(24, run());
}
