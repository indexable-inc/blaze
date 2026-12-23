const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const iter = @import("../../mono/slice_iteration.zig");
test "rust.mono slice iteration requires a library iterator and a closed map" {
    const mono = @import("../../mono/mod.zig");
    const source = @import("../programs.zig").items ++
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized{}
        \\#[lang="coerce_unsized"] trait CoerceUnsized<T>{}
        \\impl<'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a mut U> for &'a mut T{}
        \\#[lang="Option"] enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)}
        \\#[lang="iterator"] trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>;}
        \\trait IntoIterator{type Iter:Iterator; #[lang="into_iter"] fn into_iter(self)->Self::Iter;}
        \\struct IterMut<'a>(&'a mut u8,*mut u8,());
        \\impl<'a> IntoIterator for &'a mut [u8]{type Iter=IterMut<'a>; fn into_iter(self)->IterMut<'a>{loop{}}}
        \\impl<'a> Iterator for IterMut<'a>{type Item=&'a mut u8;fn next(&mut self)->Option<Self::Item>{Option::None}}
        \\fn flip(x:&mut [u8],mask:u8){for p in x{*p^=mask;}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{let mut x=[1u8;1];flip(&mut x,7);0}
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    try @import("../../compile.zig").single(a, source, null, &product);
    // The local iterator never yields. Its identical call site must survive.
    for (product.module.functions.items) |*f| {
        const m = iter.match(f) catch continue;
        try std.testing.expectEqual(ssa.Op.bit_xor, m.op);
        const ops = f.insts.items(.op);
        const store = std.mem.findScalar(ssa.Op, ops, .store8).?;
        f.insts.items(.aux)[store] = 1;
        try std.testing.expectError(error.Mismatch, iter.match(f));
        f.* = try iter.counted(a, f, m.op);
        const view = try @import("../../../codegen/native.zig").prepare(a, a, &product.module);
        for (view.functions.items) |*g| {
            try @import("../../../ir/opt/validate.zig").validateFunc(a, g, &view);
            for (g.insts.items(.op), g.insts.items(.aux)) |op, aux| {
                if (op == .syscall and ssa.VectorOp.decode(aux) == .vstore128) return;
            }
        }
        return error.MissingVectorStore;
    }
    return error.MissingIterator;
}
