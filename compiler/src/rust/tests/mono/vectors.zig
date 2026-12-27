const std = @import("std");
const Io = std.Io;
const debug = std.debug;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

/// Without an instruction, a conversion of a half calls a routine that an x86-64 Mac passes a half another way
/// (`ir/ssa/convention.zig`), and a fused sum of doubles has no code.
const fused_halves = @import("builtin").cpu.arch == .aarch64;

test "rust.code vector lanes, instructions and the evaluator agree" {
    const dispatch = @import("../programs.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\struct I<const N:usize>([u32;N]);
        \\const fn one(a:[u64;1])->u64{a[0]}
        \\const fn two(a:[u64;2])->u64{a[0]^(a[1]<<1)^(a[1]>>63)}
        \\const fn four(a:[u64;4])->u64{a[0]^(a[1]<<1)^(a[1]>>63)^(a[2]<<2)^(a[2]>>62)^(a[3]<<3)^(a[3]>>61)}
        \\
    ;
    // Lanes at the edges of every width, some equal in both inputs.
    const inputs = [2][]const u8{
        "0x80ff7f0001fe8081u64,0x7fffffff80000000u64,0x0102030405060708u64,0xfffffffffffffffeu64",
        "0x80017f00ff028180u64,0x7fffffff7fffffffu64,0x0107030a05000708u64,0x0000000100000002u64",
    };
    // Ordinary numbers for floats: exact, so both sides round alike.
    const floats = [2][]const u8{
        "3.5,-2.0,0.0,1024.0,-0.0,7.0,100.0,-9.25,2.5,-3.5,0.5,-0.5,12.75,1023.5,-6.0,1.0",
        "0.5,-2.0,4.0,-3.0,8.0,7.0,-1.0,2.0,-0.5,4.0,2.0,0.25,16.0,-1.0,8.0,1.0",
    };
    var failed: usize = 0;
    const Case = struct {
        ops: []const u8,
        types: []const u8,
        sizes: []const u32 = &.{ 8, 16, 32 },
        form: enum { three, two, one, mask, count } = .two,
    };
    for ([_]Case{
        .{ .ops = "add sub mul and or xor saturating_add saturating_sub", .types = "u8 i8 u16 i16 u32 i32 u64 i64" },
        .{ .ops = "eq ne lt le gt ge", .types = "u8 i8 u16 i16 u32 i32 u64 i64", .form = .mask },
        .{ .ops = "neg bswap bitreverse", .types = "i8 i16 i32 i64", .form = .one, .sizes = &.{16} },
        .{ .ops = "ctlz cttz ctpop", .types = "u8 u16 i32 u64", .form = .one, .sizes = &.{16} },
        .{ .ops = "add sub mul div", .types = "f16 f32 f64" },
        .{ .ops = "eq ne lt le gt ge", .types = "f32 f64", .form = .mask, .sizes = &.{16} },
        .{ .ops = "neg fabs", .types = "f16 f32 f64", .form = .one },
        .{ .ops = "trunc floor ceil round round_ties_even", .types = "f16 f32 f64", .form = .one },
        .{ .ops = "fma", .types = "f16 f32", .form = .three },
        .{ .ops = "relaxed_fma", .types = "f16 f32 f64", .form = .three },
        .{ .ops = "bitmask", .types = "i8 u8", .form = .count, .sizes = &.{ 8, 16, 32 } },
    }) |case| {
        var types = mem.tokenizeScalar(u8, case.types, ' ');
        while (types.next()) |t| {
            for (case.sizes) |size| {
                if (mem.eql(u8, t, "f16") and !fused_halves) continue;
                const float = t[0] == 'f';
                const width = try fmt.parseInt(u32, t[1..], 10) / 8;
                const n = size / width;
                var text: Io.Writer.Allocating = .init(a);
                const w = &text.writer;
                try w.writeAll(prelude);
                var ops = mem.tokenizeScalar(u8, case.ops, ' ');
                var body: Io.Writer.Allocating = .init(a);
                var count: u32 = 0;
                while (ops.next()) |op| : (count += 1) {
                    const mask = try fmt.allocPrint(a, "S<i{d},{d}>", .{ width * 8, n });
                    const vector = try fmt.allocPrint(a, "S<{s},{d}>", .{ t, n });
                    switch (case.form) {
                        .three => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T>(x:T,y:T,z:T)->T;", .{op}),
                        .two => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T>(x:T,y:T)->T;", .{op}),
                        .one => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T>(x:T)->T;", .{op}),
                        .mask => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T,U>(x:T,y:T)->U;", .{op}),
                        .count => try w.print("#[rustc_intrinsic] const unsafe fn simd_{s}<T,U>(x:T)->U;", .{op}),
                    }
                    const digest = if (size == 8) "one" else if (size == 16) "two" else "four";
                    const args = if (case.form == .three)
                        "x,y,x"
                    else if (case.form == .two or case.form == .mask)
                        "x,y"
                    else
                        "x";
                    if (case.form == .count)
                        try body.writer.print(
                            "let v:u{d}=unsafe{{simd_{s}::<{s},u{d}>(x)}}; h=(h<<7)^(h>>57)^(v as u64);",
                            .{ n, op, vector, n },
                        )
                    else
                        try body.writer.print(
                            "let v:{s}=unsafe{{simd_{s}({s})}}; h=(h<<7)^(h>>57)^{s}(unsafe{{transmute(v)}});",
                            .{ if (case.form == .mask) mask else vector, op, args, digest },
                        );
                }
                try w.writeAll("const fn run()->u64{let mut h=0u64;");
                for ("xy", if (float) floats else inputs) |name, all| {
                    var it = mem.splitScalar(u8, all, ',');
                    try w.print("let {c}:S<{s},{d}>=", .{ name, t, n });
                    if (float) try w.writeAll("S([") else try w.writeAll("unsafe{transmute([");
                    for (0..if (float) n else size / 8) |_| try w.print("{s},", .{it.next().?});
                    try w.writeAll(if (float) "]);" else "])};");
                }
                try w.print(
                    "{s} h}} const K:u64=run(); fn f()->i32{{if run()==K {{37}} else {{0}}}} ",
                    .{body.written()},
                );
                dispatch.expectSource(text.written(), 37) catch |err| {
                    debug.print("vector case {t}: {s} of {s} in {d} bytes\n", .{ err, case.ops, t, size });
                    failed += 1;
                };
            }
        }
    }
    try testing.expectEqual(0, failed);
}

test "rust.code masks, choices, folds, shifts and wider lanes agree with the evaluator" {
    const dispatch = @import("../programs.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\#[rustc_intrinsic] const unsafe fn simd_lt<T,U>(x:T,y:T)->U; #[rustc_intrinsic] const unsafe fn simd_ge<T,U>(x:T,y:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_eq<T,U>(x:T,y:T)->U; #[rustc_intrinsic] const unsafe fn simd_or<T>(x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_xor<T>(x:T,y:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_select<M,T>(m:M,x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_cast<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_any<T>(x:T)->bool; #[rustc_intrinsic] const unsafe fn simd_reduce_all<T>(x:T)->bool;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_add_unordered<T,U>(x:T)->U; #[rustc_intrinsic] const unsafe fn simd_reduce_mul_unordered<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_and<T,U>(x:T)->U; #[rustc_intrinsic] const unsafe fn simd_reduce_or<T,U>(x:T)->U; #[rustc_intrinsic] const unsafe fn simd_reduce_xor<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_and<T>(x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_shl<T>(x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_shr<T>(x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_splat<T,U>(x:U)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_min<T,U>(x:T)->U; #[rustc_intrinsic] const unsafe fn simd_reduce_max<T,U>(x:T)->U;
        \\
    ;
    // Some lanes are equal, some are zero, and only the first and the last lanes of `y` are above those of `x`.
    const inputs = [2][]const u8{
        "0x80ff7f0001fe8081u64,0x7fffffff80000000u64,0x0102030405060708u64,0x05fffffffffffffeu64",
        "0x80017f00ff028183u64,0x7fffffff7fffffffu64,0x0107030a05000708u64,0x7000000100000002u64",
    };
    var failed: usize = 0;
    for ([_][]const u8{ "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64" }) |t| {
        for ([_]u32{ 4, 8, 16, 32 }) |size| {
            const bits = try fmt.parseInt(u32, t[1..], 10);
            const n = size * 8 / bits;
            if (n < 2 or size == 4 and bits == 64) continue;
            var text: Io.Writer.Allocating = .init(a);
            const w = &text.writer;
            const words = @max(1, size / 8);
            try w.print(
                "{s} type V=S<{s},{d}>; type M=S<i{d},{d}>; const fn run()->u64{{unsafe{{let mut h=0u64; let mut i;",
                .{ prelude, t, n, bits, n },
            );
            for ("xy", inputs) |name, all| {
                var it = mem.splitScalar(u8, all, ',');
                try w.print("let {c}:V=transmute([", .{name});
                for (0..words) |_| try w.print("({s}) as u{d},", .{ it.next().?, @min(64, size * 8) });
                try w.writeAll("]);");
            }
            try w.writeAll(
                "let m:M=simd_lt(x,y); let ge:M=simd_ge(x,y); let none:M=simd_xor(m,m); let every:M=simd_or(m,ge); let raw:M=transmute(x);",
            );
            for ([_][]const u8{ "m", "ge", "none", "every", "raw" }) |mask| {
                try w.print(
                    "h=(h<<2)^(h>>62)^(simd_reduce_any({0s}) as u64)^((simd_reduce_all({0s}) as u64)<<1);",
                    .{mask},
                );
                try w.print(
                    "let c:V=simd_select({s},x,y); i=0; while i<{d} {{h=(h<<7)^(h>>57)^(c.0[i] as u64); i+=1}}",
                    .{ mask, n },
                );
            }
            for ([_][]const u8{ "add_unordered", "mul_unordered", "and", "or", "xor", "min", "max" }) |op|
                try w.print(
                    "let r:{0s}=simd_reduce_{1s}(x); h=(h<<7)^(h>>57)^(r as u64); let r:{0s}=simd_reduce_{1s}(y); h=(h<<7)^(h>>57)^(r as u64);",
                    .{ t, op },
                );
            for ([_]u32{ 8, 16, 32, 64 }) |to| {
                for ("ui") |sign| {
                    try w.print(
                        "let c:S<{0c}{1d},{2d}>=simd_cast(x); i=0; while i<{2d} {{h=(h<<7)^(h>>57)^(c.0[i] as u64); i+=1}}",
                        .{ sign, to, n },
                    );
                }
            }
            // By lanes that differ, by one number for all, and round in a circle by the two that make the width.
            try w.print(
                "let by:V=simd_and(y,simd_splat({d}{s})); let c:V=simd_xor(simd_shl(x,by),simd_shr(y,by)); i=0; while i<{d} {{h=(h<<7)^(h>>57)^(c.0[i] as u64); i+=1}}",
                .{ bits - 1, t, n },
            );
            for ([_]u32{ 1, 3, bits / 2, bits - 1 }) |by| {
                try w.print(
                    "let c:V=simd_shr(x,simd_splat({d}{s})); i=0; while i<{d} {{h=(h<<7)^(h>>57)^(c.0[i] as u64); i+=1}}",
                    .{ by, t, n },
                );
                try w.print(
                    "let c:V=simd_or(simd_shl(x,simd_splat({d}{s})),simd_shr(x,simd_splat({d}{s}))); i=0; while i<{d} {{h=(h<<7)^(h>>57)^(c.0[i] as u64); i+=1}}",
                    .{ by, t, bits - by, t, n },
                );
            }
            try w.writeAll("h}} const K:u64=run(); fn f()->i32{if run()==K {37} else {0}} ");
            dispatch.expectSource(text.written(), 37) catch |err| {
                debug.print("vector masks {t}: {s} in {d} bytes\n", .{ err, t, size });
                failed += 1;
            };
        }
    }
    try testing.expectEqual(0, failed);
}

test "rust.code vector shuffles, casts and lane access" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_shuffle<T,U,V>(x:T,y:T,i:U)->V;
        \\#[rustc_intrinsic] const unsafe fn simd_cast<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_splat<T,U>(x:U)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_select<M,T>(m:M,x:T,y:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_extract<T,U>(x:T,i:u32)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_extract_dyn<T,U>(x:T,i:u32)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_insert<T,U>(x:T,i:u32,v:U)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_add_ordered<T,U>(x:T,y:U)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_max<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_bitmask<T,U>(x:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_any<T>(x:T)->bool;
        \\#[rustc_intrinsic] const unsafe fn simd_select_bitmask<M,T>(m:M,x:T,y:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_reduce_all<T>(x:T)->bool;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\#[repr(simd)] struct I<const N:usize>([u32;N]);
        \\#[rustc_intrinsic] const fn size_of<T>()->usize; #[rustc_intrinsic] const fn align_of<T>()->usize;
        \\const A:S<u8,16> =S([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]);
        \\const B:S<u8,16> =S([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]);
        \\const F:S<i32,4> =S([-1,2,-3,400]);
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    // Each `run` gives 37 when compiled and when evaluated.
    for ([_][]const u8{
        // Interleaved low and high halves, in either order of inputs.
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23])}); (v.0[1]+v.0[3]) as i32+v.0[14] as i32-3",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([24,8,25,9,26,10,27,11,28,12,29,13,30,14,31,15])}); (v.0[0]+v.0[1]) as i32+v.0[2] as i32-20",
        // Halves, joins, windows across both inputs, and a reversal.
        "let v:S<u8,8> =simd_shuffle(A,A,const{I([8,9,10,11,12,13,14,15])}); (v.0[0]+v.0[7]) as i32+14",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20])}); (v.0[10]+v.0[11]) as i32+v.0[0] as i32+1",
        // The other input first, one input that goes on at its own start, lanes of four bytes, and one lane out of the
        // row.
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12])}); v.0[0] as i32+v.0[3] as i32+v.0[15] as i32-4",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,8])}); v.0[0] as i32+v.0[6] as i32+v.0[7] as i32+v.0[15] as i32+5",
        "let v:S<i32,4> =simd_shuffle(F,F,const{I([3,4,5,6])}); let w:S<i32,4> =simd_shuffle(F,v,const{I([5,6,7,0])}); v.0[0]+v.0[1]+v.0[2]+w.0[0]+w.0[1]+w.0[2]+w.0[3]-361",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21])}); v.0[15] as i32+v.0[14] as i32-3",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0])}); (v.0[0]+v.0[1]) as i32+v.0[15] as i32+8",
        // Every second lane of both, bytes that a table finds in one input and in both, and with wider lanes.
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30])}); let w:S<u8,16> =simd_shuffle(A,B,const{I([1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31])}); v.0[1] as i32+v.0[15] as i32+w.0[0] as i32+w.0[15] as i32-27",
        "let v:S<u8,16> =simd_shuffle(B,A,const{I([1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31])}); let w:S<u8,16> =simd_shuffle(v,v,const{I([0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30])}); v.0[0] as i32+v.0[15] as i32+w.0[7] as i32+w.0[8] as i32-25",
        "let v:S<u8,16> =simd_shuffle(A,B,const{I([31,0,30,1,29,2,28,3,27,4,26,5,25,6,24,7])}); v.0[0] as i32+v.0[1] as i32+v.0[14] as i32+v.0[15] as i32-25",
        "let v:S<i32,4> =simd_shuffle(F,F,const{I([3,2,1,0])}); let w:S<i32,4> =simd_shuffle(F,v,const{I([0,2,4,6])}); let u:S<i32,4> =simd_shuffle(F,v,const{I([7,1,4,2])}); v.0[0]+w.0[0]+w.0[1]+w.0[2]+w.0[3]+u.0[0]+u.0[1]+u.0[2]+u.0[3]-1159",
        "let v:S<u8,32> =simd_shuffle(A,B,const{I([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}); v.0[31] as i32+v.0[6] as i32",
        // A constant with a name holds the lane numbers, also one that an impl's own argument gives.
        "const N:I<4> =I([4,1,7,2]); let v:S<i32,4> =simd_shuffle(F,F,N); v.0[0]+v.0[1]+v.0[3]+39",
        "struct P<const K:u32>; impl<const K:u32> P<K>{const N:I<2> =I([K,3]);} let v:S<i32,2> =simd_shuffle(F,F,P::<1>::N); v.0[0]+v.0[1]-365",
        // The result replaces an input.
        "let mut v=F; v=simd_shuffle(v,v,const{I([3,0,1,2])}); v.0[0]+v.0[1]+v.0[2]-364",
        // General 4x32-bit intra-vector shuffles (0x0e, 0xb1, 0x1b, identity 0xe4, splat 0xaa) and 64-bit half blends.
        "let a:S<i32,4> =simd_shuffle(F,F,const{I([2,3,0,0])}); let b:S<i32,4> =simd_shuffle(F,F,const{I([1,0,3,2])}); let c:S<i32,4> =simd_shuffle(F,F,const{I([0,1,2,3])}); let d:S<i32,4> =simd_shuffle(F,F,const{I([2,2,2,2])}); a.0[0]+a.0[1]+a.0[2]+a.0[3]+b.0[0]+b.0[2]+c.0[3]+d.0[3]-1157",
        "let a:S<u8,16> =simd_shuffle(A,B,const{I([0,1,2,3,4,5,6,7,24,25,26,27,28,29,30,31])}); let b:S<u8,16> =simd_shuffle(A,B,const{I([16,17,18,19,20,21,22,23,8,9,10,11,12,13,14,15])}); (a.0[0]+a.0[7]+a.0[8]+a.0[15]+b.0[0]+b.0[8]) as i32-49",
        "let a:S<u8,16> =simd_shuffle(A,B,const{I([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])}); let b:S<u8,16> =simd_shuffle(A,B,const{I([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])}); (a.0[6]+b.0[15]) as i32",
        // Padding follows three and six lanes.
        "let v:S<u8,3> =simd_shuffle(A,B,const{I([17,2,1])}); let w:S<u8,6> =simd_shuffle(v,v,const{I([0,3,1,4,2,5])}); let n:S<i32,6> =simd_cast(w); let s:i32=simd_reduce_add_ordered(n,-3); s+n.0[5]-2+simd_bitmask::<S<i8,3>,u8>(S([-1,1,1])) as i32",
        "let v:S<u8,2> =simd_shuffle(A,B,const{I([30,7])}); (v.0[0]+v.0[1]) as i32",
        // Casts widen by the sign of the source, narrow by truncation, and round floats toward zero.
        "let v:S<i64,4> =simd_cast(F); let w:S<u8,4> =simd_cast(v); (v.0[0]+v.0[1]) as i32+w.0[3] as i32+w.0[0] as i32-363",
        "let v:S<u16,16> =simd_cast(B); v.0[15] as i32+v.0[0] as i32-10",
        "let v:S<f64,4> =simd_cast(F); let w:S<f32,4> =simd_cast(v); let u:S<i32,4> =simd_cast(w); u.0[0]+u.0[1]+u.0[2]+u.0[3]-361",
        "let x:S<f32,2> =S([-3.75,40.5]); let v:S<i16,2> =simd_cast(x); (v.0[0]+v.0[1]) as i32",
        "let v:S<u8,16> =simd_splat(9u8); let w:S<u16,8> =simd_splat(300u16); let u:S<f32,4> =simd_splat(2.0f32); let i:S<i32,4> =simd_cast(u); v.0[15] as i32+w.0[7] as i32+i.0[3]-274",
        "let m:S<i32,4> =S([-1,0,-1,0]); let v:S<i32,4> =simd_splat(39); let r=simd_select(m,v,F); r.0[0]+r.0[1]+r.0[2]-43",
        // Bit 0 is lane 0, bits past the lanes say nothing, and the result may be an operand.
        "let v:S<i32,4> =simd_splat(39); let r=simd_select_bitmask(0xf5u8,v,F); r.0[0]+r.0[1]+r.0[2]+(r.0[3]==400) as i32-44",
        "let mut v=A; v=simd_select_bitmask(0x8001u16,B,v); let z:S<f64,2> =simd_select_bitmask(2u8,S([1.0,2.0]),S([4.0,8.0])); v.0[0] as i32+v.0[1] as i32+v.0[14] as i32+v.0[15] as i32-31+(z.0[0]+z.0[1]) as i32",
        "let v:S<u8,16> =simd_insert(A,const{3},30u8); let x:u8=simd_extract(v,const{3}); let y:u8=simd_extract(v,2); x as i32+y as i32+5",
        "let mut i=5u32; i=i+2; let x:u8=simd_extract_dyn(B,i); x as i32+14",
        "let s:u8=simd_reduce_add_ordered(A,1u8); let m:i32=simd_reduce_max(F); s as i32+m-484",
        "let z:S<i8,16> =simd_splat(0i8); let m:S<i8,16> =simd_splat(-1i8); if simd_reduce_any(z) {0} else if simd_reduce_any(simd_insert(z,9,-1i8)) {if simd_reduce_all(m) {37} else {1}} else {2}",
        // A size is a power of two; a local has its whole alignment.
        "(size_of::<S<u8,3>>()+align_of::<S<u32,3>>()+size_of::<S<u64,2>>()) as i32+1",
        "struct H{n:u8,v:S<u32,8>} let h=H{n:1,v:simd_splat(18u32)}; let g=h.v; let p=&g; (p.0[7]+h.v.0[0]) as i32+h.n as i32",
    }) |case| {
        dispatch.expectSource(
            try mem.concat(
                a,
                u8,
                &.{
                    prelude,
                    "const fn run()->i32{unsafe{",
                    case,
                    "}} const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}} ",
                },
            ),
            37,
        ) catch |err| {
            debug.print("vector case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

fn castLaneMask(bits: u7) u64 {
    return @as(u64, std.math.maxInt(u64)) >> @intCast(64 - @as(u8, bits));
}

/// Lane `i` of the source of a cast: every lane differs, and half of them have the sign bit.
fn castLane(i: usize, bits: u7) u64 {
    return (0x9d3f_71c5_e80b_a647 *% (2 * @as(u64, i) + 1) +% i) & castLaneMask(bits);
}

test "rust.code casts give every integer lane its own value, for each width, sign and count" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn simd_cast<T,U>(x:T)->U;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\
    ;
    const Int = struct { name: []const u8, bits: u7, signed: bool };
    const ints = [_]Int{
        .{ .name = "u8", .bits = 8, .signed = false },   .{ .name = "i8", .bits = 8, .signed = true },
        .{ .name = "u16", .bits = 16, .signed = false }, .{ .name = "i16", .bits = 16, .signed = true },
        .{ .name = "u32", .bits = 32, .signed = false }, .{ .name = "i32", .bits = 32, .signed = true },
        .{ .name = "u64", .bits = 64, .signed = false }, .{ .name = "i64", .bits = 64, .signed = true },
    };
    var failed: usize = 0;
    for (ints) |from| {
        for (ints) |to| {
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var out: Io.Writer.Allocating = .init(a);
            const w = &out.writer;
            try w.writeAll(prelude);
            // The answer names the first wrong lane: 100 times the count, and the lane.
            for (1..17) |count| {
                try w.print("fn c{d}(x:S<{s},{d}>)->i32{{let v:S<{s},{d}> =unsafe{{simd_cast(x)}}; ", .{
                    count,
                    from.name,
                    count,
                    to.name,
                    count,
                });
                for (0..count) |i| {
                    const unused: u6 = @intCast(64 - @as(u8, from.bits));
                    const x = castLane(i, from.bits);
                    const whole: u64 = if (from.signed) @bitCast(@as(i64, @bitCast(x << unused)) >> unused) else x;
                    try w.print("if v.0[{d}] as u64&{d}!={d} {{return {d};}} ", .{
                        i,               castLaneMask(to.bits), whole & castLaneMask(to.bits),
                        100 * count + i,
                    });
                }
                try w.writeAll("0}\n");
            }
            try w.writeAll("fn f()->i32{");
            for (1..17) |count| {
                try w.print("let r=c{d}(S([", .{count});
                for (0..count) |i| try w.print("{d}u64 as {s},", .{ castLane(i, from.bits), from.name });
                try w.writeAll("])); if r!=0 {return r;} ");
            }
            try w.writeAll("0} ");
            dispatch.expectSource(out.written(), 0) catch |err| {
                debug.print("cast {s} to {s}: {t}\n", .{ from.name, to.name, err });
                failed += 1;
            };
        }
    }
    try testing.expectEqual(0, failed);
}

test "rust.code vector square roots, fused sums and rounding at the edges" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\#[rustc_intrinsic] unsafe fn simd_fsqrt<T>(x:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_fma<T>(x:T,y:T,z:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_minimum_number_nsz<T>(x:T,y:T)->T; #[rustc_intrinsic] const unsafe fn simd_maximum_number_nsz<T>(x:T,y:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_floor<T>(x:T)->T; #[rustc_intrinsic] const unsafe fn simd_ceil<T>(x:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_round<T>(x:T)->T; #[rustc_intrinsic] const unsafe fn simd_round_ties_even<T>(x:T)->T;
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Each value is 37.
    var failed: usize = 0;
    for ([_][]const u8{
        "let v:S<f64,2> =simd_fsqrt(S([1225.0,4.0])); (v.0[0]+v.0[1]) as i32",
        "let v:S<f32,3> =simd_fsqrt(S([1024.0,16.0,1.0])); (v.0[0]+v.0[1]+v.0[2]) as i32",
        // Rounding the product and then the sum gives 33554432.
        "let n=0.0f32/0.0; let x:S<f32,4> =S([n,5.0,-2.0,7.0]); let y:S<f32,4> =S([1.0,n,3.0,-4.0]); let a:S<f32,4> =simd_minimum_number_nsz(x,y); let b:S<f32,4> =simd_maximum_number_nsz(x,y); (a.0[0]+a.0[1]+a.0[2]+a.0[3]) as i32+(b.0[0]+b.0[1]+b.0[2]+b.0[3]) as i32+21",
        "let v:S<f32,2> =simd_fma(S([1.2441319227218628,2.0]),S([1.6075465679168701,3.0]),S([33554432.0,1.0])); (v.0[0]-33554432.0) as i32*8+(v.0[1] as i32-2)",
        // Zeros keep a sign; halves go away from zero, or to the even side.
        "let v:S<f64,2> =simd_ceil(S([-0.5,36.5])); if transmute::<f64,u64>(v.0[0])==1<<63 {v.0[1] as i32} else {0}",
        "let v:S<f64,4> =simd_floor(S([-0.5,4503599627370497.0,38.5,-0.0])); if v.0[1]==4503599627370497.0&&transmute::<f64,u64>(v.0[3])==1<<63 {(v.0[0]+v.0[2]) as i32} else {0}",
        "let x:S<f32,4> =S([2.5,-2.5,3.5,0.49999997]); let v=simd_round(x); let w=simd_round_ties_even(x); v.0[0] as i32*9+w.0[0] as i32*4+(v.0[1]+w.0[1]) as i32+v.0[2] as i32+w.0[2] as i32+v.0[3] as i32-1",
        "let n=transmute::<u32,f32>(0x7fc00001); let v:S<f32,4> =simd_floor(S([n,1.0e30,-1.0e30,37.9])); if transmute::<f32,u32>(v.0[0])==0x7fc00001&&v.0[1]==1.0e30&&v.0[2]== -1.0e30 {v.0[3] as i32} else {0}",
    } ++ if (fused_halves) [_][]const u8{
        // One double, whose product keeps its last bits: (1+3*2^-52)^2-1 is 6*2^-52+9*2^-104.
        "let e=transmute::<u64,f64>(0x3ff0000000000003); let v:S<f64,1> =simd_fma(S([e]),S([e]),S([-1.0])); if transmute::<f64,u64>(v.0[0])==0x3cd8000000000002 {37} else {0}",
    } else [_][]const u8{}) |case| {
        dispatch.expectSource(try mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}}" }), 37) catch |err| {
            debug.print("vector case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a square root is one operation, and nothing but its body for a float of another size" {
    const dispatch = @import("../programs.zig");
    // The body for `u8` stands for those that call the C library.
    const prelude =
        \\#[lang="copy"] trait Duplicable {} impl Duplicable for f32 {} impl Duplicable for f64 {} impl Duplicable for u8 {}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
        \\trait Float: Duplicable { fn other(self)->Self; } impl Float for f32 { fn other(self)->f32{1.0} } impl Float for f64 { fn other(self)->f64{1.0} } impl Float for u8 { fn other(self)->u8{37} }
        \\#[rustc_intrinsic] fn sqrt<T:Float>(x:T)->T { x.other() }
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        "sqrt(1225.0f64) as i32+sqrt(4.0f32) as i32",
        "sqrt(9u8) as i32",
        // The nearest numbers to the roots of 2, and a zero keeps its sign.
        "if transmute::<f64,u64>(sqrt(2.0f64))==0x3ff6a09e667f3bcd&&transmute::<f32,u32>(sqrt(2.0f32))==0x3fb504f3&&transmute::<f64,u64>(sqrt(-0.0f64))==1<<63 {37} else {0}",
        "let x=sqrt(-1.0f64); if x!=x {37} else {0}",
    }) |case| {
        dispatch.expectSource(try mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}}" }), 37) catch |err| {
            debug.print("root case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try testing.expectEqual(0, failed);
}

test "rust.code a square root has the bits of the C library's" {
    // Called through a pointer that nobody knows, or Zig would write the instruction itself.
    const C = struct {
        const library = @import("../../../fast/os_fast.zig");
        var double: *const fn (f64) callconv(.c) f64 = &library.sqrt;
        var single: *const fn (f32) callconv(.c) f32 = &library.sqrtf;
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const mono = @import("../../mono/mod.zig");
    inline for (.{ f32, f64 }) |E| {
        const Bits = @Int(.unsigned, @bitSizeOf(E));
        var product: mono.Product = .{};
        try @import("../../compile.zig").single(a, try fmt.allocPrint(a,
            \\{0s}
            \\#[lang="copy"] trait Duplicable {{}} impl Duplicable for {1s} {{}}
            \\trait Float: Duplicable {{ fn other(self)->Self; }} impl Float for {1s} {{ fn other(self)->{1s}{{1.0}} }}
            \\#[rustc_intrinsic] fn sqrt<T:Float>(x:T)->T {{ x.other() }}
            \\#[unsafe(no_mangle)] pub extern "C" fn main(_:i32,x:*mut {1s})->i32{{ unsafe{{*x=sqrt(*x)}} 37 }}
        , .{ mono.fixture_items, @typeName(E) }), null, &product);
        var code = try @import("../../../codegen/tests/calling.zig").publish(a, &product.module);
        defer code.deinit();
        const root = try code.getFn(*const fn (i32, *E) callconv(.c) i32, product.entry);
        const sign = @as(Bits, 1) << (@bitSizeOf(E) - 1);
        const inf: Bits = @bitCast(std.math.inf(E));
        const quiet = (inf >> 1) & ~inf;
        var random = std.Random.DefaultPrng.init(37);
        // Zero, the least and the greatest that is not normal, the least normal one, the greatest, infinity, and
        // numbers that are none, one of which is loud.
        const smallest: Bits = @bitCast(std.math.floatMin(E));
        for ([_]Bits{
            0,                   1,                   2,       smallest - 1, smallest,
            inf - 1,             inf,                 inf + 1, inf | quiet,  inf | quiet | 5,
            @bitCast(@as(E, 1)), @bitCast(@as(E, 2)),
        }) |magnitude| {
            for ([_]Bits{ 0, sign }) |s| try same(E, root, if (E == f32) C.single else C.double, magnitude | s);
        }
        for (0..20_000) |_| try same(E, root, if (E == f32) C.single else C.double, @truncate(random.next()));
    }
}

fn same(
    comptime E: type,
    root: *const fn (i32, *E) callconv(.c) i32,
    wanted: *const fn (E) callconv(.c) E,
    bits: @Int(.unsigned, @bitSizeOf(E)),
) !void {
    errdefer debug.print("root of {s} 0x{x}\n", .{ @typeName(E), bits });
    const Bits = @TypeOf(bits);
    var got = bits;
    try testing.expectEqual(37, root(0, @ptrCast(&got)));
    try testing.expectEqual(@as(Bits, @bitCast(wanted(@bitCast(bits)))), got);
}

test "rust.code half vectors round once, as Zig's halves do" {
    if (!fused_halves) return error.SkipZigTest;
    const n = 256;
    const table = struct {
        fn of(a: mem.Allocator, values: []const f16) ![]const u8 {
            var text: Io.Writer.Allocating = .init(a);
            for (values) |v| try text.writer.print("{d},", .{@as(u16, @bitCast(v))});
            return text.written();
        }
    }.of;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(16);
    const rng = prng.random();
    var in: [3][n]f16 = undefined;
    var fused: [n]f16 = undefined;
    var root: [n]f16 = undefined;
    var near: [n]f16 = undefined;
    for (0..n) |i| {
        // NaNs keep no one payload, so they stay out. Every second sum nearly cancels.
        while (true) {
            for (&in) |*v| v[i] = @bitCast(rng.int(u16));
            if (i & 1 != 0) in[2][i] = @bitCast(@as(u16, @bitCast(-(in[0][i] * in[1][i]))) ^ rng.uintLessThan(u16, 4));
            fused[i] = @mulAdd(f16, in[0][i], in[1][i], in[2][i]);
            if (fused[i] == fused[i] and in[0][i] == in[0][i]) break;
        }
        root[i] = @sqrt(@abs(in[0][i]));
        near[i] = @round(in[0][i]);
    }
    try @import("../programs.zig").expectSource(try fmt.allocPrint(a,
        \\#[lang="copy"] trait Duplicable {{}} #[lang="drop"] trait Dispose {{}} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {{}} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{{loop{{}}}}
        \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; #[rustc_intrinsic] unsafe fn simd_fsqrt<T>(x:T)->T; #[rustc_intrinsic] const unsafe fn simd_fabs<T>(x:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_fma<T>(x:T,y:T,z:T)->T; #[rustc_intrinsic] const unsafe fn simd_round<T>(x:T)->T;
        \\#[repr(simd)] struct S([f16;{0d}]); impl Duplicable for S {{}}
        \\fn same(v:S,w:[u16;{0d}])->i32{{let v=unsafe{{transmute::<S,[u16;{0d}]>(v)}}; let mut n=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{n+=1}} i+=1;}} n}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u16;{0d}],S>([{1s}]); let y=transmute::<[u16;{0d}],S>([{2s}]); let z=transmute::<[u16;{0d}],S>([{3s}]);
        \\  same(simd_fma(x,y,z),[{4s}])+same(simd_fsqrt(simd_fabs(x)),[{5s}])+same(simd_round(x),[{6s}])}}}}
    , .{
        n,                   try table(a, &in[0]), try table(a, &in[1]), try table(a, &in[2]), try table(a, &fused),
        try table(a, &root), try table(a, &near),
    }), 3 * n);
}

test "rust.code masked and scattered vector memory" {
    const dispatch = @import("../programs.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[lang="structural_peq"] trait Structural {} impl Structural for Align {}
        \\impl<T> Duplicable for *const T {} impl<T> Duplicable for *mut T {}
        \\enum Align{Unaligned=0,Element=1,Vector=2}
        \\#[rustc_intrinsic] const unsafe fn simd_masked_load<V,U,T,const ALIGN:Align>(mask:V,ptr:U,val:T)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_masked_store<V,U,T,const ALIGN:Align>(mask:V,ptr:U,val:T);
        \\#[rustc_intrinsic] const unsafe fn simd_gather<T,U,V>(val:T,ptr:U,mask:V)->T;
        \\#[rustc_intrinsic] const unsafe fn simd_scatter<T,U,V>(val:T,ptr:U,mask:V);
        \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {}
        \\
    ;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Each `run` gives 37 when compiled and when evaluated.
    var failed: usize = 0;
    for ([_][]const u8{
        // Only two values are readable: the lanes past them must not be touched.
        "let a=[20i32,10]; let v=simd_masked_load::<_,_,_,{Align::Element}>(S([-1i32,-1,0,0]),&raw const a as *const i32,S([1i32,2,3,4])); v.0[0]+v.0[1]+v.0[2]+v.0[3]",
        "let mut a=[1i64,2,3]; simd_masked_store::<_,_,_,{Align::Element}>(S([0i8,-1,-1,0]),&raw mut a as *mut i64,S([9i64,30,6,9])); (a[0]+a[1]+a[2]) as i32",
        // The value is what the store writes over.
        "let mut a=S([1i32,30,5,2]); simd_masked_store::<_,_,_,{Align::Vector}>(S([-1i32,-1,-1,0]),&raw mut a as *mut i32,a); let r=a.0; r[0]+r[1]+r[2]+r[3]-1",
        "let a=30i32; let b=5i32; let v=simd_gather(S([0i32,2,0]),S([&raw const a,&raw const b,&raw const b]),S([-1i32,0,-1])); v.0[0]+v.0[1]+v.0[2]",
        // The later of two stores to one place stays.
        "let mut a=0i32; let mut b=7i32; let p=&raw mut a; let q=&raw mut b; simd_scatter(S([1i32,30,2,99]),S([p,p,q,q]),S([-1i32,-1,0,0])); a+b",
    }) |case| {
        dispatch.expectSource(
            try mem.concat(
                a,
                u8,
                &.{
                    prelude,
                    "const fn run()->i32{unsafe{",
                    case,
                    "}} const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}} ",
                },
            ),
            37,
        ) catch |err| {
            debug.print("vector case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    // One byte past an aligned word.
    const unaligned =
        "fn f()->i32{unsafe{let a=[0u64,37<<8]; let p=(&raw const a as usize+9) as *const u32; let v=simd_masked_load::<_,_,_,{Align::Unaligned}>(S([-1i32,0]),p,S([1u32,0])); (v.0[0]+v.0[1]) as i32}}";
    try dispatch.expectSource(prelude ++ unaligned, 37);
    try testing.expectEqual(0, failed);
}

test "rust.code vector funnel shifts by nothing, by one and by all but one" {
    const dispatch = @import("../programs.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    inline for (.{ u8, i16, u32, i64 }) |E| {
        const U = @Int(.unsigned, @bitSizeOf(E));
        const Two = @Int(.unsigned, 2 * @bitSizeOf(E));
        const width = @bitSizeOf(E);
        const high: U = @truncate(0x96a5c3f10e87b2d9);
        const low: U = @truncate(0xe1722d5b8c64f0b7);
        const whole = @as(Two, high) << width | low;
        const by = [4]U{ 0, 1, width / 2 - 1, width - 1 };
        for ([_][]const u8{ "l", "r" }) |way| {
            var want: [4]E = undefined;
            for (&want, by) |*v, n| {
                v.* = @bitCast(if (way[0] == 'l')
                    @as(U, @truncate(whole << @intCast(n) >> width))
                else
                    @as(U, @truncate(whole >> @intCast(n))));
            }
            const x: E = @bitCast(high);
            const y: E = @bitCast(low);
            try dispatch.expectSource(try fmt.allocPrint(a,
                \\#[lang="copy"] trait Duplicable {{}} #[lang="drop"] trait Dispose {{}} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {{}} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{{loop{{}}}}
                \\#[rustc_intrinsic] const unsafe fn simd_funnel_sh{0s}<T>(a:T,b:T,by:T)->T;
                \\#[repr(simd)] struct S<E,const N:usize>([E;N]); impl<E,const N:usize> Duplicable for S<E,N> {{}} type V=S<{1s},4>;
                \\const fn go(a:V,b:V,n:V)->V{{unsafe{{simd_funnel_sh{0s}(a,b,n)}}}}
                \\const K:V=go(S([{2d};4]),S([{3d};4]),S([{4d},{5d},{6d},{7d}]));
                \\fn same(v:V)->bool{{v.0[0]=={8d}&&v.0[1]=={9d}&&v.0[2]=={10d}&&v.0[3]=={11d}}}
                \\fn f()->i32{{let n=S([{4d},{5d},{6d},{7d}]); if same(K) {{if same(go(S([{2d};4]),S([{3d};4]),n)) {{37}} else {{1}}}} else {{2}}}}
            , .{ way, @typeName(E), x, y, by[0], by[1], by[2], by[3], want[0], want[1], want[2], want[3] }), 37);
        }
    }
}

test "rust.code x86-64 takes roots of halves through singles" {
    const mono = @import("../../mono/mod.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{ .target = .sysv };
    try @import("../../compile.zig").single(a, mono.fixture[0..comptime mem.find(u8, mono.fixture, "fn leaf").?] ++
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[repr(simd)] struct S([f16;8]); #[rustc_intrinsic] unsafe fn simd_fsqrt<T>(x:T)->T; #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{let _v=unsafe{simd_fsqrt(S([4.0;8]))}; 0}", null, &product);
    var missing: usize = 2;
    for (product.module.extern_syms.items) |name| {
        if (mem.eql(u8, name, "__extendhfsf2") or mem.eql(u8, name, "__truncsfhf2")) missing -= 1;
    }
    try testing.expectEqual(0, missing);
}
