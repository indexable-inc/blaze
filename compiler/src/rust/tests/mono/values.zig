//! What check says of a constant or static that nothing uses.
const std = @import("std");
const check = @import("../../check.zig");
const Session = @import("../../session.zig").Session;
const S = []const u8;

threadlocal var text: S = "";
fn read(_: std.mem.Allocator, _: S) !S {
    return text;
}
const prelude = @import("../programs.zig").items ++
    \\#[lang="copy"] trait Copy {} #[lang="sync"] unsafe auto trait Sync {} #[lang="drop"] trait Drop { fn drop(&mut self); }
    \\#[lang="panic_fmt"] const fn stop() -> ! { loop {} }
    \\
;

test "rust.mono every constant and static has a value, used or not" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    // The codes, in the order of the reports.
    for ([_]struct { []const u16, S }{
        .{ &.{}, "const A: u8 = 254 + 1; static B: u8 = A; const C: &u8 = &A; const D: (u8, bool) = (A, true); const E: fn() -> u8 = f; fn f() -> u8 { 1 }" },
        .{ &.{80}, "const A: u8 = 255 + 1;" },
        .{ &.{80}, "static A: u8 = 1 / 0;" },
        .{ &.{80}, "const A: &u8 = &(255 + 1);" },
        .{ &.{80}, "const A: usize = [1usize, 2][3];" },
        .{ &.{80}, "const A: () = stop();" },
        .{ &.{80}, "fn f<T>() { const A: u8 = 255 + 1; }" },
        // The one that fails is told of, and not each that needs it.
        .{ &.{80}, "const A: u8 = B + 1; const B: u8 = 255 + 1;" },
        .{ &.{80}, "const B: u8 = 255 + 1; const A: u8 = B; static C: u8 = A;" },
        // Nobody judges an associated constant before it is used.
        .{ &.{80}, "struct Q; impl Q { const A: u8 = 255 + 1; } const C: u8 = Q::A;" },
        .{ &.{}, "struct Q; impl Q { const A: u8 = 255 + 1; }" },
        .{ &.{}, "const fn f() -> u8 { 255 + 1 } const A: fn() -> u8 = f;" },
        .{ &.{391}, "const A: i32 = B; const B: i32 = A;" },
        .{ &.{80}, "static A: i32 = A;" },
        .{ &.{391}, "static A: i32 = B; static B: i32 = C; static C: i32 = A;" },
        .{ &.{}, "const A: &[(u8, &[u8])] = &[(1, &[2, 3]), (4, &[])]; const B: &[u8] = &*A[0].1;" },
        .{ &.{80}, "const A: &[&[u8]] = &[&[1 / 0]];" },
        .{ &.{80}, "const fn r(n: u32) -> u32 { r(n + 1) } const A: u32 = r(0);" },
        .{ &.{}, "const fn r(n: u32) -> u32 { if n == 0 { 0 } else { r(n - 1) } } const A: u32 = r(120);" },
        .{ &.{}, "#[repr(u8)] enum E { A = 254, B, C = 0 } enum F { A = E::B as isize, B = -1 } struct S([u8; 2 + 1]); type T = [u8; 1 / 0];" },
        .{ &.{80}, "enum E { A = 1 / 0 }" },
        .{ &.{81}, "enum E { A = 1, B = 0, C }" },
        .{ &.{370}, "#[repr(u8)] enum E { A = 255, B }" },
        .{ &.{391}, "enum E { A = E::A as isize }" },
        .{ &.{80}, "struct S([u8; 1 / 0]);" },
        .{ &.{80}, "fn f() { let x = [0u8; 1 / 0]; }" },
        .{ &.{80}, "fn g<const N: u8>() {} fn f() { g::<{ 1 / 0 }>() }" },
        // An address is no value.
        .{ &.{}, "struct N(&'static N); static A: N = N(&B); static B: N = N(&A);" },
        .{ &.{80}, "#[rustc_intrinsic] const unsafe fn transmute<A, B>(a: A) -> B; const A: ! = unsafe { transmute(()) };" },
        .{ &.{}, "#[rustc_intrinsic] const fn mul_with_overflow<T: Copy>(a: T, b: T) -> (T, bool); const fn m(a: usize, b: usize) -> (usize, bool) { let (x, y) = mul_with_overflow(a as usize, b as usize); (x as usize, y) } const A: (usize, bool) = m(3, 4);" },
        .{ &.{}, "const A: u8 = if false { 255 + 1 } else { 0 };" },
        .{ &.{80}, "const A: u8 = if true { 255 + 1 } else { 0 };" },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[1]});
        const a = arena.allocator();
        text = try std.mem.concat(a, u8, &.{ prelude, case[1] });
        var s: Session = try .init(a, &.{});
        const c = try s.add(.{ .symbols = s.symbols, .id = @fromBackingInt(0), .name = "small", .file = "small.rs", .read = read, .edition = .rust2024 });
        var db = try s.queries(1);
        const found = try check.program(a, t.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow);
        errdefer for (found.faults) |f| std.debug.print("{t} {s}\n", .{ f.cause, f.reason });
        var codes: std.ArrayList(u16) = .empty;
        // `cut` repeats that a body was refused.
        for (found.faults) |f| if (f.cause != .cut) try codes.appendSlice(a, if (f.codes.len == 0) &.{0} else f.codes);
        try t.expectEqualSlices(u16, case[0], codes.items);
        _ = arena.reset(.retain_capacity);
    }
}
