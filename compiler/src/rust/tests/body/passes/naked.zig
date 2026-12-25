const std = @import("std");
const Code = @import("../../../body/typed.zig").Code;
const check = @import("../../solve.zig").check;

test "rust.body a naked function is one naked_asm! and nothing else" {
    const defs = " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Copy{} impl Copy for u32{}";
    const macros =
        "#[rustc_builtin_macro] macro_rules! asm{()=>{}} #[rustc_builtin_macro] macro_rules! naked_asm{()=>{}} ";
    const Row = struct { []const u8, anyerror!?Code };
    var failed: usize = 0;
    inline for ([_]Row{
        .{ "#[unsafe(naked)] extern \"C\" fn f(){naked_asm!(\"\")}", null },
        .{ "#[unsafe(naked)] extern \"C\" fn f<T>(_:u32,a:u32)->T{{{naked_asm!(\"\");};}}", null },
        .{
            "#[cold] #[allow(dead_code)] #[rustfmt::skip] #[no_mangle] #[must_use] #[unsafe(naked)] extern \"C\" fn f()->u32{naked_asm!(\"\")}",
            null,
        },
        .{ "#[unsafe(naked)] extern \"C\" fn f(){unsafe{asm!(\"\")}}", .misplaced_assembly },
        .{ "extern \"C\" fn f(){naked_asm!(\"\")}", .misplaced_assembly },
        .{ "#[unsafe(naked)] extern \"C\" fn f(mut a:u32){naked_asm!(\"\")}", .naked_parameter },
        .{ "#[unsafe(naked)] extern \"C\" fn f(&b:&u32){naked_asm!(\"\")}", .naked_parameter },
        .{ "#[unsafe(naked)] extern \"C\" fn f(a:u32)->u32{a}", .naked_body },
        .{ "#[unsafe(naked)] extern \"C\" fn f(){}", .naked_body },
        .{ "#[unsafe(naked)] extern \"C\" fn f(){naked_asm!(\"\");naked_asm!(\"\");}", .naked_body },
        .{ "#[unsafe(naked)] extern \"C\" fn f(){let a=1u32;naked_asm!(\"\")}", .naked_body },
        .{ "#[inline] #[unsafe(naked)] extern \"C\" fn f(){naked_asm!(\"\")}", .naked_attribute },
        .{ "#[track_caller] #[unsafe(naked)] extern \"C\" fn f(){naked_asm!(\"\")}", .naked_attribute },
        .{
            "#[target_feature(enable=\"neon\")] #[unsafe(naked)] extern \"C\" fn f(){naked_asm!(\"\")}",
            error.GapNakedTargetFeature,
        },
        .{ "#[unsafe(naked)] fn f(){naked_asm!(\"\")}", error.GapNakedRustAbi },
    }) |row| {
        const got = check(macros ++ row[0] ++ defs);
        if (!std.meta.eql(row[1], got)) {
            std.debug.print("{s}\n  expected {any}, got {any}\n", .{ row[0], row[1], got });
            failed += 1;
        }
    }
    try std.testing.expectEqual(0, failed);
}
