const std = @import("std");

test "rust.code a weak definition gives way to another definition of its symbol" {
    const dispatch = @import("../programs.zig");
    const weak = "mod w {#[linkage=\"weak\"] #[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{37}} unsafe extern \"C\" {fn pick()->i32;}";
    try dispatch.expectSource(weak ++ " fn f()->i32{if w::pick()==37 {unsafe{pick()}} else {0}}", 37);
    const strong = "mod s {#[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{41}}";
    try dispatch.expectSource(weak ++ strong ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    try dispatch.expectSource(strong ++ weak ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    try std.testing.expectError(error.GapLinkage, dispatch.expectSource("#[linkage=\"available_externally\"] fn g()->i32{37} fn f()->i32{g()}", 37));
}

test "rust.code a weak foreign static holds the address of its symbol, or nothing" {
    const programs = @import("../programs.zig");
    const start = "enum Maybe<T>{None,Some(T)} unsafe extern \"C\" {";
    const end = " static X:Maybe<unsafe extern \"C\" fn(i32)->i32>;} fn f()->i32{unsafe{match X {Maybe::Some(g)=>g(-37),Maybe::None=>5}}}";
    // PE has no weak import, so Windows refuses it by name.
    if (@import("builtin").os.tag == .windows)
        return std.testing.expectError(error.GapLinkage, programs.expectSource(start ++ "#[linkage=\"extern_weak\"] #[link_name=\"abs\"]" ++ end, 37));
    try programs.expectSource(start ++ "#[linkage=\"extern_weak\"] #[link_name=\"abs\"]" ++ end, 37);
    try programs.expectSource(start ++ "#[linkage=\"extern_weak\"] #[link_name=\"blaze_no_such_symbol\"]" ++ end, 5);
    try std.testing.expectError(error.GapLinkage, programs.expectSource(start ++ "#[linkage=\"common\"] #[link_name=\"abs\"]" ++ end, 37));
}

test "rust.code data holds the address of a foreign static" {
    const programs = @import("../programs.zig");
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    try programs.expectSource("unsafe extern \"C\" {static __stdoutp:*const u8;} static mut P:*const *const u8=&raw const __stdoutp; fn f()->i32{unsafe{if P as usize==&raw const __stdoutp as usize {37} else {0}}}", 37);
}
