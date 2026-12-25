const std = @import("std");

test "rust.code a weak definition gives way to another definition of its symbol" {
    const dispatch = @import("../programs.zig");
    const weak =
        "mod w {#[linkage=\"weak\"] #[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{37}} unsafe extern \"C\" {fn pick()->i32;}";
    try dispatch.expectSource(weak ++ " fn f()->i32{if w::pick()==37 {unsafe{pick()}} else {0}}", 37);
    const strong = "mod s {#[unsafe(no_mangle)] pub extern \"C\" fn pick()->i32{41}}";
    try dispatch.expectSource(weak ++ strong ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    try dispatch.expectSource(strong ++ weak ++ " fn f()->i32{if w::pick()==41 {unsafe{pick()}} else {0}}", 41);
    // The program's definition comes before a library's, which need not even agree about the type.
    const own =
        "#![no_main] use dep::Sized; mod w {#[linkage=\"weak\"] #[unsafe(no_mangle)] pub extern \"C\" fn pick(x:i32)->i32{x}} unsafe extern \"C\" {fn pick(x:i32)->i32;} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{pick(37)}}";
    const library =
        "#[lang=\"sized\"] pub trait Sized {} #[lang=\"copy\"] pub trait Copy {} pub mod w {#[linkage=\"weak\"] #[unsafe(no_mangle)] pub extern \"C\" fn pick(_:i64)->i32{41}}";
    try dispatch.expectAcross(library, own, .{ .rust2024, .rust2024 }, 37);
    try std.testing.expectError(
        error.GapLinkage,
        dispatch.expectSource("#[linkage=\"available_externally\"] fn g()->i32{37} fn f()->i32{g()}", 37),
    );
}

test "rust.code a weak foreign static holds the address of its symbol, or nothing" {
    const programs = @import("../programs.zig");
    const start = "enum Maybe<T>{None,Some(T)} unsafe extern \"C\" {";
    const end =
        " static X:Maybe<unsafe extern \"C\" fn(i32)->i32>;} fn f()->i32{unsafe{match X {Maybe::Some(g)=>g(-37),Maybe::None=>5}}}";
    try programs.expectSource(start ++ "#[linkage=\"extern_weak\"] #[link_name=\"abs\"]" ++ end, 37);
    try programs.expectSource(start ++ "#[linkage=\"extern_weak\"] #[link_name=\"blaze_no_such_symbol\"]" ++ end, 5);
    try std.testing.expectError(
        error.GapLinkage,
        programs.expectSource(start ++ "#[linkage=\"linkonce\"] #[link_name=\"abs\"]" ++ end, 37),
    );
}

test "rust.code data holds the address of an imported function" {
    const programs = @import("../programs.zig");
    try programs.expectSource(
        "unsafe extern \"C\" {fn abs(n:i32)->i32;} static mut F:unsafe extern \"C\" fn(i32)->i32=abs; fn f()->i32{unsafe{F(-37)}}",
        37,
    );
}

test "rust.code data holds the address of a foreign static, or of a part of it" {
    const programs = @import("../programs.zig");
    try programs.expectSource(
        "struct Big([u64;50],u64); unsafe extern \"C\" {static abs:Big;} static mut P:*const Big=&raw const abs; static mut Q:*const u64=unsafe{&raw const abs.1}; fn f()->i32{unsafe{if P as usize==&raw const abs as usize && Q as usize-P as usize==400 {37} else {0}}}",
        37,
    );
}
