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
