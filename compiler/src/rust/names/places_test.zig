//! Where the tokens of macros stand, with a macro of this crate and of another one.
const std = @import("std");
const ids = @import("../ids.zig");
const names = @import("crate.zig");
const Place = @import("defs.zig").Place;
const Str = []const u8;
const A = std.mem.Allocator;
const t = std.testing;
const debug = std.debug;
const mem = std.mem;

pub fn read(_: A, text: Str) !Str {
    return text;
}

/// The crate `caller`, which has the crate `provider` under that name.
pub fn client(a: A, provider: Str, caller: Str) !*names.Crate {
    return clientOf(a, provider, caller, .rust2021);
}

fn clientOf(a: A, provider: Str, caller: Str, edition: ids.Edition) !*names.Crate {
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const lib = try a.create(names.Crate);
    lib.* = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = provider,
        .read = read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, lib.faults().len);
    const c = try a.create(names.Crate);
    c.* = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "caller",
        .file = caller,
        .read = read,
        .edition = edition,
        .deps = &.{.{ .name = "provider", .crate = lib }},
    });
    return c;
}

/// The buffer that the last macro call gave.
pub fn newest(c: *const names.Crate) ids.Buffer {
    return @fromBackingInt(@as(u32, @intCast(c.sources().len - 1)));
}

/// Each token that a macro gave has a place, and is written there unless the macro added it.
fn everyTokenHasPlace(c: *const names.Crate) !void {
    try t.expect(c.sources().len > 1);
    for (c.sources()[1..], 1..) |src, b| {
        for (0..src.tokens.tags.len) |i| {
            const place: Place = .{ .buffer = @fromBackingInt(@as(u32, @intCast(b))), .node = .none };
            const spot = (try c.find(place, @intCast(i))) orelse return error.TokenWithoutPlace;
            if (!spot.expanded) {
                try t.expectEqualStrings(
                    c.view(place.buffer).word(@intCast(i)),
                    spot.text.bytes.?[spot.offset..][0..spot.len],
                );
            }
        }
    }
}

test "rust.names what a macro of another crate adds is at its call" {
    // `say!` complains where it is. The padding gives the later macros tokens that no file of the caller has.
    const provider = "#![feature(macro_attr)] #[macro_export] macro_rules! near { () => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! pass { ($($t:tt)*) => { $($t)* } }" ++
        "macro_rules! padding { () => { " ++ @as([400]u8, @splat(',')) ++ " } }" ++
        "#[macro_export] macro_rules! far { () => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! passed { () => { $crate::pass!{ crate::say!{} } } }" ++
        "#[macro_export] macro_rules! marks { attr() ($i:item) => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! checks { () => { crate::check!(0 != 1) } }" ++
        "#[rustc_macro_transparency = \"transparent\"] pub macro clear() { crate::say!{} }";
    const caller = "#![feature(macro_attr)] #[lang = \"panic\"] fn plain(x: &str) -> ! { loop {} }" ++
        "#[rustc_builtin_macro(compile_error)] macro_rules! error { () => {} }" ++
        "#[rustc_builtin_macro(assert)] macro_rules! check { () => {} } pub(crate) use check;" ++
        "macro_rules! complain { () => { error!(\"here\"); } } pub(crate) use complain as say;";
    // `at` begins the place of the complaint. Null: nothing complains.
    for ([_]struct { call: Str, at: ?Str }{
        .{ .call = "crate::say!{}", .at = "crate::say!{}" },
        .{ .call = "macro_rules! own { () => { say!{} } } own!{}", .at = "own!{}" },
        .{ .call = "#[provider::marks] struct S;", .at = "#[provider::marks]" },
        .{ .call = "provider::near!{}", .at = "provider::near!{}" },
        .{ .call = "provider::far!{}", .at = "provider::far!{}" },
        .{ .call = "provider::clear!{}", .at = "provider::clear!{}" },
        .{ .call = "provider::pass!{ crate::say!{} }", .at = "crate::say!{}" },
        .{ .call = "provider::passed!{}", .at = "provider::passed!{}" },
        .{ .call = "provider::pass!{ provider::far!{} }", .at = "provider::far!{}" },
        .{ .call = "macro_rules! own { () => { provider::far!{} } } own!{}", .at = "own!{}" },
        .{ .call = "fn f(v: u8) { check!(v != 0); }", .at = null },
        .{ .call = "macro_rules! own { ($v:expr) => { check!($v != 0) } } fn f(v: u8) { own!(v); }", .at = null },
        .{ .call = "fn f() { provider::checks!(); }", .at = null },
    }) |case| {
        errdefer debug.print("{s}\n", .{case.call});
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try client(a, provider, try mem.concat(a, u8, &.{ caller, case.call }));
        errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
        try everyTokenHasPlace(c);
        try t.expectEqual(@intFromBool(case.at != null), c.faults().len);
        const at = case.at orelse continue;
        try t.expectEqualStrings("here", c.faults()[0].text);
        const spot = (try c.find(c.faults()[0].place, null)).?;
        try t.expectEqual(1, mem.count(u8, case.call, at));
        try t.expectEqual(caller.len + mem.find(u8, case.call, at).?, spot.offset);
        try t.expect(spot.expanded);
    }
}

test "rust.names what an old assertion takes from a macro of another crate has places of its own" {
    // Before 2021 the message is given to a macro of `core`, and what that adds goes into the answer of `assert!`.
    const provider =
        "#[rustc_builtin_macro(assert)] pub macro check() {} #[rustc_diagnostic_item = \"core_panic_2015_macro\"] pub macro old($x:expr) { { let _ = 1; $x } }";
    const caller = "fn f(v: bool) { provider::check!(v, \"message\"); }";
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const c = try clientOf(arena.allocator(), provider, caller, .rust2018);
    errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
    try t.expectEqual(0, c.faults().len);
    try everyTokenHasPlace(c);
    const buffer = newest(c);
    var added: usize = 0;
    for (0..c.sources()[@backingInt(buffer)].tokens.tags.len) |i| {
        const span = c.view(buffer).origin(@intCast(i)).span;
        if (span.buffer != buffer) continue;
        try t.expectEqual(i, span.token);
        added += 1;
    }
    try t.expect(added > 8);
}

// Every row was run through the pinned rustc.
test "rust.names `line!` in what a macro of another crate adds is the line of its call" {
    const provider = "macro_rules! padding { () => { " ++ @as([400]u8, @splat(',')) ++ " } }" ++
        "#[macro_export] macro_rules! here { () => { crate::line!() } }" ++
        "#[macro_export] macro_rules! pass { ($($t:tt)*) => { $($t)* } }";
    const caller = "#[rustc_builtin_macro(concat)] macro_rules! concat { () => {} } pub(crate) use concat;" ++
        "#[rustc_builtin_macro(line)] macro_rules! line { () => {} } pub(crate) use line;" ++
        "macro_rules! own { () => { line!() } }\n";
    for ([_]struct { Str, Str }{
        .{ "line!()", "2" },
        .{ "own!()", "2" },
        .{ "provider::here!()", "2" },
        .{ "provider::pass!(\nline!())", "3" },
        .{ "provider::pass!(\nown!())", "3" },
        .{ "provider::pass!(\nprovider::here!())", "3" },
        .{ "concat!(\nline!())", "3" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try client(a, provider, try mem.concat(a, u8, &.{ caller, "const X: u8 = ", case[0], ";" }));
        errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
        try t.expectEqual(0, c.faults().len);
        const word = c.view(newest(c)).word(0);
        // `concat!` gives a text, and `line!` a number.
        try t.expectEqualStrings(case[1], mem.cutSuffix(u8, word, "u32") orelse mem.trim(u8, word, "\""));
    }
}
