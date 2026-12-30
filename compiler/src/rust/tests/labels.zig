//! Which label a jump names, and why it cannot reach one: rustc's E0426 and E0767.
const std = @import("std");
const front = @import("../names/crate.zig");
const Code = @import("../names/defs.zig").Code;
const heap = std.heap;
const testing = std.testing;
const A = std.mem.Allocator;

fn read(_: A, source: []const u8) anyerror![]const u8 {
    return source;
}

const Error = struct { Code, []const u8 };

/// Each source has one error: `code`, for the label `'a`.
fn expectOne(code: Code, sources: []const []const u8) !void {
    for (sources) |source| try expect(&.{.{ source, &.{.{ code, "'a" }} }});
}

/// Each source, with the code and the label of every error that it has.
fn expect(cases: []const struct { []const u8, []const Error }) !void {
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(front.Symbols);
        try symbols.init(a);
        defer symbols.deinit();
        const c = try front.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = read,
            .edition = .rust2021,
        });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(case[1].len, c.faults().len);
        for (case[1], c.faults()) |want, fault| {
            try testing.expectEqual(want[0], fault.code);
            try testing.expectEqualStrings(want[1], fault.text);
            // The error stands at the label, and not at the word before it.
            try testing.expectEqualStrings(want[1], c.view(fault.place.buffer).word(@backingInt(fault.token)));
        }
    }
}

test "rust.names a label that is in scope is reached" {
    try expect(&.{
        .{ "fn f() { 'a: loop { loop { break 'a; } } }", &.{} },
        .{ "fn f() { 'a: { if true { break 'a; } } }", &.{} },
        // The condition of a `while` is inside its label, as rustc has it.
        .{ "fn f() { 'a: while { break 'a } {} }", &.{} },
        .{ "fn f() { 'a: while true { loop { continue 'a; } } }", &.{} },
        .{ "fn f() { 'a: for _ in 0..1 { loop { continue 'a; } } }", &.{} },
        .{ "fn f() { 'a: loop { 'a: loop { break 'a; } } }", &.{} },
        .{ "fn f() { 'a: loop { || { 'a: loop { break 'a; } }; break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { fn g() { 'a: loop { break 'a; } } break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { const { 'a: loop { break 'a; } }; break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { continue 'a } } m!(); } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } { m!() } } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } 'a: loop { m!() } } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } use m as k; { k!() } } }", &.{} },
        .{
            "fn f() { 'a: loop { macro_rules! k { () => { macro_rules! m { () => { break 'a } } } } k!(); m!(); } }",
            &.{},
        },
        .{ "macro_rules! m { ($l:lifetime) => { loop { break $l; } } } fn f() { 'a: loop { m!('a); } }", &.{} },
        .{ "macro_rules! m { ($($t:tt)*) => { 'a: loop { $($t)* } } } fn f() { 'a: loop { m!(break 'a;); } }", &.{} },
    });
}

test "rust.names a label that no code around the jump has does not exist" {
    try expectOne(.unresolved_label, &.{
        "fn f() { loop { break 'a; } }",
        "fn f() { 'a: loop {} break 'a; }",
        "fn f<'a>() { loop { continue 'a; } }",
        "fn f() { 'a: for _ in { break 'a; 0..1 } {} }",
        "struct S<const N: usize>; fn f() { 'a: for S::<{ loop { break 'a; } }> in [S::<0>] {} }",
        "fn f() { 'a: loop {} fn g() { loop { break 'a; } } }",
        "fn f() { 'b: loop { fn g() { loop { break 'a; } } } }",
        "fn f() { { fn g() { loop { break 'a; } } } 'a: loop {} }",
        // A label that the template has is not the one of the call, and the other way round.
        "macro_rules! m { () => { break 'a } } fn f() { 'a: loop { m!(); } }",
        "macro_rules! m { ($e:expr) => { 'a: loop { $e } } } fn f() { m!(break 'a); }",
        "fn f() { macro_rules! m { () => { break 'a } } 'a: loop { m!(); } }",
        "fn f() { 'b: loop { macro_rules! m { () => { break 'a } } fn g() { 'a: loop { m!(); } } } }",
        // A macro that is called by its path knows no label where its declaration is not around the call and before it.
        "fn f() { 'a: loop { #[macro_export] macro_rules! m { () => { break 'a } } } loop { crate::m!(); } }",
        "fn f() { 'a: loop { #[macro_export] macro_rules! m { () => { break 'a } } } } fn g() { 'a: loop { crate::m!(); } }",
        "fn f() { 'a: { { #[macro_export] macro_rules! m { () => { break 'a } } } mod n { fn g() { loop { crate::m!(); } } } } }",
        "fn f() { 'a: loop { k!(); macro_rules! m { () => { break 'a } } use m as k; } }",
        "fn f() { 'a: loop { fn g() { loop { k!(); } } macro_rules! m { () => { break 'a } } use m as k; } }",
        "fn f() { 'a: loop { { k!(); } macro_rules! m { () => { { fn g() { loop { break 'a; } } } } } use m as k; } }",
        "fn f() { 'a: loop { k!(); macro_rules! m { () => { fn g() { loop { break 'a; } } } } use m as k; } }",
        // Nor does one that such a macro wrote, wherever it is called.
        "fn f() { 'a: loop { j!(); macro_rules! k { () => { macro_rules! m { () => { break 'a } } } } use k as j; m!(); } }",
        "fn f() { 'a: loop { j!(); macro_rules! k { () => { macro_rules! m { () => { break 'a } } } } use k as j; fn g() { loop { m!(); } } } }",
    });
}

test "rust.names a jump does not leave its closure, async block, constant or item" {
    try expectOne(.outer_label, &.{
        "fn f() { 'a: loop { || { break 'a }; } }",
        "fn f() { 'a: loop { async { break 'a }; } }",
        "fn f() { 'a: loop { const { loop { break 'a; } }; } }",
        "fn f() { 'a: loop { let _ = [0; loop { break 'a; }]; } }",
        "fn f() { 'a: loop { const N: () = loop { break 'a; }; } }",
        "fn f() { 'a: loop { fn g() { loop { break 'a; } } } }",
        "fn f() { 'a: { { fn g() { fn h() { loop { break 'a; } } } } } }",
        "fn f() { 'a: loop { struct S; impl S { fn g() { loop { continue 'a; } } } } }",
        "fn f() { 'a: loop { mod n { pub fn g() { loop { break 'a; } } } } }",
        "fn f() { 'a: loop { struct S([u8; loop { break 'a; }]); } }",
        "fn f() { 'a: loop { struct S<const N: usize = { loop { break 'a; } }>; } }",
        "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } || m!(); } }",
        "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } { fn g() { loop { m!(); } } } } }",
        "macro_rules! m { () => { break 'b } } fn f() { 'a: loop { macro_rules! m { () => { break 'a } } { fn g() { loop { m!(); } } } } }",
        "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } use m as k; { fn g() { loop { k!(); } } } } }",
        "fn f() { 'a: loop { macro_rules! m { () => { fn g() { loop { break 'a; } } } } use m as k; k!(); } }",
        "fn f() { 'a: loop { macro_rules! k { () => { macro_rules! m { () => { break 'a } } } } k!(); fn g() { loop { m!(); } } } }",
        // The nearer label is not the one that the macro names.
        "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } fn g() { 'a: loop { m!(); } } } }",
        "fn f() { 'a: loop { macro_rules! m { () => { fn g() { loop { break 'a; } } } } m!(); } }",
        "macro_rules! m { ($l:lifetime) => { fn g() { loop { break $l; } } } } fn f() { 'a: loop { m!('a); } }",
    });
}

test "rust.names one body can have jumps of both kinds" {
    try expect(&.{
        .{
            "fn f() { 'outer: loop { let _ = || break 'outer; break 'missing; } }",
            &.{ .{ .outer_label, "'outer" }, .{ .unresolved_label, "'missing" } },
        },
        .{
            "macro_rules! m { ($l:lifetime) => { || break $l; break 'a; } } fn f() { 'a: loop { m!('a); } }",
            &.{ .{ .outer_label, "'a" }, .{ .unresolved_label, "'a" } },
        },
    });
}
