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

fn build(a: A, symbols: *front.Symbols, source: []const u8) !front.Crate {
    return front.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = source,
        .read = read,
        .edition = .rust2021,
        .again = true,
    });
}

/// Each source, with the code and the label of every error that it has.
const Case = struct { []const u8, []const struct { Code, []const u8 } };

fn expect(cases: []const Case) !void {
    for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(front.Symbols);
        try symbols.init(a);
        defer symbols.deinit();
        const c = try build(a, symbols, case[0]);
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
        .{ "fn f() { 'a: loop { 'a: loop { break 'a; } } }", &.{} },
        .{ "fn f() { 'a: loop { || { 'a: loop { break 'a; } }; break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { fn g() { 'a: loop { break 'a; } } break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { const { 'a: loop { break 'a; } }; break 'a; } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { continue 'a } } m!(); } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } { m!() } } }", &.{} },
        .{ "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } 'a: loop { m!() } } }", &.{} },
        .{ "macro_rules! m { ($l:lifetime) => { loop { break $l; } } } fn f() { 'a: loop { m!('a); } }", &.{} },
        .{ "macro_rules! m { ($($t:tt)*) => { 'a: loop { $($t)* } } } fn f() { 'a: loop { m!(break 'a;); } }", &.{} },
    });
}

test "rust.names a label that no code around the jump has does not exist" {
    try expect(&.{
        .{ "fn f() { loop { break 'a; } }", &.{.{ .unresolved_label, "'a" }} },
        .{ "fn f() { 'a: loop {} break 'a; }", &.{.{ .unresolved_label, "'a" }} },
        .{ "fn f<'a>() { loop { continue 'a; } }", &.{.{ .unresolved_label, "'a" }} },
        .{ "fn f() { 'a: for _ in { break 'a; 0..1 } {} }", &.{.{ .unresolved_label, "'a" }} },
        .{ "fn f() { 'a: loop {} fn g() { loop { break 'a; } } }", &.{.{ .unresolved_label, "'a" }} },
        .{ "fn f() { 'a: loop { fn g() { loop { break 'b; } } } }", &.{.{ .unresolved_label, "'b" }} },
        .{ "fn f() { { fn g() { loop { break 'a; } } } 'a: loop {} }", &.{.{ .unresolved_label, "'a" }} },
        // A label that the template has is not the one of the call, and the other way round.
        .{ "macro_rules! m { () => { break 'a } } fn f() { 'a: loop { m!(); } }", &.{.{ .unresolved_label, "'a" }} },
        .{
            "macro_rules! m { ($e:expr) => { 'a: loop { $e } } } fn f() { m!(break 'a); }",
            &.{.{ .unresolved_label, "'a" }},
        },
        .{
            "fn f() { macro_rules! m { () => { break 'a } } 'a: loop { m!(); } }",
            &.{.{ .unresolved_label, "'a" }},
        },
        .{
            "fn f() { 'b: loop { macro_rules! m { () => { break 'a } } fn g() { 'a: loop { m!(); } } } }",
            &.{.{ .unresolved_label, "'a" }},
        },
    });
}

test "rust.names a jump does not leave its closure, constant or item" {
    try expect(&.{
        .{ "fn f() { 'a: loop { || { break 'a }; } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: loop { async { break 'a }; } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: loop { const { loop { break 'a; } }; } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: loop { let _ = [0; loop { break 'a; }]; } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: loop { const N: () = loop { break 'a; }; } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: loop { fn g() { loop { break 'a; } } } }", &.{.{ .outer_label, "'a" }} },
        .{ "fn f() { 'a: { { fn g() { fn h() { loop { break 'a; } } } } } }", &.{.{ .outer_label, "'a" }} },
        .{
            "fn f() { 'a: loop { struct S; impl S { fn g() { loop { continue 'a; } } } } }",
            &.{.{ .outer_label, "'a" }},
        },
        .{
            "fn f() { 'a: loop { mod n { pub fn g() { loop { break 'a; } } } } }",
            &.{.{ .outer_label, "'a" }},
        },
        .{
            "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } || m!(); } }",
            &.{.{ .outer_label, "'a" }},
        },
        // The nearer label is not the one that the macro names.
        .{
            "fn f() { 'a: loop { macro_rules! m { () => { break 'a } } fn g() { 'a: loop { m!(); } } } }",
            &.{.{ .outer_label, "'a" }},
        },
        .{
            "fn f() { 'a: loop { macro_rules! m { () => { fn g() { loop { break 'a; } } } } m!(); } }",
            &.{.{ .outer_label, "'a" }},
        },
        .{
            "macro_rules! m { ($l:lifetime) => { fn g() { loop { break $l; } } } } fn f() { 'a: loop { m!('a); } }",
            &.{.{ .outer_label, "'a" }},
        },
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

test "rust.names items between the macros of a loop cost no more memory than items after them" {
    const sizes = struct {
        /// How much is asked for in all, to read a loop with `count` macros and `count` functions.
        fn bytes(block: bool, mixed: bool, count: u32) !usize {
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var source: std.Io.Writer.Allocating = .init(a);
            const w = &source.writer;
            try w.writeAll("fn f() { 'a: loop {");
            for (0..2 * count) |i| {
                const macro = if (mixed) i % 2 == 0 else i < count;
                const n = if (mixed) i / 2 else i % count;
                if (macro) {
                    try w.print("macro_rules! m{d} {{ () => {{}} }} ", .{n});
                } else if (block) {
                    try w.print("{{ fn g{d}() {{}} }} ", .{n});
                } else try w.print("fn g{d}() {{}} ", .{n});
            }
            try w.writeAll("} }");
            const symbols = try a.create(front.Symbols);
            try symbols.init(a);
            defer symbols.deinit();
            var counted: testing.FailingAllocator = .init(a, .{});
            const c = try build(counted.allocator(), symbols, source.written());
            try testing.expectEqual(0, c.faults().len);
            return counted.allocated_bytes;
        }
    };
    for ([_]bool{ false, true }) |block| {
        const after = try sizes.bytes(block, false, 1024);
        const between = try sizes.bytes(block, true, 1024);
        errdefer std.debug.print("block {}: {d} bytes, and {d} after them\n", .{ block, between, after });
        try testing.expect(between < 2 * after);
    }
}
