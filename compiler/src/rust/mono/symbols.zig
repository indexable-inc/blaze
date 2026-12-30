//! The names of a program's functions in its symbol table, in the older of rustc's two forms, which debuggers,
//! profilers and the backtraces of `std` read: `_ZN`, each part of the path after its length, a hash part and `E`.
const std = @import("std");
const A = std.mem.Allocator;
const ids = @import("../ids.zig");
const Def = ids.Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const dispatch = @import("dispatch.zig");
const show = @import("../types/show.zig");
const S = []const u8;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;

/// One name for each of `count` functions. Those behind `owners` came from no definition. What the program exports
/// keeps its own name. The hash part is the number of the function, which tells the instances of one definition apart.
/// A definition whose header has a fault is named without it.
pub fn of(a: A, q: *Worker, owners: []const Def, count: usize) A.Error![]const S {
    var scopes: std.AutoHashMapUnmanaged(Def, S) = .empty;
    defer scopes.deinit(a);
    const names = try a.alloc(S, count);
    for (names, 0..) |*name, i| {
        const owner: ?Def = if (i < owners.len and !owners[i].isMade()) owners[i] else null;
        if (owner) |d| {
            if (dispatch.exported(q, d)) |own| {
                name.* = q.text(own);
                continue;
            }
        }
        const path: S = if (owner) |d| try scope(a, q, &scopes, d) else part("made_by_the_compiler");
        name.* = try fmt.allocPrint(a, "_ZN{s}17h{x:0>16}E", .{ path, i });
    }
    return names;
}

// Specializations are appended after the source owners and sampler rows.
// Preserve every original index and give each private copy its own name.
pub fn expanded(a: A, names: []const S, count: usize) ![]const S {
    if (names.len == 0 or names.len == count) return names;
    if (count < names.len) return error.InvalidSymbol;
    const all = try a.alloc(S, count);
    @memcpy(all[0..names.len], names);
    for (all[names.len..], names.len..) |*name, i| {
        name.* = try fmt.allocPrint(a, "_ZN{s}17h{x:0>16}E", .{ part("specialized"), i });
    }
    return all;
}

test "specialized symbols extend source names without enabling stripped names" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const names = try expanded(a, &.{"entry"}, 3);
    try t.expectEqual(3, names.len);
    try t.expectEqualStrings("entry", names[0]);
    try t.expect(!mem.eql(u8, names[1], names[2]));
    try t.expectEqual(0, (try expanded(a, &.{}, 3)).len);
    try t.expectError(error.InvalidSymbol, expanded(a, names, 2));
}

fn part(comptime text: S) S {
    return fmt.comptimePrint("{d}{s}", .{ text.len, text });
}

/// The parts of the path of `d`.
fn scope(a: A, q: *Worker, scopes: *std.AutoHashMapUnmanaged(Def, S), d: Def) A.Error!S {
    if (scopes.get(d)) |known| return known;
    var out: Io.Writer.Allocating = .init(a);
    if (q.kind(d) == .impl) {
        // `<T as Trait>` says where it belongs without the module that it lies in.
        try length(a, &out.writer, try header(a, q, d));
    } else {
        if (q.parent(d)) |up| out.writer.writeAll(try scope(a, q, scopes, up)) catch return error.OutOfMemory;
        const text = q.text(q.name(d));
        // A block that has items of its own. No path goes through it.
        if (text.len != 0 or q.kind(d) != .module) {
            try length(a, &out.writer, if (text.len != 0) text else try fmt.allocPrint(a, "{{{{{t}}}}}", .{q.kind(d)}));
        }
    }
    try scopes.put(a, d, out.written());
    return out.written();
}

fn header(a: A, q: *Worker, d: Def) A.Error!S {
    const imp = q.impl(d) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return "<impl>",
    };
    var out: Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    print(w, q, imp.self, if (imp.trait) |t| t.def else null) catch return error.OutOfMemory;
    return out.written();
}

fn print(w: *Io.Writer, q: *Worker, self: @import("../types/ty.zig").Term, trait: ?Def) !void {
    try w.writeByte('<');
    try show.writePaths(w, q.types, q, self);
    if (trait) |t| {
        try w.writeAll(" as ");
        try show.path(w, q, t);
    }
    try w.writeByte('>');
}

fn length(a: A, w: *Io.Writer, text: S) A.Error!void {
    var out: Io.Writer.Allocating = .init(a);
    defer out.deinit();
    escape(&out.writer, text) catch return error.OutOfMemory;
    w.print("{d}{s}", .{ out.written().len, out.written() }) catch return error.OutOfMemory;
}

/// What a symbol cannot hold is spelled out. A part starts with a letter or `_`. `spelled` in
/// `tools/dev/asm_match.zig` reads it back.
fn escape(w: *Io.Writer, text: S) !void {
    if (text.len != 0 and !std.ascii.isAlphabetic(text[0]) and text[0] != '_') try w.writeByte('_');
    var i: usize = 0;
    while (i < text.len) {
        if (mem.startsWith(u8, text[i..], "::")) {
            try w.writeAll("..");
            i += 2;
            continue;
        }
        const n = std.unicode.utf8ByteSequenceLength(text[i]) catch unreachable;
        const c = std.unicode.utf8Decode(text[i..][0..n]) catch unreachable;
        i += n;
        switch (c) {
            '@' => try w.writeAll("$SP$"),
            '*' => try w.writeAll("$BP$"),
            '&' => try w.writeAll("$RF$"),
            '<' => try w.writeAll("$LT$"),
            '>' => try w.writeAll("$GT$"),
            '(' => try w.writeAll("$LP$"),
            ')' => try w.writeAll("$RP$"),
            ',' => try w.writeAll("$C$"),
            'a'...'z', 'A'...'Z', '0'...'9', '_', '.' => try w.writeByte(@intCast(c)),
            else => try w.print("$u{x}$", .{c}),
        }
    }
}

test "rust.mono symbols spell what a linker cannot hold" {
    const t = std.testing;
    for ([_][2]S{
        .{ "push", "4push" },
        .{ "<&[u8] as core::fmt::Debug>", "51_$LT$$RF$$u5b$u8$u5d$$u20$as$u20$core..fmt..Debug$GT$" },
        .{ "{{closure}}", "25_$u7b$$u7b$closure$u7d$$u7d$" },
        .{ "\u{e9}t", "6_$ue9$t" },
        .{ "<K<-1>>", "21_$LT$K$LT$$u2d$1$GT$$GT$" },
        .{ "<K<'\\n'>>", "31_$LT$K$LT$$u27$$u5c$n$u27$$GT$$GT$" },
    }) |case| {
        var out: Io.Writer.Allocating = .init(t.allocator);
        defer out.deinit();
        try length(t.allocator, &out.writer, case[0]);
        const want = case[1];
        const digits = mem.findNone(u8, want, "0123456789").?;
        try t.expectEqualStrings(want[digits..], out.written()[mem.findNone(u8, out.written(), "0123456789").?..]);
        try t.expectEqual(
            want.len - digits,
            try fmt.parseInt(usize, out.written()[0..mem.findNone(u8, out.written(), "0123456789").?], 10),
        );
    }
}
