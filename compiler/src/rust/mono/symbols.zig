//! The names of a program's functions in its symbol table, as a person reads them: `core::fmt::Formatter::pad`. A mangled
//! name says no more, is longer, and needs code in the program that turns it back for a backtrace. Debuggers and profilers
//! show a name that they do not know as it is. The instances of one definition have one name.
const std = @import("std");
const A = std.mem.Allocator;
const ids = @import("../ids.zig");
const Def = ids.Def;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const dispatch = @import("dispatch.zig");
const show = @import("../types/show.zig");
const S = []const u8;

/// One name for each of `count` functions. Those behind `owners` came from no definition. What the program exports
/// keeps its own name. A definition whose header has a fault is named without it.
pub fn of(a: A, q: *Worker, owners: []const Def, count: usize) A.Error![]const S {
    var scopes: std.AutoHashMapUnmanaged(Def, S) = .empty;
    defer scopes.deinit(a);
    const names = try a.alloc(S, count);
    for (names, 0..) |*name, i| {
        const owner: ?Def = if (i < owners.len and !owners[i].isMade()) owners[i] else null;
        if (owner) |d| if (dispatch.exported(q, d)) |own| {
            name.* = q.text(own);
            continue;
        };
        name.* = if (owner) |d| try scope(a, q, &scopes, d) else "made by the compiler";
    }
    return names;
}

/// Specializations come after the functions with an owner and the rows of the sampler, whose numbers stay.
pub fn expanded(a: A, names: []const S, count: usize) ![]const S {
    if (names.len == 0 or names.len == count) return names;
    if (count < names.len) return error.InvalidSymbol;
    const all = try a.alloc(S, count);
    @memcpy(all[0..names.len], names);
    @memset(all[names.len..], "specialized");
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
    for (names[1..]) |name| try t.expectEqualStrings("specialized", name);
    try t.expectEqual(0, (try expanded(a, &.{}, 3)).len);
    try t.expectError(error.InvalidSymbol, expanded(a, names, 2));
}

/// The path of `d`.
fn scope(a: A, q: *Worker, scopes: *std.AutoHashMapUnmanaged(Def, S), d: Def) A.Error!S {
    if (scopes.get(d)) |known| return known;
    var out: std.Io.Writer.Allocating = .init(a);
    write(a, q, scopes, &out.writer, d) catch return error.OutOfMemory;
    try scopes.put(a, d, out.written());
    return out.written();
}

fn write(a: A, q: *Worker, scopes: *std.AutoHashMapUnmanaged(Def, S), w: *std.Io.Writer, d: Def) !void {
    // `<T as Trait>` says where it belongs without the module that it lies in.
    if (q.kind(d) == .impl) return visible(w, try header(a, q, d));
    const above = if (q.parent(d)) |up| try scope(a, q, scopes, up) else "";
    try w.writeAll(above);
    const text = q.text(q.name(d));
    // A block that has items of its own. No path goes through it.
    if (text.len == 0 and q.kind(d) == .module) return;
    if (above.len != 0) try w.writeAll("::");
    if (text.len != 0) return visible(w, text);
    try w.print("{{{{{t}}}}}", .{q.kind(d)});
}

fn header(a: A, q: *Worker, d: Def) A.Error!S {
    const imp = q.impl(d) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return "<impl>",
    };
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    print(w, q, imp.self, if (imp.trait) |t| t.def else null) catch return error.OutOfMemory;
    return out.written();
}

fn print(w: *std.Io.Writer, q: *Worker, self: @import("../types/ty.zig").Term, trait: ?Def) !void {
    try w.writeByte('<');
    try show.writePaths(w, q.types, q, self);
    if (trait) |t| {
        try w.writeAll(" as ");
        try show.path(w, q, t);
    }
    try w.writeByte('>');
}

/// A constant in a type can hold any character. A zero ends a name, and a new line ends a row of a profile.
fn visible(w: *std.Io.Writer, text: S) !void {
    for (text) |c| if (std.ascii.isControl(c)) try w.print("\\x{x:0>2}", .{c}) else try w.writeByte(c);
}

test "rust.mono symbols are what a person reads, on one line" {
    const t = std.testing;
    for ([_][2]S{
        .{ "push", "push" },
        .{ "<&[u8] as core::fmt::Debug>", "<&[u8] as core::fmt::Debug>" },
        .{ "\u{e9}t", "\u{e9}t" },
        .{ "<S<'\n'>>\x00", "<S<'\\x0a'>>\\x00" },
    }) |case| {
        var out: std.Io.Writer.Allocating = .init(t.allocator);
        defer out.deinit();
        try visible(&out.writer, case[0]);
        try t.expectEqualStrings(case[1], out.written());
    }
}
