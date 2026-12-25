//! `to_blaze count DIR`: how often each Zig construct is written, most used first.
const std = @import("std");
const Program = @import("program.zig").Program;
const A = std.mem.Allocator;
const mem = std.mem;

pub const Counts = struct {
    map: std.array_hash_map.String(u32) = .empty,

    pub fn add(self: *Counts, a: A, key: []const u8) !void {
        const slot = try self.map.getOrPut(a, key);
        if (!slot.found_existing) {
            slot.key_ptr.* = try a.dupe(u8, key);
            slot.value_ptr.* = 0;
        }
        slot.value_ptr.* += 1;
    }

    /// Most used first; equal counts by name, so that two runs print the same table.
    pub fn sort(self: *Counts) void {
        const Order = struct {
            keys: []const []const u8,
            values: []const u32,

            pub fn lessThan(s: @This(), l: usize, r: usize) bool {
                if (s.values[l] != s.values[r]) return s.values[l] > s.values[r];
                return mem.lessThan(u8, s.keys[l], s.keys[r]);
            }
        };
        self.map.sort(Order{ .keys = self.map.keys(), .values = self.map.values() });
    }

    pub fn print(self: *Counts, out: *std.Io.Writer, title: []const u8, limit: usize) !void {
        self.sort();
        try out.print("\n{s} ({d} kinds)\n", .{ title, self.map.count() });
        for (self.map.keys(), self.map.values(), 0..) |key, value, i| {
            if (i == limit) break;
            try out.print("{d:>7}  {s}\n", .{ value, key });
        }
    }
};

pub fn run(a: A, program: *Program, out: *std.Io.Writer, limit: usize) !void {
    var nodes: Counts = .{};
    var builtins: Counts = .{};
    var library: Counts = .{};
    var words: Counts = .{};
    var lines: usize = 0;
    for (program.files.items) |file| {
        const tree = &file.tree;
        lines += mem.count(u8, tree.source, "\n");
        for (0..tree.nodes.len) |i| {
            const node: std.zig.Ast.Node.Index = @fromBackingInt(@intCast(i));
            const tag = tree.nodeTag(node);
            try nodes.add(a, @tagName(tag));
            const text = tree.tokenSlice(tree.nodeMainToken(node));
            switch (tag) {
                .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => try builtins.add(
                    a,
                    text,
                ),
                // Only the longest chain: `std.mem` inside `std.mem.eql` starts the same source text.
                .field_access => {
                    const source = tree.getNodeSource(node);
                    const next = tree.lastToken(node) + 1;
                    if (mem.startsWith(u8, source, "std.") and tree.tokenTag(next) != .period and
                        mem.indexOfAny(u8, source, "( \n[") == null) try library.add(a, source);
                },
                else => {},
            }
        }
        for (tree.tokens.items(.tag)) |tag| switch (tag) {
            .keyword_anytype,
            .keyword_comptime,
            .keyword_inline,
            .keyword_packed,
            .keyword_extern,
            .keyword_align,
            .keyword_volatile,
            .keyword_threadlocal,
            .keyword_callconv,
            .keyword_test,
            .keyword_struct,
            .keyword_enum,
            .keyword_union,
            .keyword_opaque,
            .keyword_noalias,
            .keyword_allowzero,
            => try words.add(a, @tagName(tag)[8..]),
            else => {},
        };
    }
    try out.print("{d} files, {d} lines\n", .{ program.files.items.len, lines });
    try words.print(out, "words", limit);
    try nodes.print(out, "syntax nodes", limit);
    try builtins.print(out, "builtins", limit);
    try library.print(out, "standard library paths", limit);
}
