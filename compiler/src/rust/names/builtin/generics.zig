//! Derive impl headers. Parameter starts come from the tree. Defaults belong
//! only to the original declaration, including when a closing angle and the
//! equals sign share one lexer token.
const std = @import("std");
const tree = @import("../../syntax/tree.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const View = @import("../tt.zig").View;
const Bytes = std.ArrayList(u8);
const Str = []const u8;

const Emit = struct {
    a: std.mem.Allocator,
    v: View,
    out: *Bytes,

    fn token(e: Emit, i: u32) !void {
        const word = e.v.word(i);
        if (word.len == 0) return error.DeriveMissingSpelling;
        if (e.v.tokens.tags[i] == .raw_ident) try e.out.appendSlice(e.a, "r#");
        try e.out.appendSlice(e.a, word);
    }

    fn range(e: Emit, start: u32, end: u32) !void {
        var i = start;
        while (i < end) : (i += 1) {
            try e.token(i);
            if (!e.v.origin(i).joint) try e.out.append(e.a, ' ');
        }
    }

    fn parameter(e: Emit, start: u32) !void {
        var i = start;
        var angles: usize = 0;
        var extra: usize = 0;
        while (i < e.v.tokens.tags.len) : (i += 1) {
            switch (e.v.tokens.tags[i]) {
                .l_paren, .l_brace, .l_bracket => i = e.v.mate[i],
                .open_none => return error.DeriveInvisibleDelimiter,
                .lt => angles += 1,
                .shl => angles += 2,
                .gt, .gt_eq, .shr, .shr_eq => |tag| {
                    const count: usize = if (tag == .gt or tag == .gt_eq) 1 else 2;
                    if (angles < count or (angles == count and (tag == .gt_eq or tag == .shr_eq))) {
                        extra = angles;
                        break;
                    }
                    angles -= count;
                },
                .comma, .eq => if (angles == 0) break,
                .eof => return error.DeriveMissingParameterEnd,
                else => {},
            }
        }
        try e.range(start, i);
        try e.out.appendNTimes(e.a, '>', extra);
    }
};

pub fn write(c: *const Crate, p: Place, g: tree.Index, out: *Bytes, bound: Str, packed_bound: ?Str) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const params = t.list(t.as(.generics, g).params);
    if (params.len == 0) return;
    const e: Emit = .{ .a = c.a, .v = c.view(p.buffer), .out = out };
    try out.append(c.a, '<');
    for (params, 0..) |n, i| {
        if (i != 0) try out.append(c.a, ',');
        const start = @backingInt(t.token(n));
        if (c.inactive.contains(.{ .buffer = p.buffer, .node = n })) return error.DeriveInactiveParameter;
        if (t.tag(n) != .param_type or (bound.len == 0 and packed_bound == null)) {
            try e.parameter(start);
            continue;
        }
        const x = t.as(.param_type, n);
        try e.token(start);
        try out.append(c.a, ':');
        try out.appendSlice(c.a, bound);
        if (packed_bound) |other| {
            if (bound.len != 0) try out.append(c.a, '+');
            try out.appendSlice(c.a, other);
        }
        if (x.bounds.len != 0) {
            try out.append(c.a, '+');
            try e.parameter(@backingInt(t.token(t.list(x.bounds)[0])));
        }
    }
    try out.append(c.a, '>');
}

pub fn args(c: *const Crate, p: Place, g: tree.Index, out: *Bytes) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const params = t.list(t.as(.generics, g).params);
    if (params.len == 0) return;
    const e: Emit = .{ .a = c.a, .v = c.view(p.buffer), .out = out };
    try out.append(c.a, '<');
    for (params, 0..) |n, i| {
        if (i != 0) try out.append(c.a, ',');
        const name = switch (t.get(n)) {
            inline .param_lifetime, .param_type, .param_const => |x| x.name,
            else => return error.DeriveInvalidParameter,
        };
        try e.token(@backingInt(name));
    }
    try out.append(c.a, '>');
}

pub fn predicates(c: *const Crate, p: Place, g: tree.Index, out: *Bytes) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const terms = t.list(t.as(.generics, g).where_);
    if (terms.len == 0) return;
    const e: Emit = .{ .a = c.a, .v = c.view(p.buffer), .out = out };
    const start = @backingInt(t.token(terms[0]));
    var i = @backingInt(t.token(terms[terms.len - 1]));
    var angles: usize = 0;
    const tags = e.v.tokens.tags;
    while (i < tags.len) : (i += 1) {
        switch (tags[i]) {
            .l_paren, .l_bracket => i = e.v.mate[i],
            .lt => angles += 1,
            .shl => angles += 2,
            .gt => angles -|= 1,
            .shr => angles -|= 2,
            .l_brace => {
                if (angles == 0 and tags[i - 1] != .bang) break;
                i = e.v.mate[i];
            },
            .semi => break,
            .eof => return error.DeriveMissingWhereEnd,
            else => {},
        }
    }
    try out.appendSlice(c.a, " where ");
    try e.range(start, i);
}

test "rust.builtin derive header preserves nested bounds and excludes defaults" {
    const tt = @import("../tt.zig");
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: Str) anyerror!Str {
            return "pub struct S<'a, r#type: A<B<C>, X=u8> = Y, const N: usize = 1>(&'a [r#type; N]) where r#type: D<'a>;";
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const d = c.lookup(c.table.root, .types, try c.intern("S")) orelse return error.MissingTestStruct;
    const p = c.row(d.def).place;
    const g = c.ast(p.buffer).as(.item_struct, p.node).generics;
    var out: Bytes = .empty;
    try write(&c, p, g, &out, "M", "P");
    try out.appendSlice(a, " M for S");
    try args(&c, p, g, &out);
    try predicates(&c, p, g, &out);
    const expected = try tt.lex(a, syms, "<'a,r#type:M+P+A<B<C>,X=u8>,const N:usize> M for S<'a,r#type,N> where r#type:D<'a>", .rust2021);
    const actual = try tt.lex(a, syms, out.items, .rust2021);
    try std.testing.expectEqualSlices(@import("../../syntax/tokens.zig").Tag, expected.tokens.tags, actual.tokens.tags);
    try std.testing.expectEqualSlices(@import("../../ids.zig").Symbol, expected.tokens.text, actual.tokens.text);
}
