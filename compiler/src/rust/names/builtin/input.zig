//! The tuple in the expansion tree gives late resolution exactly the operand
//! expressions. Its opening token identifies the HIR input, including zero args.
const std = @import("std");
const tt = @import("../tt.zig");
const ids = @import("../../ids.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const format = @import("../format.zig");
const assembly = @import("asm.zig");
const tokens = @import("../../syntax/tokens.zig");
const Tokens = tokens.Tokens;
const A = std.mem.Allocator;
const Input = union(enum) { format: format.Input, assembly: assembly.Input };
pub const State = struct {
    inputs: std.AutoHashMapUnmanaged(ids.Span, Input) = .empty,
    globals: std.AutoHashMapUnmanaged(Place, assembly.Input) = .empty,
};

const Builder = struct {
    c: *Crate,
    v: tt.View,
    target: ids.Buffer,
    tags: std.ArrayList(tokens.Tag) = .empty,
    text: std.ArrayList(ids.Symbol) = .empty,
    origins: std.ArrayList(Tokens.Origin) = .empty,

    fn one(b: *Builder, tag: tokens.Tag, sym: ids.Symbol, at: u32) !void {
        try b.tags.append(b.c.a, tag);
        try b.text.append(b.c.a, sym);
        var o = b.v.origin(at);
        o.joint = false;
        try b.origins.append(b.c.a, o);
    }
    fn copy(b: *Builder, start: u32, end: u32) !void {
        try b.tags.appendSlice(b.c.a, b.v.tokens.tags[start..end]);
        try b.text.appendSlice(b.c.a, b.v.tokens.text[start..end]);
        for (start..end) |i| try b.origins.append(b.c.a, b.v.origin(@intCast(i)));
    }
    fn mark(b: *Builder) ids.Span {
        return .{ .buffer = b.target, .token = @intCast(b.tags.items.len) };
    }
    fn operand(b: *Builder, r: anytype) !void {
        try b.copy(r.start, r.end);
        try b.one(.comma, .empty, r.start);
    }
    fn input(b: *Builder, at: u32, x: Input) !void {
        try b.c.builtins.inputs.put(b.c.a, b.mark(), x);
        try b.one(.l_paren, .empty, at);
        switch (x) {
            .format => |f| for (f.args) |arg| switch (arg) {
                .expr => |e| try b.operand(e),
                .capture => |s| {
                    try b.one(.ident, s, f.literal);
                    try b.one(.comma, .empty, f.literal);
                },
            },
            .assembly => |s| for (s.ranges) |r| try b.operand(r),
        }
        try b.one(.r_paren, .empty, at);
    }
    fn finish(b: *Builder, at: u32) !Tokens {
        try b.one(.eof, .empty, at);
        return .{ .tags = b.tags.items, .text = b.text.items, .origin = b.origins.items, .edition = b.v.tokens.editionAt(at) };
    }
};

pub fn lang(c: *const Crate, h: *const Crate, word: []const u8) ?ids.Def {
    for (h.langItems()) |x| if (std.mem.eql(u8, h.text(x.name), word)) return x.def;
    for (c.options.libraries) |lib| for (lib.langItems()) |x| if (std.mem.eql(u8, lib.text(x.name), word)) return x.def;
    return null;
}

pub fn expand(c: *Crate, h: *const Crate, p: Place, key: anytype, start: u32, end: u32, target: ids.Buffer) !Tokens {
    const v = c.view(p.buffer);
    var b: Builder = .{ .c = c, .v = v, .target = target };
    switch (key) {
        .@"asm", .naked_asm, .global_asm => {
            const x = try assembly.parse(c.a, v, start, end, if (key == .@"asm") .inline_ else if (key == .naked_asm) .naked else .global);
            if (key == .global_asm) {
                try c.builtins.globals.put(c.a, p, x);
                return error.BuiltinReported;
            }
            try b.input(start, .{ .assembly = x });
        },
        .format_args, .format_args_nl, .const_format_args => try b.input(start, .{ .format = try format.arguments(c.a, v, start, end, key == .format_args_nl) }),
        .assert, .core_panic, .std_panic, .unreachable_ => {
            var msg = start;
            if (key == .assert) {
                if (start >= end) return error.MissingPredicate;
                var parsed = try @import("../../syntax/parse.zig").parse(c.a, &v.tokens, .expr, start);
                defer parsed.tree.deinit(c.a);
                if (parsed.tree.errors.items.len != 0 or parsed.end >= end or v.tokens.tags[parsed.end] != .comma) return error.InvalidPredicate;
                msg = parsed.end + 1;
                try b.one(.kw_if, try c.intern("if"), start);
                try b.one(.bang, .empty, start);
                try b.one(.l_paren, .empty, start);
                try b.copy(start, parsed.end);
                try b.one(.r_paren, .empty, start);
                try b.one(.l_brace, .empty, start);
            }
            const plain = msg == end;
            if (!plain and key == .unreachable_) return error.UnreachableFormatPrefix;
            const callee = lang(c, h, if (plain) "panic" else "panic_fmt") orelse return error.MissingLanguageItem;
            const args = if (plain) null else try format.arguments(c.a, v, msg, end, false);
            try c.direct.put(c.a, b.mark(), callee);
            try b.one(.ident, c.row(callee).name, start);
            try b.one(.l_paren, .empty, start);
            if (args) |f| try b.input(msg, .{ .format = f }) else try b.one(.str_lit, try c.intern(if (key == .unreachable_) "\"internal error: entered unreachable code\"" else "\"explicit panic\""), start);
            try b.one(.r_paren, .empty, start);
            if (key == .assert) try b.one(.r_brace, .empty, start);
        },
        else => return error.UnsupportedBuiltin,
    }
    return b.finish(end);
}
