//! Attributes and item restrictions.
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const paths = @import("paths.zig");

pub fn attrs(p: *P, inner: bool) E!t.List {
    const m = p.mark();
    while (true) {
        const at = p.at();
        if (if (inner) p.eat(.doc_inner) else p.eat(.doc_outer)) {
            try p.push(try p.add(at, .{ .doc = .{ .inner = if (inner) .inner else .outer } }));
            continue;
        }
        if (p.tag() != .pound or (p.peek(1) == .bang) != inner) break;
        _ = p.bump();
        if (inner) _ = p.bump();
        _ = try p.expect(.l_bracket);
        try p.push(try attribute(p, at, inner));
        _ = try p.expect(.r_bracket);
    }
    if (p.mark() == m) return .{};
    return p.finish(m);
}

pub fn merge(p: *P, x: t.List, y: t.List) E!t.List {
    if (x.len == 0) return y;
    if (y.len == 0) return x;
    const m = p.mark();
    for (p.tree.list(x)) |n| try p.push(n);
    for (p.tree.list(y)) |n| try p.push(n);
    return p.finish(m);
}

pub fn meta(p: *P) E!t.Index {
    return attribute(p, p.at(), false);
}

fn attribute(p: *P, at: t.Token, inner: bool) E!t.Index {
    // `#[$m]` that a procedural macro returns has the whole attribute in its group, `#[$t(..)]` only the path.
    const grouped = p.eat(.open_none);
    const unsafe_ = p.eat(.kw_unsafe);
    if (unsafe_) _ = try p.expect(.l_paren);
    const path = try paths.path(p, .simple);
    const open = grouped and !p.eat(.close_none);
    const start = p.at();
    switch (p.tag()) {
        .l_brace, .l_bracket, .l_paren => _ = try p.group(),
        .eq => {
            _ = p.bump();
            _ = try @import("expr.zig").expr(p);
        },
        else => {},
    }
    const end = p.at();
    if (unsafe_) _ = try p.expect(.r_paren);
    if (open) _ = try p.expect(.close_none);
    return p.add(at, .{ .attr = .{ .path = path, .inner = if (inner) .inner else .outer, .is_unsafe = if (unsafe_) .yes else .no, .args = .{ .start = start, .end = end } } });
}

pub fn vis(p: *P) E!t.Index {
    const at = p.at();
    if (!p.eat(.kw_pub)) return .none;
    // pub (T, U) is a public tuple field.
    if (p.tag() == .l_paren and switch (p.peek(1)) {
        .kw_in => true,
        .kw_self, .kw_crate, .kw_super => p.peek(2) == .r_paren,
        else => false,
    }) return restricted(p, at);
    return p.add(at, .{ .visibility = .{ .kind = .public, .path = .none } });
}

pub fn restricted(p: *P, at: t.Token) E!t.Index {
    _ = try p.expect(.l_paren);
    const kind: t.VisKind = switch (p.tag()) {
        .kw_crate => .crate,
        .kw_self => .self,
        .kw_super => .super,
        .kw_in => .in_path,
        else => return p.fail("expected visibility restriction"),
    };
    _ = p.bump();
    const path: t.Index = if (kind == .in_path) try paths.path(p, .simple) else .none;
    _ = try p.expect(.r_paren);
    return p.add(at, .{ .visibility = .{ .kind = kind, .path = path } });
}

test "rust.syntax an attribute in the group of a macro's fragment" {
    const std = @import("std");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(@import("../symbols.zig").Symbols);
    try s.init(a);
    defer s.deinit();
    // Braces stand for the group, which no source can write.
    for ([_]struct { []const u8, u32 }{
        .{ "#[{a(b)}] struct S;", 0 },
        .{ "#[{a = 1}] struct S;", 0 },
        .{ "#[{a}] struct S;", 0 },
        .{ "#[{a}(b)] struct S;", 0 },
        .{ "#[{unsafe(a(b))}] struct S;", 0 },
        .{ "#[unsafe({a}(b))] struct S;", 0 },
        .{ "#[{a(b)} c] struct S;", 1 },
        .{ "#[{a(b) c}] struct S;", 1 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const input = try @import("source.zig").lex(a, s, case[0], .rust2024);
        for (@constCast(input.tags)) |*tag| tag.* = switch (tag.*) {
            .l_brace => .open_none,
            .r_brace => .close_none,
            else => |x| x,
        };
        const got = try @import("parse.zig").parse(a, &input, .file, 0);
        try std.testing.expectEqual(case[1], got.tree.errors.items.len);
    }
}
