//! Paths, generic arguments, parameters and predicates.
const std = @import("std");
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;
const Symbol = @import("../ids.zig").Symbol;
const known = @import("../symbols.zig").known;
const types = @import("types.zig");
const expr = @import("expr.zig");
const attrs = @import("attrs.zig").attrs;

pub const Mode = enum { ty, expr, simple };

/// Not `begins(.lt)`: after a type `<=` compares, as in `x as u8 <= y`.
fn lt(tag: Tag) bool {
    return tag == .lt or tag == .shl or tag == .l_arrow;
}

fn segmentName(p: *P) E!t.Token {
    return switch (p.tag()) {
        .kw_self, .kw_Self, .kw_super, .kw_crate => p.bump(),
        else => p.name(),
    };
}

/// `.name`, or the `.` of `.{ .. }`: the type is the one expected at that place.
pub fn omitted(p: *P) E!t.Index {
    const at = try p.expect(.dot);
    const mark = p.mark();
    if (p.tag() != .l_brace) {
        const name = p.at();
        _ = try p.name();
        try p.push(try p.add(name, .{ .segment = .{ .args = .none } }));
    }
    return p.add(at, .{ .path = .{
        .global = .expected,
        .qself = .none,
        .trait_len = 0,
        .segments = try p.finish(mark),
    } });
}

pub fn path(p: *P, mode: Mode) E!t.Index {
    // `#[$t]` with `$t:ty`: a captured type that is a path serves as one.
    if (mode == .simple and p.eat(.open_none)) {
        const inner = try path(p, .simple);
        _ = try p.expect(.close_none);
        return inner;
    }
    const at = p.at();
    const mark = p.mark();
    var qself: t.Index = .none;
    var trait_len: u32 = 0;
    var global = false;
    if (mode != .simple and lt(p.tag())) {
        _ = try p.expect(.lt);
        qself = try types.ty(p);
        if (p.eat(.kw_as)) {
            // `<T as $t>::x` with `$t:ty`: a captured type that is a path is the whole trait.
            const grouped = p.eat(.open_none);
            global = p.eat(.colon_colon);
            try segments(p, .ty);
            if (grouped) _ = try p.expect(.close_none);
            trait_len = @intCast(p.mark() - mark);
        }
        _ = try p.expect(.gt);
        _ = try p.expect(.colon_colon);
    } else global = p.eat(.colon_colon);
    try segments(p, mode);
    return p.add(at, .{ .path = .{
        .global = if (global) .yes else .no,
        .qself = qself,
        .trait_len = trait_len,
        .segments = try p.finish(mark),
    } });
}

/// The `<` of a fragment `$p:path` or `$t:ty`, which starts arguments wherever the fragment is put.
pub fn captured(p: *P, ahead: u32) bool {
    return lt(p.peek(ahead)) and p.tokens.origin != .file and p.tokens.origin.at(p.pos + ahead).arguments;
}

// After a where bound these parentheses introduce the product fields.
fn productFields(p: *P) bool {
    if (p.tag() != .l_paren or p.tokens.editionAt(p.pos) != .blaze2027) return false;
    return p.namedElement(1) or p.peek(1) == .kw_pub or p.peek(1) == .doc_outer or
        p.peek(1) == .pound or (p.peek(1) == .kw_unsafe and p.peek(3) == .colon);
}

fn segments(p: *P, mode: Mode) E!void {
    while (true) {
        const name = try segmentName(p);
        var args: t.Index = .none;
        if (mode != .simple) {
            const fish = p.tag() == .colon_colon and (lt(p.peek(1)) or (mode == .ty and p.peek(1) == .l_paren));
            if (fish) _ = p.bump();
            if (fish or mode == .ty or captured(p, 0)) {
                if (lt(p.tag())) {
                    args = try angles(p);
                } else if (p.tag() == .l_paren) {
                    // `Name(field: T)` ends the path before the group. A later macro
                    // arm can match the two separately. `Fn(m::T)` stays one path.
                    if (fish or (!productFields(p) and (!p.identAt(1) or p.peek(2) != .colon))) args = try parens(p);
                }
            }
        }
        try p.push(try p.add(name, .{ .segment = .{ .args = args } }));
        if (p.tag() != .colon_colon) break;
        if (mode == .simple and (p.peek(1) == .star or p.peek(1) == .l_brace)) break;
        _ = p.bump();
    }
}

fn parens(p: *P) E!t.Index {
    const at = p.bump();
    if (p.eat(.dot_dot)) {
        _ = try p.expect(.r_paren);
        return p.add(at, .{ .rtn_args = .{} });
    }
    const mark = p.mark();
    while (p.tag() != .r_paren) {
        try p.push(try types.ty(p));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_paren);
    const inputs = try p.finish(mark);
    const output = if (p.eat(.arrow)) try types.answer(p) else t.Index.none;
    return p.add(at, .{ .paren_args = .{ .inputs = inputs, .output = output } });
}

/// An empty list says what no list says: `T<>` is `T`, also where arguments are not allowed.
pub fn angles(p: *P) E!t.Index {
    try p.enter();
    defer p.leave();
    const at = try p.expect(.lt);
    const mark = p.mark();
    while (!p.begins(.gt)) {
        try p.push(try argument(p));
        if (!p.eat(.comma)) break;
    }
    var length: t.Index = .none;
    if (p.mark() != mark and p.tag() == .semi and p.tokens.editionAt(p.pos) == .blaze2027) {
        _ = p.bump();
        if (!p.ident() or !p.beginsAt(1, .gt)) return p.fail("expected a length name after `;`");
        length = try path(p, .simple);
    }
    _ = try p.expect(.gt);
    if (p.mark() == mark) return .none;
    return p.add(at, .{ .angle_args = .{ .args = try p.finish(mark), .length = length } });
}

fn argument(p: *P) E!t.Index {
    const at = p.at();
    if (p.eat(.lifetime)) return p.add(at, .{ .lifetime = .{} });
    if (p.ident() and (p.peek(1) == .eq or p.peek(1) == .colon)) {
        _ = p.bump();
        return assoc(p, at, .none);
    }
    const value = try typeOrConst(p);
    if (p.tag() != .eq and p.tag() != .colon) return value;

    // A generic associated binding and a path type share the whole prefix.
    if (p.tree.tag(value) != .ty_path) return p.fail("expected associated item name");
    const prefix = p.tree.as(.path, p.tree.as(.ty_path, value).path);
    if (prefix.global != .no or prefix.qself != .none or prefix.segments.len != 1) {
        return p.fail("expected single associated item name");
    }
    const segment = p.tree.list(prefix.segments)[0];
    const args = p.tree.as(.segment, segment).args;
    // Arguments precede the segment. Discard only its enclosing
    // segment, path and type, including the one-element segment list.
    const kept = p.tree.kept.tags.len;
    std.debug.assert(@backingInt(segment) >= kept);
    std.debug.assert(@backingInt(segment) < p.tree.len());
    std.debug.assert(prefix.segments.start + prefix.segments.len == p.tree.lists.items.len);
    p.tree.grown.?.rows.len = @backingInt(segment) - kept;
    p.tree.lists.shrinkRetainingCapacity(prefix.segments.start);
    return assoc(p, at, args);
}

fn assoc(p: *P, name: t.Token, args: t.Index) E!t.Index {
    if (p.eat(.colon)) return p.add(name, .{ .assoc_bound = .{ .name = name, .args = args, .bounds = try bounds(p) } });
    _ = try p.expect(.eq);
    return p.add(name, .{ .assoc_eq = .{ .name = name, .args = args, .value = try typeOrConst(p) } });
}

fn typeOrConst(p: *P) E!t.Index {
    // A captured expression or type keeps its group; its first token tells them apart.
    var i: u32 = 0;
    while (p.peek(i) == .open_none) i += 1;
    if (types.countRange(p, i)) return types.ty(p);
    if (p.peek(i) == .l_brace and
        p.tokens.editionAt(p.pos + i).isBlaze() and
        p.identAt(i + 1) and
        p.peek(i + 2) == .colon)
    {
        return types.ty(p);
    }
    return switch (p.peek(i)) {
        .minus, .l_brace => constArgument(p),
        else => |tag| if (P.isLiteral(tag)) constArgument(p) else types.ty(p),
    };
}

fn constArgument(p: *P) E!t.Index {
    if (p.eat(.open_none)) {
        const inner = try constArgument(p);
        _ = try p.expect(.close_none);
        return inner;
    }
    const at = p.at();
    const value = if (p.tag() == .l_brace)
        try @import("stmts.zig").block(p, .plain, .none)
    else if (p.tag() == .minus or p.literal())
        try expr.literal(p)
    else
        try p.add(at, .{ .expr_path = .{ .path = try path(p, .expr) } });
    return p.add(at, .{ .arg_const = .{ .value = value } });
}

pub fn params(p: *P) E!t.List {
    if (!p.eat(.lt)) return .{};
    try p.enter();
    defer p.leave();
    const mark = p.mark();
    while (!p.begins(.gt)) {
        try p.push(try parameter(p));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.gt);
    return p.finish(mark);
}

fn parameter(p: *P) E!t.Index {
    const annotations = try attrs(p, false);
    const at = p.at();
    if (p.eat(.lifetime)) {
        return p.add(at, .{ .param_lifetime = .{
            .attrs = annotations,
            .name = at,
            .bounds = if (p.eat(.colon)) try outlives(p) else .{},
        } });
    }
    if (p.eat(.kw_const)) {
        const name = try p.name();
        _ = try p.expect(.colon);
        const ty = try types.ty(p);
        return p.add(at, .{ .param_const = .{
            .attrs = annotations,
            .name = name,
            .ty = ty,
            .default = if (p.eat(.eq)) try constArgument(p) else .none,
        } });
    }
    const name = try p.name();
    const limits: t.List = if (p.eat(.colon)) try bounds(p) else .{};
    return p.add(at, .{ .param_type = .{
        .attrs = annotations,
        .name = name,
        .bounds = limits,
        .default = if (p.eat(.eq)) try types.ty(p) else .none,
    } });
}

pub fn binder(p: *P) E!t.List {
    if (!p.eat(.kw_for)) return .{};
    if (p.tag() != .lt) return p.fail("expected lifetime binder");
    return params(p);
}

fn outlives(p: *P) E!t.List {
    const mark = p.mark();
    while (p.tag() == .lifetime) {
        const tok = p.bump();
        try p.push(try p.add(tok, .{ .bound_outlives = .{ .lifetime = tok } }));
        if (!p.eat(.plus)) break;
    }
    return p.finish(mark);
}

fn beginsBound(p: *const P) bool {
    return switch (p.tag()) {
        .lt,
        .shl,
        .lifetime,
        .l_paren,
        .question,
        .bang,
        .tilde,
        .colon_colon,
        .kw_use,
        .kw_for,
        .kw_const,
        .kw_async,
        .kw_self,
        .kw_Self,
        .kw_super,
        .kw_crate,
        .raw_ident,
        => true,
        .l_bracket => p.peek(1) == .kw_const and p.peek(2) == .r_bracket,
        else => p.ident() and !reserved(p.tokens.text.at(p.pos)),
    };
}

fn reserved(word: Symbol) bool {
    return switch (word) {
        known("_"),
        known("abstract"),
        known("become"),
        known("box"),
        known("do"),
        known("final"),
        known("macro"),
        known("override"),
        known("priv"),
        known("typeof"),
        known("unsized"),
        known("virtual"),
        known("yield"),
        => true,
        else => false,
    };
}

pub fn bounds(p: *P) E!t.List {
    if (!beginsBound(p)) return .{};
    return moreBounds(p, try singleBound(p));
}

pub fn moreBounds(p: *P, first: t.Index) E!t.List {
    const mark = p.mark();
    try p.push(first);
    while (p.eat(.plus) and beginsBound(p)) try p.push(try singleBound(p));
    return p.finish(mark);
}

pub fn singleBound(p: *P) E!t.Index {
    try p.enter();
    defer p.leave();
    const at = p.at();
    if (p.eat(.lifetime)) return p.add(at, .{ .bound_outlives = .{ .lifetime = at } });
    if (p.eat(.kw_use)) {
        _ = try p.expect(.lt);
        const mark = p.mark();
        while (!p.begins(.gt)) {
            try p.push(if (p.tag() == .lifetime) try p.add(p.bump(), .{ .lifetime = .{} }) else try path(p, .simple));
            if (!p.eat(.comma)) break;
        }
        _ = try p.expect(.gt);
        return p.add(at, .{ .bound_use = .{ .args = try p.finish(mark) } });
    }
    const paren = p.eat(.l_paren);
    var bind = try binder(p);
    var flags: t.BoundFlags = .{};
    if (p.eat(.l_bracket)) {
        _ = try p.expect(.kw_const);
        _ = try p.expect(.r_bracket);
        flags.maybe_const = true;
    } else if (p.eat(.tilde)) {
        _ = try p.expect(.kw_const);
        flags.maybe_const = true;
    } else flags.is_const = p.eat(.kw_const);
    flags.maybe = p.eat(.question);
    flags.negative = p.eat(.bang);
    if (p.tag() == .kw_async) try p.rustWaiting("use an ordinary closure for work that may wait");
    flags.is_async = p.eat(.kw_async);
    if (bind.len == 0 and p.tag() == .kw_for) bind = try binder(p);
    const trait = try path(p, .ty);
    if (paren) _ = try p.expect(.r_paren);
    return traitBound(p, at, .{ .binder = bind, .flags = flags, .path = trait });
}

pub fn traitBound(p: *P, at: t.Token, bound: @FieldType(t.Node, "bound_trait")) E!t.Index {
    if (p.tree.as(.path, bound.path).qself != .none) return p.fail("expected a trait path, found a qualified type");
    return p.add(at, .{ .bound_trait = bound });
}

pub fn atUsing(p: *P) bool {
    return p.tokens.extensions and p.word("using") and (p.peek(1) == .kw_mut or p.peek(2) == .colon);
}

pub const Clause = enum { never, may, requires, ensures };

/// The clause of a signature that starts at the token. The words stay names wherever a name can stand.
pub fn clauseAt(p: *const P, offset: u32) ?Clause {
    if (!@import("../edition.zig").enabled(.signature, p.tokens.editionAt(p.pos))) return null;
    const next = p.peek(offset + 1);
    inline for (comptime std.enums.values(Clause)) |clause| {
        if (p.wordAt(offset, @tagName(clause))) return switch (clause) {
            .never, .may => if (p.identAt(offset + 1) or next == .l_brace or next == .semi) clause else null,
            .requires, .ensures => switch (next) {
                .colon, .colon_colon, .lt, .plus, .eq, .comma => null,
                else => clause,
            },
        };
    }
    return null;
}

pub fn whereClause(p: *P, trailing: bool) E!t.List {
    if (!p.eat(.kw_where)) return .{};
    const mark = p.mark();
    while (true) {
        const tag = p.tag();
        if (tag == .eq or
            tag == .l_brace or
            tag == .semi or
            tag == .eof or
            tag == .slash or
            atUsing(p) or
            clauseAt(p, 0) != null or
            productFields(p))
        {
            break;
        }
        // A tuple product can end with a trailing comma on its last bound.
        if (trailing and p.mark() != mark and
            (tag == .r_brace or tag == .doc_outer or tag == .pound or
                (tag != .kw_const and !(tag == .kw_fn and p.peek(1) == .l_paren) and @import("items.zig").starts(p))))
        {
            break;
        }
        const at = p.at();
        if (tag == .kw_const and p.tokens.editionAt(p.pos).isBlaze()) {
            _ = p.bump();
            const value = try @import("stmts.zig").block(p, .plain, .none);
            try p.push(try p.add(at, .{ .where_const = .{ .value = value } }));
        } else if (p.eat(.lifetime)) {
            _ = try p.expect(.colon);
            try p.push(try p.add(at, .{ .where_outlives = .{ .lifetime = at, .bounds = try outlives(p) } }));
        } else {
            const each = p.word("each") and
                p.tokens.editionAt(p.pos).isBlaze() and
                (p.identAt(1) or p.peek(1) == .kw_Self or p.peek(1) == .l_paren);
            if (each) _ = p.bump();
            const bind: t.List = if (each) .{} else try binder(p);
            const ty = try types.ty(p);
            _ = try p.expect(.colon);
            const limits = try bounds(p);
            if (each and limits.len == 0) return p.fail("expected a trait bound for each field");
            try p.push(try p.add(at, .{ .where_bound = .{
                .binder = bind,
                .ty = ty,
                .bounds = limits,
                .each = if (each) .yes else .no,
            } }));
        }
        if (!p.eat(.comma)) break;
    }
    return p.finish(mark);
}

test "rust.syntax qualified paths preserve the trait boundary and associated arguments" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../symbols.zig").Symbols);
    try syms.init(testing.allocator);
    defer syms.deinit();
    const Case = struct {
        source: []const u8,
        trait_len: u32,
        args: []const t.Tag,
    };
    for ([_]Case{
        .{ .source = "<T>::F<X<Y>>", .trait_len = 0, .args = &.{.ty_path} },
        .{
            .source = "<<T as A>::B as c::D>::F<'a, -2, {N + 1}>",
            .trait_len = 2,
            .args = &.{ .lifetime, .arg_const, .arg_const },
        },
        .{
            .source = "<T as A>::F<Item<'a> = Q, K: for<'b> R<&'b T> + 'a>",
            .trait_len = 1,
            .args = &.{ .assoc_eq, .assoc_bound },
        },
    }) |case| {
        const tokens = try @import("source.zig").lex(a, syms, case.source, .rust2024);
        const result = try @import("parse.zig").parse(a, &tokens, .path, 0);
        const tree = &result.tree;
        try testing.expectEqual(0, tree.faults().len);
        try testing.expectEqual(tokens.tags.len - 1, result.end);
        const value = tree.as(.path, result.node);
        try testing.expect(value.qself != .none);
        try testing.expectEqual(case.trait_len, value.trait_len);
        const last = tree.list(value.segments)[case.trait_len];
        const angle = tree.as(.segment, last).args;
        const args = tree.list(tree.as(.angle_args, angle).args);
        try testing.expectEqual(case.args.len, args.len);
        for (args, case.args) |arg, expected| try testing.expectEqual(expected, tree.tag(arg));
    }
}
