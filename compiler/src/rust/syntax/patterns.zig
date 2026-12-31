//! The caller owns the match-arm guard and closing closure bar.
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;
const attrs = @import("attrs.zig");
const paths = @import("paths.zig");
const expr = @import("expr.zig");
const stmts = @import("stmts.zig");

/// What reads the pattern.
pub const Reader = enum {
    any,
    /// A condition whose body follows: in `if x is A { .. }` the brace opens the body unless another condition or body
    /// follows the record. Delimiters remove the ambiguity, so it ends at them.
    header,
    /// A type that is a range, as in `x: 0..const { N * 2 }`. An end of it may be computed, also in parentheses.
    type,

    fn within(r: Reader) Reader {
        return if (r == .header) .any else r;
    }
};

pub fn pat(p: *P) E!t.Index {
    return patFor(p, .any);
}

fn patFor(p: *P, reader: Reader) E!t.Index {
    const at = p.at();
    const leading = p.eat(.pipe);
    const first = try singleFor(p, reader);
    if (!leading and p.tag() != .pipe) return first;
    const mark = p.mark();
    try p.push(first);
    while (p.eat(.pipe)) try p.push(try singleFor(p, reader));
    return p.add(at, .{ .pat_or = .{ .alts = try p.finish(mark) } });
}

fn guarded(p: *P, reader: Reader) E!t.Index {
    const at = p.at();
    const value = try patFor(p, reader);
    if (!p.eat(.kw_if)) return value;
    return p.add(at, .{ .pat_guard = .{ .pat = value, .cond = try expr.expr(p) } });
}

pub fn single(p: *P) E!t.Index {
    return singleFor(p, .any);
}

fn bodyBrace(p: *P, offset: u32) E!bool {
    const pos = p.pos;
    const tag = p.current;
    if (offset != 0) _ = p.bump();
    _ = try p.group();
    const next = p.tag();
    p.pos = pos;
    p.current = tag;
    return next != .l_brace and next != .amp_amp and next != .pipe_pipe;
}

pub fn singleFor(p: *P, reader: Reader) E!t.Index {
    try p.enter();
    defer p.leave();
    const at = p.at();
    switch (p.tag()) {
        .l_brace => if (p.tokens.editionAt(p.pos).isBlaze()) {
            if (p.changes != null) return record(p, at, .none);
            return p.fail("write record patterns with parentheses, as in (a:, ..)");
        },
        .open_none => {
            _ = p.bump();
            const inner = try patFor(p, reader.within());
            _ = try p.expect(.close_none);
            return inner;
        },
        .amp, .amp_amp => {
            _ = try p.expect(.amp);
            const mutable = p.eat(.kw_mut);
            return p.add(at, .{ .pat_ref = .{
                .mutability = if (mutable) .mut else .not,
                .pat = try singleFor(p, reader),
            } });
        },
        .bang => {
            _ = p.bump();
            return p.add(at, .{ .pat_never = .{} });
        },
        .kw_ref, .kw_mut => return binding(p, reader),
        .l_paren, .l_bracket => return sequence(p, at, .none, reader.within()),
        .dot_dot, .dot_dot_eq => return range(p, at, .none, reader),
        .minus => return range(p, at, try literal(p), reader),
        .kw_const => return range(p, at, try computed(p, reader), reader),
        else => {},
    }
    if (p.literal()) return range(p, at, try literal(p), reader);
    if (p.word("_")) {
        _ = p.bump();
        return p.add(at, .{ .pat_wild = .{} });
    }
    if (p.word("box")) {
        _ = p.bump();
        return p.add(at, .{ .pat_box = .{ .pat = try singleFor(p, reader) } });
    }
    if (p.word("builtin") and p.peek(1) == .pound) {
        _ = p.bump();
        _ = p.bump();
        if (!p.word("deref")) return p.fail("unsupported builtin pattern");
        _ = p.bump();
        _ = try p.expect(.l_paren);
        const inner = try pat(p);
        _ = try p.expect(.r_paren);
        return p.add(at, .{ .pat_deref = .{ .pat = inner } });
    }

    // A plain identifier might name a constant. Only resolution can decide.
    const plain_record = p.ident() and p.peek(1) == .l_brace;
    if (p.ident()) switch (p.peek(1)) {
        .l_brace => if (reader == .header and try bodyBrace(p, 1)) return binding(p, reader),
        .colon_colon, .l_paren, .bang, .dot_dot, .dot_dot_eq, .dot_dot_dot => {},
        else => if (!paths.captured(p, 1)) return binding(p, reader),
    };
    const omitted = p.tag() == .dot;
    const path = if (omitted) try paths.omitted(p) else try paths.path(p, .expr);
    return switch (p.tag()) {
        .l_paren => sequence(p, at, path, reader.within()),
        .l_brace => if (reader == .header and
            !plain_record and
            !(omitted and p.tree.as(.path, path).segments.len == 0) and
            try bodyBrace(p, 0))
            p.add(at, .{ .pat_path = .{ .path = path } })
        else
            record(p, at, path),
        .bang => blk: {
            if (omitted) return p.fail("a macro needs its full path");
            _ = p.bump();
            const open = p.at();
            break :blk p.add(at, .{ .pat_macro = .{ .path = path, .open = open, .args = try p.group() } });
        },
        else => range(p, at, try p.add(at, .{ .pat_path = .{ .path = path } }), reader),
    };
}

fn modifiers(p: *P) t.BindingFlags {
    const mutable = p.eat(.kw_mut);
    const by_ref = p.eat(.kw_ref);
    return .{ .is_mut = mutable, .by_ref = by_ref, .ref_mut = by_ref and p.eat(.kw_mut) };
}

fn binding(p: *P, reader: Reader) E!t.Index {
    const at = p.at();
    const flags = modifiers(p);
    const name = try p.name();
    const sub = if (p.eat(.at)) try singleFor(p, reader) else t.Index.none;
    return p.add(at, .{ .pat_bind = .{ .flags = flags, .name = name, .sub = sub } });
}

fn literal(p: *P) E!t.Index {
    const at = p.at();
    return p.add(at, .{ .pat_lit = .{ .value = try expr.literal(p) } });
}

fn range(p: *P, at: t.Token, start: t.Index, reader: Reader) E!t.Index {
    const kind: t.RangeKind = switch (p.tag()) {
        .dot_dot => .half_open,
        .dot_dot_eq => .closed,
        .dot_dot_dot => .dotted,
        else => return start,
    };
    _ = p.bump();
    const end = try endpoint(p, reader);
    if (end == .none) {
        if (kind != .half_open) return p.fail("expected an inclusive range endpoint");
        if (start == .none) return p.add(at, .{ .pat_rest = .{} });
    }
    return p.add(at, .{ .pat_range = .{ .start = start, .end = end, .kind = kind } });
}

fn computed(p: *P, reader: Reader) E!t.Index {
    if (reader != .type) {
        return p.fail(
            "`const` begins no pattern: write the name of a constant alone, or compare the value in a guard",
        );
    }
    const at = p.at();
    _ = try p.expect(.kw_const);
    return p.add(at, .{ .pat_lit = .{ .value = try stmts.block(p, .const_, .none) } });
}

fn endpoint(p: *P, reader: Reader) E!t.Index {
    if (p.literal() or p.tag() == .minus) return literal(p);
    switch (p.tag()) {
        .dot => {
            const at = p.at();
            return p.add(at, .{ .pat_path = .{ .path = try paths.omitted(p) } });
        },
        .kw_const => return computed(p, reader),
        .colon_colon, .lt, .shl, .kw_self, .kw_Self, .kw_super, .kw_crate => {},
        else => if (!p.ident()) return .none,
    }
    const at = p.at();
    return p.add(at, .{ .pat_path = .{ .path = try paths.path(p, .expr) } });
}

fn sequence(p: *P, at: t.Token, path: t.Index, reader: Reader) E!t.Index {
    const slice = p.tag() == .l_bracket;
    if (!slice and p.namedElement(1)) return record(p, at, path);
    const close: Tag = if (slice) .r_bracket else .r_paren;
    _ = p.bump();
    const mark = p.mark();
    if (!p.eat(close)) {
        const first = try guarded(p, reader);
        // (..) is a tuple even without a comma.
        if (!slice and path == .none and p.tag() == close and p.tree.tag(first) != .pat_rest) {
            _ = p.bump();
            return p.add(at, .{ .pat_paren = .{ .pat = first } });
        }
        try p.push(first);
        while (p.eat(.comma) and p.tag() != close) try p.push(try guarded(p, reader));
        if (!p.eat(close)) return p.fail("expected closing pattern delimiter");
    }
    const elems = try p.finish(mark);
    if (slice) return p.add(at, .{ .pat_slice = .{ .elems = elems } });
    if (path != .none) return p.add(at, .{ .pat_tuple_struct = .{ .path = path, .elems = elems } });
    return p.add(at, .{ .pat_tuple = .{ .elems = elems } });
}

fn record(p: *P, at: t.Token, path: t.Index) E!t.Index {
    const close: Tag = if (p.tag() == .l_paren) .r_paren else .r_brace;
    const migrate = p.changes != null and close == .r_brace and p.tokens.editionAt(p.pos).isBlaze() and
        (path == .none or (p.identAt(1) and p.tree.as(.path, path).segments.len != 0));
    if (migrate) try p.changeRecord(path != .none, "(");
    _ = p.bump();
    const mark = p.mark();
    var rest = false;
    while (p.tag() != close) {
        if (p.eat(.dot_dot)) {
            rest = true;
            break;
        }
        if (close == .r_paren and !p.namedElement(0)) return p.fail("expected a named field such as a:");
        const start = p.pos;
        const item = try field(p, close);
        if (migrate and (path == .none or p.changes.?.typed) and p.tree.as(.pat_field, item).shorthand == .yes) {
            if (p.pos != start + 1) return p.fail("expand modified bindings before migrating");
            try p.changeRecord(path != .none, ":");
        }
        try p.push(item);
        if (!p.eat(.comma)) break;
    }
    if (migrate) try p.changeRecord(path != .none, ")");
    _ = try p.expect(close);
    return p.add(at, .{ .pat_struct = .{
        .path = path,
        .fields = try p.finish(mark),
        .rest = if (rest) .yes else .no,
    } });
}

fn field(p: *P, close: Tag) E!t.Index {
    const at = p.at();
    const annotations = try attrs.attrs(p, false);
    if (p.peek(1) == .colon) {
        const name = if (p.tag() == .int_lit) p.bump() else try p.name();
        _ = p.bump();
        const shorthand = close == .r_paren and (p.tag() == close or p.tag() == .comma);
        return p.add(at, .{ .pat_field = .{
            .attrs = annotations,
            .name = name,
            .pat = if (shorthand)
                try p.add(name, .{ .pat_bind = .{ .flags = .{}, .name = name, .sub = .none } })
            else
                try guarded(p, .any),
            .shorthand = if (shorthand) .yes else .no,
        } });
    }
    const before = p.at();
    const boxed = p.word("box");
    if (boxed) _ = p.bump();
    const begin = p.at();
    const flags = modifiers(p);
    const name = try p.name();
    const bound = try p.add(begin, .{ .pat_bind = .{ .flags = flags, .name = name, .sub = .none } });
    return p.add(at, .{ .pat_field = .{
        .attrs = annotations,
        .name = name,
        .pat = if (boxed) try p.add(before, .{ .pat_box = .{ .pat = bound } }) else bound,
        .shorthand = .yes,
    } });
}

test "rust.syntax pattern boundaries and children" {
    const std = @import("std");
    const testing = std.testing;
    const symbols = try testing.allocator.create(@import("../symbols.zig").Symbols);
    defer testing.allocator.destroy(symbols);
    try symbols.init(testing.allocator);
    defer symbols.deinit();
    const cases = [_]struct {
        input: []const u8,
        tag: ?t.Tag,
        children: []const t.Tag = &.{},
    }{
        .{
            .input = "| C::X | x @ 1.. | !",
            .tag = .pat_or,
            .children = &.{ .pat_path, .pat_bind, .pat_never },
        },
        .{
            .input = "(&&mut x, (a), (..), ..=K, -2..4, N..)",
            .tag = .pat_tuple,
            .children = &.{ .pat_ref, .pat_paren, .pat_tuple, .pat_range, .pat_range, .pat_range },
        },
        .{
            .input = "[0, mid @ .., _]",
            .tag = .pat_slice,
            .children = &.{ .pat_lit, .pat_bind, .pat_wild },
        },
        .{
            .input = "C::<T>(a | b, c if d)",
            .tag = .pat_tuple_struct,
            .children = &.{ .pat_or, .pat_guard },
        },
        .{
            .input = "C { #[a] ref mut x, 1: y @ D(_), .. }",
            .tag = .pat_struct,
            .children = &.{ .pat_field, .pat_field },
        },
        .{ .input = "builtin # deref(x)", .tag = .pat_deref },
        .{ .input = "box x", .tag = .pat_box },
        .{ .input = "r#box", .tag = .pat_bind },
        .{ .input = "a::b!(x)", .tag = .pat_macro },
        .{ .input = "1..=", .tag = null },
        .{ .input = "x |", .tag = null },
        .{ .input = "C { 0 }", .tag = null },
    };
    for (cases) |case| {
        errdefer std.debug.print("pattern: {s}\n", .{case.input});
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const tokens = try @import("source.zig").lex(a, symbols, case.input, .rust2024);
        const parsed = try @import("parse.zig").parse(a, &tokens, .whole_pat, 0);
        const tree = &parsed.tree;
        const tag = case.tag orelse {
            try testing.expect(tree.faults().len != 0);
            continue;
        };
        try testing.expectEqual(0, tree.faults().len);
        try testing.expectEqual(tag, tree.tag(parsed.node));
        const list = switch (tree.get(parsed.node)) {
            .pat_or => |x| x.alts,
            .pat_tuple => |x| x.elems,
            .pat_tuple_struct => |x| x.elems,
            .pat_slice => |x| x.elems,
            .pat_struct => |x| x.fields,
            else => continue,
        };
        const children = tree.list(list);
        try testing.expectEqual(case.children.len, children.len);
        for (children, case.children) |child, expected| try testing.expectEqual(expected, tree.tag(child));
        if (tag == .pat_tuple) {
            const inner = tree.as(.pat_ref, children[0]).pat;
            try testing.expectEqual(t.Mutability.mut, tree.as(.pat_ref, inner).mutability);
            const left = tree.as(.pat_range, children[3]);
            try testing.expectEqual(t.Index.none, left.start);
            try testing.expectEqual(t.RangeKind.closed, left.kind);
            try testing.expectEqual(t.Index.none, tree.as(.pat_range, children[5]).end);
        }
        if (tag == .pat_struct) {
            const x = tree.as(.pat_field, children[0]);
            try testing.expectEqual(1, x.attrs.len);
            const flags = tree.as(.pat_bind, x.pat).flags;
            try testing.expect(flags.by_ref and flags.ref_mut and !flags.is_mut);
        }
    }
}
