const edition = @import("../edition.zig");
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;
const paths = @import("paths.zig");
const control = @import("control.zig");
const attrs = @import("attrs.zig").attrs;
const I = t.Index;

pub fn expr(p: *P) E!I {
    return rhs(p, false, 0);
}

/// `before(e)` in an `ensures`. The words around it are those of the condition, so a call of the program's own
/// `before` there needs its path.
fn before(p: *P) E!I {
    if (p.entry == .inside) return p.fail("`before(..)` is what holds on entry already: write it once");
    const at = p.bump();
    p.entry = .inside;
    defer p.entry = .yes;
    _ = try p.expect(.l_paren);
    if (p.tag() == .r_paren) {
        return p.fail("`before(..)` takes the expression to read on entry, as in `before(list.len())`");
    }
    const value = try expr(p);
    if (p.tag() != .r_paren) return p.fail("`before(..)` takes one expression, as in `before(list.len())`");
    _ = p.bump();
    return p.add(at, .{ .expr_before = .{ .value = value } });
}

pub fn condition(p: *P) E!I {
    return rhs(p, true, 0);
}

/// An expression that is a statement or the body of an arm, behind the attributes `leading`. As in rustc, of `#[x] a +
/// b` they belong to `a` alone, so they are given back only if no operator follows.
pub fn stmtExpr(p: *P, leading: t.List) E!struct { t.List, I } {
    try p.enter();
    defer p.leave();
    const at = if (leading.len != 0) p.tree.token(p.tree.list(leading)[0]) else p.at();
    const outer = try attrs(p, false);
    const start = p.at();
    const first = try prefix(p, false);
    // Parentheses, indexing and prefix operators start the next statement.
    if (withBlock(p, first) and p.tag() != .dot and p.tag() != .question) {
        return .{ leading, try wrap(p, at, outer, first) };
    }
    const lhs = try wrap(p, at, outer, try postfix(p, start, first));
    if (operator(p).prec == 0) return .{ leading, lhs };
    return .{ .{}, try infix(p, at, try wrap(p, at, leading, lhs), false, 0) };
}

pub fn rhs(p: *P, r: bool, m: u8) E!I {
    try p.enter();
    defer p.leave();
    const at = p.at();
    const outer = try attrs(p, false);
    const start = p.at();
    return infix(p, at, try wrap(p, at, outer, try postfix(p, start, try prefix(p, r))), r, m);
}

fn modes(p: *P) bool {
    return edition.enabled(.modes, p.tokens.editionAt(p.pos));
}

// A mark belongs to the whole operand, including any infix operators.
pub fn marked(p: *P, restricted: bool, min: u8) E!I {
    const change = p.tag() == .kw_mut;
    const keep = p.tag() == .kw_move and p.peek(1) != .pipe and p.peek(1) != .pipe_pipe and p.peek(1) != .kw_async;
    if (!(change or keep) or !modes(p)) return rhs(p, restricted, min);
    const at = p.bump();
    const value = try rhs(p, restricted, min);
    return p.add(at, .{ .expr_mode = .{ .mode = if (change) .change else .keep, .value = value } });
}

fn atDefault(p: *P) bool {
    return p.tag() == .question and p.peek(1) == .question and modes(p) and p.tokens.touchesNext(p.pos);
}

pub fn withBlock(p: *P, n: I) bool {
    return switch (p.tree.tag(n)) {
        .block, .expr_if, .expr_match, .expr_for, .expr_while, .expr_loop, .expr_with => true,
        .expr_macro => p.tokens.tags[@backingInt(p.tree.as(.expr_macro, n).open)] == .l_brace,
        .expr_attrs => withBlock(p, p.tree.as(.expr_attrs, n).value),
        // A block that a macro was given as `$e:expr` ends a statement like one written there. A
        // macro call with braces does not.
        .expr_paren => blk: {
            const value = p.tree.as(.expr_paren, n).value;
            break :blk p.tokens.tags[@backingInt(p.tree.token(n))] == .open_none and
                p.tree.tag(value) != .expr_macro and
                withBlock(p, value);
        },
        else => false,
    };
}

const Op = struct { prec: u8 = 0, op: ?t.Binary = null, is: bool = false };
const ops = blk: {
    var a: [256]Op = @splat(.{});
    for ([_]Tag{
        .eq,       .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq, .amp_eq, .pipe_eq,
        .caret_eq, .shl_eq,  .shr_eq,
    }, [_]?t.Binary{ null, .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr }) |tag, op|
        a[@backingInt(tag)] = .{ .prec = 1, .op = op };
    for ([_]Tag{ .dot_dot, .dot_dot_eq }) |tag| a[@backingInt(tag)] = .{ .prec = 2 };
    for ([_]Tag{
        .pipe_pipe, .amp_amp, .eq_eq, .bang_eq, .lt,   .lt_eq, .gt,   .gt_eq, .pipe,
        .caret,     .amp,     .shl,   .shr,     .plus, .minus, .star, .slash, .percent,
    }, [_]t.Binary{
        .or_, .and_, .eq,  .ne,  .lt,  .le,  .gt,  .ge, .bit_or, .bit_xor, .bit_and,
        .shl, .shr,  .add, .sub, .mul, .div, .rem,
    }, [_]u8{ 4, 5, 6, 6, 6, 6, 6, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12 }) |tag, op, prec|
        a[@backingInt(tag)] = .{ .prec = prec, .op = op };
    a[@backingInt(Tag.kw_as)] = .{ .prec = 13 };
    break :blk a;
};
const range_prec = ops[@backingInt(Tag.dot_dot)].prec;
const default_prec = range_prec + 1;
pub const bit_or_prec = ops[@backingInt(Tag.pipe)].prec;
pub const comparison_prec = ops[@backingInt(Tag.eq_eq)].prec;
const cast_prec = ops[@backingInt(Tag.kw_as)].prec;

/// What the next token does between two operands. `prec` is 0 if it is no operator.
fn operator(p: *P) Op {
    if (p.tag() == .ident and p.word("is") and modes(p)) return .{ .prec = comparison_prec, .is = true };
    return if (atDefault(p)) .{ .prec = default_prec } else ops[@backingInt(p.tag())];
}

/// The operators from `m` up behind `first`, which starts at `at`, and their right sides.
fn infix(p: *P, at: t.Token, first: I, r: bool, m: u8) E!I {
    var lhs = first;
    var last: u8 = 0;
    while (true) {
        if (p.tag() == .pipe and p.peek(1) == .gt and p.tokens.touchesNext(p.pos)) {
            return p.fail("use a method call instead of `|>`");
        }
        const o = operator(p);
        if (o.prec == 0 or o.prec < m) return lhs;
        if (last == comparison_prec and o.prec == comparison_prec) {
            if (o.is or p.tree.tag(lhs) == .expr_is) {
                return p.fail("use parentheses around a comparison before comparing again");
            }
            return p.fail("chained comparison");
        }
        last = o.prec;
        const tok = p.bump();
        if (o.is) {
            if (p.tag() == .pipe) return p.fail("write alternatives in parentheses after `is`");
            const pat = try @import("patterns.zig").singleFor(p, if (r) .header else .any);
            if (p.tag() == .pipe) return p.fail("write alternatives in parentheses after `is`");
            lhs = try p.add(at, .{ .expr_is = .{ .value = lhs, .pat = pat } });
            continue;
        }
        switch (o.prec) {
            1 => {
                const value = try rhs(p, r, 1);
                lhs = if (o.op) |op|
                    try p.add(at, .{ .expr_assign_op = .{ .op = op, .op_token = tok, .lhs = lhs, .rhs = value } })
                else
                    try p.add(at, .{ .expr_assign = .{ .lhs = lhs, .rhs = value } });
            },
            range_prec => return range(p, at, lhs, tok, r),
            default_prec => {
                _ = p.bump();
                if (!starts(p, r) and p.tag() != .dot) {
                    return p.fail("expected an expression after `??`. To apply `?` twice, write `(x?)?`");
                }
                lhs = try p.add(at, .{ .expr_default = .{ .value = lhs, .other = try rhs(p, r, default_prec) } });
            },
            cast_prec => lhs = try p.add(at, .{ .expr_cast = .{
                .value = lhs,
                .ty = try @import("types.zig").cast(p),
            } }),
            else => lhs = try p.add(at, .{ .expr_binary = .{
                .op = o.op.?,
                .op_token = tok,
                .lhs = lhs,
                .rhs = try rhs(p, r, o.prec + 1),
            } }),
        }
    }
}

// `.` is absent: after `return` and `break` it is a postfix, except in the blaze edition.
pub fn starts(p: *P, r: bool) bool {
    return switch (p.tag()) {
        .l_brace => !r,
        .l_paren,
        .l_bracket,
        .open_none,
        .pound,
        .bang,
        .minus,
        .star,
        .amp,
        .amp_amp,
        .pipe,
        .pipe_pipe,
        .dot_dot,
        .dot_dot_eq,
        .lt,
        .shl,
        .colon_colon,
        .kw_self,
        .kw_Self,
        .kw_crate,
        .kw_super,
        .kw_if,
        .kw_let,
        .kw_match,
        .kw_for,
        .kw_loop,
        .kw_while,
        .kw_unsafe,
        .kw_async,
        .kw_try,
        .kw_const,
        .kw_static,
        .kw_move,
        .kw_gen,
        .kw_return,
        .kw_continue,
        .kw_break,
        => true,
        .lifetime => p.peek(1) == .colon,
        else => p.ident() or p.literal(),
    };
}

fn range(p: *P, at: t.Token, start: I, tok: t.Token, r: bool) E!I {
    const closed = p.tokens.tags[@backingInt(tok)] == .dot_dot_eq;
    const end = if (starts(p, r)) try rhs(p, r, range_prec + 1) else I.none;
    if (closed and end == .none) return p.fail("missing inclusive range end");
    return p.add(at, .{ .expr_range = .{ .start = start, .end = end, .kind = if (closed) .closed else .half_open } });
}

pub fn literal(p: *P) E!I {
    const at = p.at();
    const negative = p.eat(.minus);
    if (!p.literal()) return p.fail("expected literal");
    const value = try p.add(p.bump(), .{ .lit = .{} });
    if (!negative) return value;
    return p.add(at, .{ .expr_unary = .{ .op = .neg, .value = value } });
}

fn prefix(p: *P, r: bool) E!I {
    const at = p.at();
    switch (p.tag()) {
        .amp, .amp_amp => {
            _ = try p.expect(.amp);
            const raw = p.tag() == .kw_raw and (p.peek(1) == .kw_const or p.peek(1) == .kw_mut);
            if (raw) _ = p.bump();
            const mutable = p.eat(.kw_mut);
            if (raw and !mutable) _ = try p.expect(.kw_const);
            return p.add(at, .{ .expr_borrow = .{
                .raw = if (!raw) .not else if (mutable) .raw_mut else .raw_const,
                .mutability = if (mutable) .mut else .not,
                .value = try rhs(p, r, cast_prec + 1),
            } });
        },
        .minus, .bang, .star => {
            const op: t.Unary = if (p.tag() == .minus) .neg else if (p.tag() == .star) .deref else .not;
            _ = p.bump();
            return p.add(at, .{ .expr_unary = .{ .op = op, .value = try rhs(p, r, cast_prec + 1) } });
        },
        .dot_dot, .dot_dot_eq => return range(p, at, .none, p.bump(), r),
        .l_paren => return if (p.namedElement(1)) record(p, at, .none) else sequence(p),
        .l_bracket => return sequence(p),
        .open_none => {
            _ = p.bump();
            const value = try expr(p);
            _ = try p.expect(.close_none);
            return p.add(at, .{ .expr_paren = .{ .value = value } });
        },
        .l_brace => {
            if (p.tokens.editionAt(p.pos).isBlaze() and
                ((p.identAt(1) and (p.peek(2) == .colon or p.peek(2) == .comma)) or
                    (p.peek(1) == .dot_dot and p.peek(2) == .r_brace)))
            {
                if (p.changes != null) return record(p, at, .none);
                return p.fail("write records with parentheses, as in (a: 1, b:)");
            }
            return @import("stmts.zig").block(p, .plain, .none);
        },
        .kw_if,
        .kw_let,
        .kw_match,
        .kw_while,
        .kw_for,
        .kw_loop,
        .lifetime,
        .kw_break,
        .kw_continue,
        .kw_return,
        .kw_move,
        .kw_static,
        .kw_async,
        .kw_gen,
        .kw_try,
        .kw_unsafe,
        .kw_const,
        .pipe,
        .pipe_pipe,
        => return control.atom(p, r),
        else => {},
    }
    if (p.literal()) return literal(p);
    if (p.tag() == .ident and p.peek(1) == .str_lit and p.word("f") and modes(p) and p.tokens.touchesNext(p.pos)) {
        _ = p.bump();
        return p.add(p.bump(), .{ .expr_text = .{} });
    }
    if (p.word("_")) {
        _ = p.bump();
        return p.add(at, .{ .expr_infer = .{} });
    }
    if (p.entry != .no and p.word("before") and p.peek(1) == .l_paren) return before(p);
    if (p.word("inline") and p.peek(1) == .kw_for) return control.loop(p);
    if (p.word("yield") or p.word("become") or p.word("do") or control.atWith(p) or control.atFail(p)) {
        return control.atom(p, r);
    }
    if (p.word("builtin") and p.peek(1) == .pound) {
        _ = p.bump();
        _ = p.bump();
        const name = try p.name();
        return p.add(at, .{ .expr_builtin = .{ .name = name, .args = try p.group() } });
    }
    const omitted = p.tag() == .dot;
    if (omitted and p.row != null and try rowField(p)) {
        p.row = true;
        const row = try p.add(p.bump(), .{ .expr_row = .{} });
        return p.add(at, .{ .expr_field = .{ .value = row, .name = try p.name(), .part = .whole } });
    }
    const path = if (omitted) try paths.omitted(p) else try paths.path(p, .expr);
    if (p.tag() == .bang and !omitted) {
        _ = p.bump();
        const open = p.at();
        return p.add(at, .{ .expr_macro = .{ .path = path, .open = open, .args = try p.group() } });
    }
    if (p.tag() == .l_brace and (!r or (omitted and p.tree.as(.path, path).segments.len == 0))) {
        return record(p, at, path);
    }
    return p.add(at, .{ .expr_path = .{ .path = path } });
}

fn rowField(p: *P) E!bool {
    if (!p.identAt(1)) return false;
    const after = p.peek(2);
    if (after == .l_paren or after == .l_brace or after == .colon_colon) return false;
    const symbols = p.tokens.symbols orelse return p.fail("missing identifier spellings");
    const name = symbols.get(p.tokens.text.at(p.pos + 1));
    if (name.len == 0) return p.fail("empty identifier");
    if (name[0] < 128) return name[0] == '_' or @import("std").ascii.isLower(name[0]);
    const unicode = @import("std").unicode;
    const len = unicode.utf8ByteSequenceLength(name[0]) catch return p.fail("invalid identifier");
    if (len > name.len) return p.fail("invalid identifier");
    return lowerCase(unicode.utf8Decode(name[0..len]) catch return p.fail("invalid identifier"));
}

// Non-ASCII Lowercase from library/core/src/unicode/unicode_data.rs, grouped by 64-codepoint mask.
fn lowerCase(cp: u21) bool {
    const mask: u64 = switch (cp >> 6) {
        0x2 => 0x420040000000000,
        0x3 => 0xff7fffff80000000,
        0x4 => 0x55aaaaaaaaaaaaaa,
        0x5 => 0xd4aaaaaaaaaaab55,
        0x6 => 0xe6512d2a4e243129,
        0x7 => 0xaa29aaaab5555240,
        0x8 => 0x93faaaaaaaaaaaaa,
        0x9 => 0xffffffffffffaa85,
        0xa => 0x1ffffffffcfffff,
        0xb => 0x1f00000003,
        0xd => 0x3c8a000000000020,
        0xe => 0xfffff00000010000,
        0xf => 0x192faaaaaae37fff,
        0x10, 0xb0, 0x2ac, 0x435, 0x780 => 0xffff000000000000,
        0x11 => 0xaaaaaaaaffffffff,
        0x12 => 0xaaaaaaaaaaaaa802,
        0x13 => 0xaaaaaaaaaaaad554,
        0x14 => 0xaaaaaaaaaaaa,
        0x15 => 0xffffffff01000000,
        0x16 => 0x19ff,
        0x43 => 0xf7ffffffffff0000,
        0x4f => 0x3f00000000000000,
        0x72 => 0x5ff,
        0x74, 0x75, 0x76, 0x2ae => 0xffffffffffffffff,
        0x78, 0x79, 0x7b, 0xb2 => 0xaaaaaaaaaaaaaaaa,
        0x7a => 0xaaaaaaaabfeaaaaa,
        0x7c => 0xff00ff003f00ff,
        0x7d => 0x3fff00ff00ff003f,
        0x7e => 0x40df00ff00ff00ff,
        0x7f => 0xdc00ff00cf00dc,
        0x81 => 0x8002000000000000,
        0x82 => 0xffff0000,
        0x84 => 0x321080000008c400,
        0x85 => 0xffff0000000043c0,
        0x86 => 0x10,
        0x93 => 0x3ffffff0000,
        0xb1 => 0x3fda1562ffffffff,
        0xb3 => 0x8501aaaaaaaaa,
        0xb4 => 0x20bfffffffff,
        0x299 => 0x2aaaaaaaaaaa,
        0x29a => 0x3aaaaaaa,
        0x29c => 0xaaabaaa800000000,
        0x29d => 0x95ffaaaaaaaaaaaa,
        0x29e => 0xaaa082aaaaba50aa,
        0x29f => 0x75e00000aaaa50a,
        0x2ad => 0xffff03fff7ffffff,
        0x3ec => 0xf8007f,
        0x3fd => 0x7fffffe,
        0x410 => 0xffffff0000000000,
        0x411 => 0xffff,
        0x413 => 0xfffffffff000000,
        0x416 => 0x1bfbfffbff800000,
        0x41e => 0xfffdffffffffffb9,
        0x433 => 0x7ffffffffffff,
        0x436 => 0x3f,
        0x463 => 0xffffffff,
        0x5b9 => 0xffffffff00000000,
        0x5ba => 0xf800000000000000,
        0x5bb => 0xfffff,
        0x750 => 0xffffffc000000,
        0x751 => 0xffffdfc000,
        0x752 => 0xebc000000ffffffc,
        0x753 => 0xfffffc000000ffef,
        0x754 => 0xffffffc000000f,
        0x755 => 0xffffffc0000,
        0x756 => 0xfc000000ffffffc0,
        0x757 => 0xffffc000000fffff,
        0x758 => 0xffffffc000000ff,
        0x759 => 0xffffffc00000,
        0x75a => 0x7ffffffc00,
        0x75b => 0xf0000003f7fffffc,
        0x75c => 0xffc000000fdfffff,
        0x75d => 0xffff0000003f7fff,
        0x75e => 0xfffffc000000fdff,
        0x75f => 0xbf7,
        0x77c => 0xfffffffffffffbff,
        0x77d => 0xaaabaafffffddafe,
        0x77e => 0x7f0000,
        0x77f => 0xffffffffffffe000,
        0x781 => 0x3fffffffffff,
        0x7a4 => 0xfffffffc00000000,
        0x7a5 => 0xf,
        else => 0,
    };
    return mask & (@as(u64, 1) << @as(u6, @truncate(cp))) != 0;
}

fn postfix(p: *P, at: t.Token, base: I) E!I {
    var lhs = base;
    while (true) {
        switch (p.tag()) {
            .question => {
                if (atDefault(p)) return lhs;
                _ = p.bump();
                lhs = try p.add(at, .{ .expr_try = .{ .value = lhs } });
            },
            .kw_else => {
                if (!control.handles(p)) return lhs;
                lhs = try control.handle(p, at, lhs);
            },
            .l_paren => lhs = try p.add(at, .{ .expr_call = .{ .callee = lhs, .args = try arguments(p) } }),
            .l_bracket => {
                _ = p.bump();
                const index = try expr(p);
                _ = try p.expect(.r_bracket);
                lhs = try p.add(at, .{ .expr_index = .{ .value = lhs, .index = index } });
            },
            .dot => {
                _ = p.bump();
                if (p.tag() == .kw_await) try p.rustWaiting("remove .await and call the waiting function directly");
                if (p.eat(.kw_await)) {
                    lhs = try p.add(at, .{ .expr_await = .{ .value = lhs } });
                    continue;
                }
                if (p.eat(.l_bracket)) {
                    const member = try expr(p);
                    _ = try p.expect(.r_bracket);
                    lhs = try p.add(at, .{ .expr_member = .{ .value = lhs, .member = member } });
                    continue;
                }
                if (p.tag() == .float_lit) {
                    const name = p.bump();
                    lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .first } });
                    lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .second } });
                    continue;
                }
                const integer = p.tag() == .int_lit;
                const where = p.tag() == .kw_where and (p.peek(1) == .l_paren or p.peek(1) == .colon_colon);
                const name = if (integer or where) p.bump() else try p.name();
                const args = if (!integer and p.eat(.colon_colon)) try paths.angles(p) else I.none;
                if (!integer and (args != .none or p.tag() == .l_paren)) {
                    lhs = try p.add(at, .{ .expr_method = .{
                        .receiver = lhs,
                        .name = name,
                        .generics = args,
                        .args = try arguments(p),
                    } });
                } else lhs = try p.add(at, .{ .expr_field = .{ .value = lhs, .name = name, .part = .whole } });
            },
            else => return lhs,
        }
    }
}

// The colon makes a label unambiguous even when the parameter needs a raw identifier.
fn argumentLabel(p: *P) bool {
    if (p.peek(1) != .colon or !p.tokens.editionAt(p.pos).isBlaze()) return false;
    const tag = @backingInt(p.tag());
    return tag <= @backingInt(Tag.kw_gen) and
        @as(@import("lexer.zig").TokenTag, @fromBackingInt(tag)).isAnyKeywordOrIdent();
}

fn arguments(p: *P) E!t.List {
    _ = try p.expect(.l_paren);
    const mark = p.mark();
    var named = false;
    while (p.tag() != .r_paren) {
        const saved = p.setRow(false);
        defer p.row = saved;
        const at = p.at();
        const field = argumentLabel(p);
        const update = named and p.tag() == .dot_dot;
        if (named and !field and !update) return p.fail("positional arguments must precede named arguments");
        named = named or field;
        const shorthand = field and shortField(p);
        const body = if (field) try fieldValue(p, shorthand, true) else try marked(p, false, 0);
        const arg = if (p.row == true) try p.add(at, .{ .expr_closure = .{
            .binder = .{},
            .flags = .{ .row = true },
            .params = .{},
            .ret = .none,
            .body = body,
        } }) else body;
        try p.push(if (field) try namedField(p, at, shorthand, arg) else arg);
        if (update) break;
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_paren);
    return p.finish(mark);
}

fn wrap(p: *P, at: t.Token, list: t.List, n: I) E!I {
    if (list.len == 0) return n;
    return p.add(at, .{ .expr_attrs = .{ .attrs = list, .value = n } });
}

fn sequence(p: *P) E!I {
    const array = p.tag() == .l_bracket;
    const close: Tag = if (array) .r_bracket else .r_paren;
    const at = p.bump();
    const inner = try attrs(p, true);
    const mark = p.mark();
    if (p.tag() != close) {
        const first = try expr(p);
        if (array and p.eat(.semi)) {
            const len = try expr(p);
            _ = try p.expect(.r_bracket);
            return wrap(p, at, inner, try p.add(at, .{ .expr_repeat = .{ .value = first, .len = len } }));
        }
        if (!array and p.eat(.r_paren)) {
            return wrap(p, at, inner, try p.add(at, .{ .expr_paren = .{ .value = first } }));
        }
        try p.push(first);
        while (p.eat(.comma) and p.tag() != close) try p.push(try expr(p));
    }
    if (array) _ = try p.expect(.r_bracket) else _ = try p.expect(.r_paren);
    const list = try p.finish(mark);
    const value = if (array)
        try p.add(at, .{ .expr_array = .{ .elems = list } })
    else
        try p.add(at, .{ .expr_tuple = .{ .elems = list } });
    return wrap(p, at, inner, value);
}

fn shortField(p: *P) bool {
    return p.peek(2) == .comma or p.peek(2) == .r_paren;
}

fn fieldValue(p: *P, shorthand: bool, argument: bool) E!I {
    if (shorthand) {
        const at = p.at();
        const path = try paths.path(p, .simple);
        _ = try p.expect(.colon);
        return p.add(at, .{ .expr_path = .{ .path = path } });
    }
    if (argument) {
        if (!argumentLabel(p)) return p.fail("expected an argument name");
        _ = p.bump();
    } else _ = try p.name();
    _ = try p.expect(.colon);
    return if (argument) marked(p, false, 0) else expr(p);
}

fn namedField(p: *P, name: t.Token, shorthand: bool, value: I) E!I {
    return p.add(name, .{ .expr_struct_field = .{
        .attrs = .{},
        .name = name,
        .value = value,
        .shorthand = if (shorthand) .yes else .no,
    } });
}

fn record(p: *P, at: t.Token, path: I) E!I {
    const close: Tag = if (p.tag() == .l_paren) .r_paren else .r_brace;
    const migrate = p.changes != null and close == .r_brace and p.tokens.editionAt(p.pos).isBlaze() and
        (path == .none or (p.identAt(1) and p.tree.as(.path, path).segments.len != 0));
    if (migrate) try p.changeRecord(path != .none, "(");
    const saved = p.setRow(null);
    defer p.row = saved;
    _ = p.bump();
    const inner = try attrs(p, true);
    const mark = p.mark();
    var rest = false;
    var base: I = .none;
    while (p.tag() != close) {
        if (migrate and path == .none and p.mark() == mark and p.tag() == .dot_dot) try p.changeRecord(false, "");
        if (p.eat(.dot_dot)) {
            if (p.tag() == close) rest = true else base = try expr(p);
            break;
        }
        if (close == .r_paren) {
            if (!p.namedElement(0)) return p.fail("expected a named field such as a:");
            const name = p.at();
            const shorthand = shortField(p);
            try p.push(try namedField(p, name, shorthand, try fieldValue(p, shorthand, false)));
            if (!p.eat(.comma)) break;
            continue;
        }
        const start = p.at();
        const outer = try attrs(p, false);
        const name = p.at();
        const shorthand = p.peek(1) != .colon;
        const value = if (shorthand) blk: {
            if (!p.ident() and p.tag() != .kw_self) return p.fail("expected field");
            const field_path = try paths.path(p, .simple);
            if (migrate) try p.changeRecord(path != .none, ":");
            break :blk try p.add(name, .{ .expr_path = .{ .path = field_path } });
        } else blk: {
            if (p.tag() == .int_lit) _ = p.bump() else _ = try p.name();
            _ = try p.expect(.colon);
            break :blk try expr(p);
        };
        try p.push(try p.add(start, .{ .expr_struct_field = .{
            .attrs = outer,
            .name = name,
            .value = value,
            .shorthand = if (shorthand) .yes else .no,
        } }));
        if (!p.eat(.comma)) break;
    }
    if (migrate) try p.changeRecord(path != .none, ")");
    _ = try p.expect(close);
    return wrap(
        p,
        at,
        inner,
        try p.add(at, .{ .expr_struct = .{
            .path = path,
            .fields = try p.finish(mark),
            .base = base,
            .rest = if (rest) .yes else .no,
        } }),
    );
}

test "rust.syntax operator grouping and block continuations" {
    const std = @import("std");
    const expect = std.testing.expectEqual;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../symbols.zig").Symbols);
    try syms.init(a);
    defer syms.deinit();
    const Case = struct { source: []const u8, root: t.Tag, left: t.Tag, right: t.Tag };
    for ([_]Case{
        .{ .source = "a = b = c", .root = .expr_assign, .left = .expr_path, .right = .expr_assign },
        .{ .source = "a - b - c", .root = .expr_binary, .left = .expr_binary, .right = .expr_path },
        .{ .source = "a as T + b * c", .root = .expr_binary, .left = .expr_cast, .right = .expr_binary },
        .{ .source = "a + b .. c || d", .root = .expr_range, .left = .expr_binary, .right = .expr_binary },
        .{ .source = "&raw mut x.0.1 + y[0]", .root = .expr_binary, .left = .expr_borrow, .right = .expr_index },
        .{
            .source = "match x {}.m() + if a {} else {}?",
            .root = .expr_binary,
            .left = .expr_method,
            .right = .expr_try,
        },
    }) |case| {
        const ts = try @import("source.zig").lex(a, syms, case.source, .rust2024);
        const parsed = try @import("parse.zig").parse(a, &ts, .whole_expr, 0);
        const tree = &parsed.tree;
        try expect(0, tree.faults().len);
        try expect(case.root, tree.tag(parsed.node));
        const children: [2]I = switch (tree.get(parsed.node)) {
            .expr_binary => |b| .{ b.lhs, b.rhs },
            .expr_assign => |b| .{ b.lhs, b.rhs },
            .expr_range => |b| .{ b.start, b.end },
            else => return error.UnexpectedExpression,
        };
        try expect(case.left, tree.tag(children[0]));
        try expect(case.right, tree.tag(children[1]));
    }
}
