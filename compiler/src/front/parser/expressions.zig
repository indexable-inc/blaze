const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const lexer = @import("../lexer.zig");
const TokenTag = lexer.TokenTag;
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const NodeTag = @import("ast.zig").NodeTag;
const attrs = @import("attributes.zig");
const item_rules = @import("items.zig");
const blocks = @import("blocks.zig");
const lists = @import("elements.zig");
const pats = @import("patterns.zig");
const type_rules = @import("types.zig");

pub fn parseExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    return parseExprBp(self, 1, allow_struct_lit);
}

fn startsWithBinding(self: *const Parser) bool {
    return self.peek() == .ident and self.peekAt(1).isIdentLike() and self.peekAt(2) == .eq and std.mem.eql(u8, self.tokSlice(self.pos), "with");
}

fn isBlockExprStart(self: *const Parser) bool {
    return switch (self.peek()) {
        .ident => startsWithBinding(self),
        .l_brace, .kw_if, .kw_match, .kw_while, .kw_loop => true,
        .kw_for => self.peekAt(1) != .lt,
        .kw_unsafe, .kw_const, .kw_try => self.peekAt(1) == .l_brace,
        .kw_async => self.peekAt(1) == .l_brace or (self.peekAt(1) == .kw_move and self.peekAt(2) == .l_brace),
        .lifetime => self.peekAt(1) == .colon,
        else => false,
    };
}

fn isUnitOnlyBlockExpr(self: *const Parser, node: NodeIndex) bool {
    if (node == null_node) return false;
    const tags = self.ast.nodes.items(.tag);
    const lhss = self.ast.nodes.items(.lhs);
    const rhss = self.ast.nodes.items(.rhs);
    return switch (tags[node]) {
        .expr_while, .expr_for => true,
        .expr_if => blk: {
            const start = lhss[node];
            const end = rhss[node];
            if (end - start < 3) break :blk true;
            const then_blk = self.ast.extra_data.items[start + 1];
            const else_branch = self.ast.extra_data.items[start + 2];
            break :blk else_branch == null_node or isUnitOnlyBlockExpr(self, then_blk) or isUnitOnlyBlockExpr(self, else_branch);
        },
        .expr_block => blk: {
            const start = lhss[node];
            const end = rhss[node];
            if (start >= end) break :blk true;
            const last_stmt = self.ast.extra_data.items[end - 1];
            if (tags[last_stmt] != .stmt_expr) break :blk true;
            break :blk isUnitOnlyBlockExpr(self, lhss[last_stmt]);
        },
        .expr_unsafe_block, .expr_const_block, .expr_try_block => isUnitOnlyBlockExpr(self, lhss[node]),
        else => false,
    };
}

pub fn parseStmtOrArmExpr(self: *Parser, in_arm: bool) Allocator.Error!NodeIndex {
    if (!isBlockExprStart(self)) return parseExpr(self, true);
    const primary = try parsePrimaryExpr(self, true);
    // Unit-producing block statements (`if c { ... }` without `else`, `while`, `for`,
    // or blocks without a tail value) cannot continue into a binary/postfix operator —
    // even when macro expansion has collapsed newlines onto a single line.
    if (isUnitOnlyBlockExpr(self, primary)) return primary;
    // A bare block can be followed by a new statement or a comma-less arm.
    switch (self.peek()) {
        .l_paren => return primary,
        .amp => if (self.peekAt(1) == .kw_mut) return primary else ambiguous: {
            if (in_arm) return primary;
            const prev = self.pos - 1;
            const end = self.starts[prev] + self.lens[prev];
            if (end >= self.starts[self.pos]) break :ambiguous;
            const gap = self.src[end..self.starts[self.pos]];
            if (std.mem.indexOfScalar(u8, gap, '\n') != null) return primary;
        },
        .minus, .star, .amp_amp, .pipe, .pipe_pipe, .l_bracket, .dot_dot, .dot_dot_eq, .lt => ambiguous: {
            if (in_arm) return primary;
            const prev = self.pos - 1;
            const end = self.starts[prev] + self.lens[prev];
            if (end >= self.starts[self.pos]) break :ambiguous;
            const gap = self.src[end..self.starts[self.pos]];
            if (std.mem.indexOfScalar(u8, gap, '\n') != null) return primary;
        },
        else => {},
    }
    const lhs = try parsePostfixExpr(self, primary, true);
    return parseInfixTail(self, lhs, 1, true);
}

const Binding = struct { l: u8 = 0, r: u8 = 0, kind: enum { binary, assign, range, cast } = .binary };
const precedence = blk: {
    var entries: [256]Binding = @splat(.{});
    for ([_]TokenTag{ .eq, .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq, .amp_eq, .pipe_eq, .caret_eq, .shl_eq, .shr_eq }) |op| entries[@backingInt(op)] = .{ .l = 2, .r = 1, .kind = .assign };
    for ([_]TokenTag{ .dot_dot, .dot_dot_eq }) |op| entries[@backingInt(op)] = .{ .l = 3, .r = 4, .kind = .range };
    for ([_]TokenTag{.pipe_pipe}) |op| entries[@backingInt(op)] = .{ .l = 5, .r = 6, .kind = .binary };
    for ([_]TokenTag{.amp_amp}) |op| entries[@backingInt(op)] = .{ .l = 7, .r = 8, .kind = .binary };
    for ([_]TokenTag{ .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq }) |op| entries[@backingInt(op)] = .{ .l = 9, .r = 10, .kind = .binary };
    for ([_]TokenTag{.pipe}) |op| entries[@backingInt(op)] = .{ .l = 11, .r = 12, .kind = .binary };
    for ([_]TokenTag{.caret}) |op| entries[@backingInt(op)] = .{ .l = 13, .r = 14, .kind = .binary };
    for ([_]TokenTag{.amp}) |op| entries[@backingInt(op)] = .{ .l = 15, .r = 16, .kind = .binary };
    for ([_]TokenTag{ .shl, .shr }) |op| entries[@backingInt(op)] = .{ .l = 17, .r = 18, .kind = .binary };
    for ([_]TokenTag{ .plus, .minus }) |op| entries[@backingInt(op)] = .{ .l = 19, .r = 20, .kind = .binary };
    for ([_]TokenTag{ .star, .slash, .percent }) |op| entries[@backingInt(op)] = .{ .l = 21, .r = 22, .kind = .binary };
    for ([_]TokenTag{.kw_as}) |op| entries[@backingInt(op)] = .{ .l = 23, .r = 24, .kind = .cast };
    break :blk entries;
};

fn parseExprBp(self: *Parser, min_bp: u8, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        _ = self.advance();
        return self.recordError();
    }
    self.depth += 1;
    defer self.depth -= 1;

    const lhs = try parsePrefixExpr(self, allow_struct_lit);
    return parseInfixTail(self, lhs, min_bp, allow_struct_lit);
}

fn parseInfixTail(self: *Parser, initial_lhs: NodeIndex, min_bp: u8, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    var lhs = initial_lhs;

    while (true) {
        const op = self.peek();
        const bp = precedence[@backingInt(op)];
        if (bp.l == 0 or bp.l < min_bp) break;

        const op_tok = self.advance();

        const rhs = switch (bp.kind) {
            .cast => try type_rules.parseTypeWithBounds(self, false),
            .range => if (canStartExpr(self, allow_struct_lit)) try parseExprBp(self, bp.r, allow_struct_lit) else null_node,
            .assign, .binary => try parseExprBp(self, bp.r, allow_struct_lit),
        };
        const node_tag: NodeTag = switch (bp.kind) {
            .cast => .expr_cast,
            .range => .expr_range,
            .assign => .expr_assign,
            .binary => .expr_binary,
        };
        lhs = try self.addNode(node_tag, op_tok, lhs, rhs);
    }

    return lhs;
}

fn canStartExpr(self: *const Parser, allow_struct_lit: bool) bool {
    return switch (self.peek()) {
        .eof, .r_paren, .r_bracket, .r_brace, .comma, .semi, .colon, .fat_arrow => false,
        .l_brace => allow_struct_lit,
        else => true,
    };
}

fn parsePrefixExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    if (self.peek() == .pound) _ = try attrs.parseOuterAttrs(self);
    const tag = self.peek();
    switch (tag) {
        .minus, .bang, .star => {
            const op_tok = self.advance();
            const rhs = try parseExprBp(self, 25, allow_struct_lit);
            return self.addNode(.expr_unary, op_tok, rhs, null_node);
        },
        .amp, .amp_amp => {
            const op_tok = self.advance();
            var is_mut: u32 = 0;
            if (self.peek() == .kw_raw and (self.peekAt(1) == .kw_const or self.peekAt(1) == .kw_mut)) {
                _ = self.advance(); // raw
                if (self.peek() == .kw_mut) is_mut = 1;
                _ = self.advance(); // const/mut
            } else {
                if (self.eat(.kw_mut)) is_mut = 1;
            }
            const rhs = try parseExprBp(self, 25, allow_struct_lit);
            return self.addNode(.expr_unary, op_tok, rhs, is_mut);
        },
        .dot_dot, .dot_dot_eq => {
            const op_tok = self.advance();
            const rhs = if (canStartExpr(self, allow_struct_lit)) try parseExprBp(self, 4, allow_struct_lit) else null_node;
            return self.addNode(.expr_range, op_tok, null_node, rhs);
        },
        .kw_return => {
            const tok = self.advance();
            const val = if (canStartExpr(self, true)) try parseExpr(self, allow_struct_lit) else null_node;
            return self.addNode(.expr_return, tok, val, null_node);
        },
        .kw_break => {
            const tok = self.advance();
            if (self.peek() == .lifetime) _ = self.advance();
            const val = if (canStartExpr(self, allow_struct_lit))
                try parseExpr(self, allow_struct_lit)
            else
                null_node;
            return self.addNode(.expr_break, tok, val, null_node);
        },
        .kw_continue => {
            const tok = self.advance();
            const lbl = if (self.peek() == .lifetime) self.advance() else null_node;
            return self.addNode(.expr_continue, tok, lbl, null_node);
        },
        .kw_let => {
            // `if let pat = expr && let pat2 = expr2`
            const tok = self.advance();
            const pat = try pats.parsePattern(self);
            _ = self.eat(.eq);
            const rhs = try parseExprBp(self, 8, allow_struct_lit);
            return self.addNode(.expr_let_cond, tok, pat, rhs);
        },
        else => {
            const primary = try parsePrimaryExpr(self, allow_struct_lit);
            return parsePostfixExpr(self, primary, allow_struct_lit);
        },
    }
}

fn parsePrimaryExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    if (self.peek() == .ident and self.peekAt(1).isIdentLike() and (self.peekAt(2) == .l_brace or self.peekAt(2) == .comma) and std.mem.eql(u8, self.tokSlice(self.pos), "with")) {
        const start = self.advance();
        var last = self.advance();
        while (self.eat(.comma)) {
            if (!self.peek().isIdentLike()) return self.recordError();
            last = self.advance();
        }
        if (self.peek() != .l_brace) return self.recordError();
        try self.ast.witness_scopes.put(self.gpa, start, .{ last, self.function_name });
        return blocks.parseBlock(self);
    }
    if (startsWithBinding(self)) {
        self.pos += 3;
        _ = try parseExpr(self, false);
        if (self.peek() != .l_brace) return self.recordError();
        return blocks.parseBlock(self);
    }
    const tag = self.peek();
    switch (tag) {
        .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => {
            const tok = self.advance();
            return self.addNode(.expr_literal, tok, 0, 0);
        },
        .l_brace => return blocks.parseBlock(self),
        .kw_unsafe => {
            if (self.peekAt(1) == .l_brace) {
                const tok = self.advance();
                self.ast.summary.unsafe_count += 1;
                const blk = try blocks.parseBlock(self);
                return self.addNode(.expr_unsafe_block, tok, blk, null_node);
            }
            return self.recordError();
        },
        .kw_async => {
            const tok = self.advance();
            _ = self.eat(.kw_move);
            if (self.peek() == .l_brace) {
                const blk = try blocks.parseBlock(self);
                return self.addNode(.expr_async_block, tok, blk, null_node);
            }
            if (self.peek() == .pipe or self.peek() == .pipe_pipe) {
                return blocks.parseClosure(self, tok, allow_struct_lit);
            }
            return self.recordError();
        },
        .kw_const => {
            if (self.peekAt(1) == .l_brace) {
                const tok = self.advance();
                const blk = try blocks.parseBlock(self);
                return self.addNode(.expr_const_block, tok, blk, null_node);
            }
            const tok = self.advance();
            _ = self.eat(.kw_move);
            if (self.peek() == .pipe or self.peek() == .pipe_pipe) return blocks.parseClosure(self, tok, allow_struct_lit);
            return self.recordError();
        },
        .kw_try => {
            if (self.peekAt(1) == .l_brace) {
                const tok = self.advance();
                const blk = try blocks.parseBlock(self);
                return self.addNode(.expr_try_block, tok, blk, null_node);
            }
            // `try` is a weak keyword — treat as identifier path!
            return parsePathOrMacroOrStructExpr(self, allow_struct_lit);
        },
        .kw_move => {
            const tok = self.advance();
            if (self.peek() == .pipe or self.peek() == .pipe_pipe) {
                return blocks.parseClosure(self, tok, allow_struct_lit);
            }
            return self.recordError();
        },
        .pipe, .pipe_pipe => return blocks.parseClosure(self, self.pos, allow_struct_lit),
        .kw_if => return blocks.parseIfExpr(self),
        .kw_match => return blocks.parseMatchExpr(self),
        .kw_while => return blocks.parseWhileExpr(self),
        .kw_for => {
            if (self.peekAt(1) == .lt) {
                // `for<'a> |x: &'a T| ...` higher-ranked closure
                const tok = self.advance();
                _ = try item_rules.parseGenerics(self);
                _ = self.eat(.kw_async);
                _ = self.eat(.kw_move);
                return blocks.parseClosure(self, tok, allow_struct_lit);
            }
            return blocks.parseForExpr(self);
        },
        .kw_loop => return blocks.parseLoopExpr(self),
        .lifetime => {
            // Labelled loop or block: `'outer: loop { ... }` / `'a: { ... }`
            const lbl = self.advance();
            _ = self.eat(.colon);
            return switch (self.peek()) {
                .kw_while => blocks.parseWhileExpr(self),
                .kw_for => blocks.parseForExpr(self),
                .kw_loop => blocks.parseLoopExpr(self),
                .l_brace => blocks.parseBlock(self),
                else => self.addNode(.expr_literal, lbl, 0, 0),
            };
        },
        .l_paren => return lists.parseParenOrTupleExpr(self),
        .l_bracket => return lists.parseArrayExpr(self),
        .lt, .shl => {
            // Qualified path `<T as Trait>::Item`
            const start_tok = self.advance();
            if (self.tags[start_tok] == .shl) self.pending = .lt;
            _ = try type_rules.parseType(self);
            if (self.eat(.kw_as)) {
                _ = try type_rules.parseType(self);
            }
            _ = self.eatGt();
            while (self.eat(.colon_colon)) {
                if (self.peek() == .lt) {
                    try self.skipAngleBalanced();
                } else if (self.peek().isAnyKeywordOrIdent()) {
                    _ = self.advance();
                }
            }
            return self.addNode(.expr_path, start_tok, start_tok, self.pos);
        },
        .colon_colon, .ident, .raw_ident, .kw_self, .kw_Self, .kw_super, .kw_crate, .kw_macro_rules, .kw_union, .kw_default, .kw_auto, .kw_raw, .kw_gen => {
            return parsePathOrMacroOrStructExpr(self, allow_struct_lit);
        },
        else => {
            const err = try self.recordError();
            if (self.peek() != .r_brace and self.peek() != .r_paren and self.peek() != .r_bracket and self.peek() != .semi and self.peek() != .comma) {
                _ = self.advance();
            }
            return err;
        },
    }
}

fn parsePathOrMacroOrStructExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    const start_tok = self.pos;
    _ = self.eat(.colon_colon);
    if (self.peek().isAnyKeywordOrIdent()) {
        _ = self.advance();
    }
    while (self.peek() == .colon_colon) {
        _ = self.advance();
        if (self.peek() == .lt or self.peek() == .shl) {
            try self.skipAngleBalanced();
        } else if (self.peek().isAnyKeywordOrIdent()) {
            _ = self.advance();
        } else break;
    }

    // Macro call `path!(...)` / `path![...]` / `path!{...}`.
    if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
        _ = self.advance(); // !
        const end_tok = self.skipBalanced(null);
        self.ast.summary.macro_call_count += 1;
        return self.addNode(.expr_macro_call, start_tok, start_tok, end_tok);
    }

    // Struct literal `Path { a: 1, b, ..rest }` (only when allowed by enclosing context).
    if (allow_struct_lit and self.peek() == .l_brace) {
        return parseStructLit(self, start_tok);
    }

    return self.addNode(.expr_path, start_tok, start_tok, self.pos);
}

fn parseStructLit(self: *Parser, path_tok: u32) Allocator.Error!NodeIndex {
    _ = self.advance(); // {
    var fields: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer fields.deinit(self.gpa);

    while (self.peek() != .r_brace and self.peek() != .eof) {
        const before = self.pos;
        const enabled = try lists.elementEnabled(self);
        if (self.peek() == .r_brace) break;
        if (self.eat(.dot_dot)) {
            if (self.peek() != .r_brace) {
                const base = try lists.elementExpr(self, enabled);
                if (enabled) try fields.append(self.gpa, base);
            }
            _ = self.eat(.comma);
            break;
        }
        const ftok = self.advance();
        var val: NodeIndex = null_node;
        if (self.eat(.colon)) {
            val = try lists.elementExpr(self, enabled);
        }
        if (enabled) try fields.append(self.gpa, try self.addNode(.expr_struct_field, ftok, ftok, val));
        _ = self.listSeparator(before, .r_brace);
    }
    _ = self.eat(.r_brace);
    const span = try self.pushSpan(fields.items);
    return self.addNode(.expr_struct_lit, path_tok, span.start, span.end);
}

fn parsePostfixExpr(self: *Parser, initial_lhs: NodeIndex, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    _ = allow_struct_lit;
    var lhs = initial_lhs;

    while (true) {
        switch (self.peek()) {
            .l_paren => {
                const tok = self.advance();
                const extra_start = try lists.parseArguments(self);
                lhs = try self.addNode(.expr_call, tok, lhs, extra_start);
            },
            .l_bracket => {
                const tok = self.advance();
                const idx_expr = try parseExpr(self, true);
                _ = self.eat(.r_bracket);
                lhs = try self.addNode(.expr_index, tok, lhs, idx_expr);
            },
            .dot => {
                const dot_tok = self.advance();
                if (self.peek() == .kw_await) {
                    const aw = self.advance();
                    lhs = try self.addNode(.expr_await, aw, lhs, null_node);
                } else if (self.peek() == .int_lit or self.peek() == .float_lit) {
                    // Tuple index `.0` or chained `.0.1` (lexed as float `0.1`).
                    const field_tok = self.advance();
                    lhs = try self.addNode(.expr_field, field_tok, lhs, field_tok);
                } else if (self.peek().isAnyKeywordOrIdent()) {
                    const name_tok = self.advance();
                    // Optional turbofish `::<T>` / `::<N>`
                    var tf_span: ?[2]u32 = null;
                    if (self.peek() == .colon_colon and self.peekAt(1) == .lt) {
                        _ = self.advance(); // ::
                        const lt_tok = self.pos;
                        try self.skipAngleBalanced();
                        const end_gt = if (self.pos > lt_tok + 1) self.pos - 1 else lt_tok + 1;
                        tf_span = .{ lt_tok + 1, end_gt };
                    }
                    if (self.peek() == .l_paren) {
                        _ = self.advance();
                        const extra_start = try lists.parseArguments(self);
                        const mnode = try self.addNode(.expr_method_call, name_tok, lhs, extra_start);
                        if (tf_span) |tf| try self.ast.method_turbofish.put(self.gpa, mnode, tf);
                        lhs = mnode;
                    } else {
                        lhs = try self.addNode(.expr_field, name_tok, lhs, dot_tok);
                    }
                } else {
                    break;
                }
            },
            .question => {
                const qtok = self.advance();
                lhs = try self.addNode(.expr_try, qtok, lhs, null_node);
            },
            else => break,
        }
    }
    return lhs;
}
