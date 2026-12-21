const std = @import("std");
const Allocator = std.mem.Allocator;
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const item_rules = @import("items.zig");
const blocks = @import("blocks.zig");
const exprs = @import("expressions.zig");

pub fn parseType(self: *Parser) Allocator.Error!NodeIndex {
    return parseTypeWithBounds(self, true);
}

pub fn parseTypeWithBounds(self: *Parser, allow_plus_bounds: bool) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        _ = self.advance();
        return self.recordError();
    }
    self.depth += 1;
    defer self.depth -= 1;

    if (blocks.startsPureFn(self)) _ = self.advance();
    const tok = self.pos;
    const base = switch (self.peek()) {
        .bang => blk: {
            _ = self.advance();
            break :blk try self.addNode(.ty_never, tok, 0, 0);
        },
        .amp, .amp_amp => blk: {
            _ = self.advance();
            if (self.peek() == .lifetime) _ = self.advance();
            const is_mut: u32 = if (self.eat(.kw_mut)) 1 else 0;
            const inner = try parseTypeWithBounds(self, allow_plus_bounds);
            break :blk try self.addNode(.ty_ref, tok, inner, is_mut);
        },
        .star => blk: {
            _ = self.advance();
            _ = self.eat(.kw_const) or self.eat(.kw_mut);
            const inner = try parseTypeWithBounds(self, allow_plus_bounds);
            break :blk try self.addNode(.ty_ptr, tok, inner, null_node);
        },
        .l_bracket => blk: {
            _ = self.advance();
            const elem = try parseType(self);
            if (self.eat(.semi)) {
                const len_expr = try exprs.parseExpr(self, true);
                _ = self.eat(.r_bracket);
                break :blk try self.addNode(.ty_array, tok, elem, len_expr);
            }
            _ = self.eat(.r_bracket);
            break :blk try self.addNode(.ty_slice, tok, elem, null_node);
        },
        .l_paren => blk: {
            _ = self.advance();
            if (self.eat(.r_paren)) {
                break :blk try self.addNode(.ty_tuple, tok, 0, 0);
            }
            const first = try parseType(self);
            if (self.eat(.r_paren)) {
                break :blk try self.addNode(.ty_paren, tok, first, null_node);
            }
            var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
            defer elems.deinit(self.gpa);
            try elems.append(self.gpa, first);
            _ = self.eat(.comma);
            _ = try self.commaList(.r_paren, &elems, parseType);
            const span = try self.pushSpan(elems.items);
            break :blk try self.addNode(.ty_tuple, tok, span.start, span.end);
        },
        .kw_impl => blk: {
            _ = self.advance();
            const inner = try parseTypeBoundTerm(self);
            while (self.eat(.plus)) {
                if (self.peek() == .lifetime) {
                    _ = self.advance();
                } else if (self.peek() != .comma and self.peek() != .r_paren and !self.atGt() and self.peek() != .l_brace and self.peek() != .semi) {
                    _ = try parseTypeBoundTerm(self);
                }
            }
            break :blk try self.addNode(.ty_impl_trait, tok, inner, null_node);
        },
        .kw_dyn => blk: {
            _ = self.advance();
            const inner = try parseTypeBoundTerm(self);
            while (self.eat(.plus)) {
                if (self.peek() == .lifetime) {
                    _ = self.advance();
                } else if (self.peek() != .comma and self.peek() != .r_paren and !self.atGt() and self.peek() != .l_brace and self.peek() != .semi) {
                    _ = try parseTypeBoundTerm(self);
                }
            }
            break :blk try self.addNode(.ty_dyn_trait, tok, inner, null_node);
        },
        .kw_for, .kw_unsafe, .kw_extern, .kw_fn => blk: {
            if (self.peek() == .kw_for) {
                _ = self.advance();
                _ = try item_rules.parseGenerics(self);
            }
            if (self.peek() == .kw_unsafe) {
                self.ast.summary.unsafe_count += 1;
                _ = self.advance();
            }
            if (self.peek() == .kw_extern) {
                self.ast.summary.extern_count += 1;
                _ = self.advance();
                if (self.peek() == .str_lit or self.peek() == .raw_str_lit) _ = self.advance();
            }
            if (self.eat(.kw_fn)) {
                const open = self.pos;
                var inputs: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer inputs.deinit(self.gpa);
                if (self.eat(.l_paren)) {
                    while (self.peek() != .r_paren and self.peek() != .eof) {
                        if (self.peekAt(1) == .colon) {
                            _ = self.advance();
                            _ = self.advance();
                        }
                        if (self.eat(.dot_dot_dot)) {
                            try inputs.append(self.gpa, null_node);
                            break;
                        }
                        try inputs.append(self.gpa, try parseType(self));
                        if (!self.eat(.comma)) break;
                    }
                    _ = self.eat(.r_paren);
                }
                const span = try self.pushSpan(inputs.items);
                const params = try self.addNode(.ty_tuple, open, span.start, span.end);
                var ret: NodeIndex = null_node;
                if (self.eat(.arrow)) ret = try parseType(self);
                break :blk try self.addNode(.ty_fn_ptr, tok, params, ret);
            }
            // Higher-ranked trait bound `for<'a> Trait<'a>`
            break :blk try parseTypePath(self, allow_plus_bounds);
        },
        .lt, .shl => blk: {
            // Qualified type `<T as Trait>::Item`
            const double = self.peek() == .shl;
            _ = self.advance();
            if (double) self.pending = .lt;
            _ = try parseType(self);
            if (self.eat(.kw_as)) _ = try parseType(self);
            _ = self.eatGt();
            while (self.eat(.colon_colon)) {
                if (self.peek().isAnyKeywordOrIdent()) _ = self.advance();
                if (self.peek() == .lt) try self.skipAngleBalanced();
            }
            break :blk try self.addNode(.ty_path, tok, tok, self.pos);
        },
        else => blk: {
            if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "_")) {
                _ = self.advance();
                break :blk try self.addNode(.ty_infer, tok, 0, 0);
            }
            break :blk try parseTypePath(self, allow_plus_bounds);
        },
    };

    // Bare trait object bounds `Trait + Send + 'static` (disabled in `TypeNoBounds` like `x as usize + y`).
    while (allow_plus_bounds and self.peek() == .plus) {
        // Only consume `+` inside type position when followed by lifetime, ident, `for`, `?`, or `(`.
        const next = self.peekAt(1);
        if ((next == .l_bracket and self.peekAt(2) == .kw_const and self.peekAt(3) == .r_bracket) or next == .lifetime or next == .question or next == .kw_for or next == .kw_const or next == .colon_colon or next.isIdentLike() or next == .kw_Self) {
            _ = self.advance();
            if (self.peek() == .lifetime) {
                _ = self.advance();
            } else {
                _ = try parseTypeBoundTerm(self);
            }
        } else break;
    }
    if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "via")) {
        const via = self.advance();
        try self.ast.via_tokens.put(self.gpa, via, {});
        if (!self.peek().isIdentLike()) return self.recordError();
        const witness = try parseTypePath(self, false);
        return self.addNode(.ty_via, via, base, witness);
    }
    return base;
}

fn parseTypeBoundTerm(self: *Parser) Allocator.Error!NodeIndex {
    if (self.peek() == .l_bracket and self.peekAt(1) == .kw_const and self.peekAt(2) == .r_bracket) self.pos += 3;
    _ = self.eat(.question);
    _ = self.eat(.tilde);
    _ = self.eat(.kw_const);
    if (self.peek() == .kw_for) {
        _ = self.advance();
        _ = try item_rules.parseGenerics(self);
        if (self.peek() == .l_bracket and self.peekAt(1) == .kw_const and self.peekAt(2) == .r_bracket) self.pos += 3;
    }
    if (self.peek() == .l_paren) {
        const tok = self.pos;
        _ = self.skipBalanced(.l_paren);
        return self.addNode(.ty_paren, tok, tok, self.pos);
    }
    if (self.peek() == .lifetime) {
        const tok = self.advance();
        return self.addNode(.ty_path, tok, tok, self.pos);
    }
    return parseTypePath(self, true);
}

fn parseTypePath(self: *Parser, allow_double_angle: bool) Allocator.Error!NodeIndex {
    const start_tok = self.pos;
    _ = self.eat(.colon_colon);
    if (!self.peek().isAnyKeywordOrIdent()) {
        return self.recordError();
    }
    _ = self.advance();
    while (true) {
        if (self.peek() == .colon_colon) {
            _ = self.advance();
            if (self.peek() == .lt) {
                try self.skipAngleBalanced();
            } else if (self.peek().isAnyKeywordOrIdent()) {
                _ = self.advance();
            } else break;
        } else if (self.peek() == .lt or (allow_double_angle and self.peek() == .shl)) {
            try self.skipAngleBalanced();
        } else if (self.peek() == .l_paren) {
            // `Fn(A, B) -> C`
            _ = self.skipBalanced(.l_paren);
            if (self.eat(.arrow)) {
                _ = try parseType(self);
            }
        } else break;
    }
    if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
        _ = self.advance();
        const end_tok = self.skipBalanced(null);
        self.ast.summary.macro_call_count += 1;
        return self.addNode(.ty_macro, start_tok, start_tok, end_tok);
    }
    return self.addNode(.ty_path, start_tok, start_tok, self.pos);
}
