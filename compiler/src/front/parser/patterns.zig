const std = @import("std");
const Allocator = std.mem.Allocator;
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const attrs = @import("attributes.zig");
const type_rules = @import("types.zig");

pub fn parsePattern(self: *Parser) Allocator.Error!NodeIndex {
    _ = self.eat(.pipe); // Optional leading `|` in Rust 2021+ or-patterns
    var lhs = try parseSinglePattern(self);
    while (self.eat(.pipe)) {
        const rhs = try parseSinglePattern(self);
        lhs = try self.addNode(.pat_or, self.pos, lhs, rhs);
    }
    return lhs;
}

pub fn parseSinglePattern(self: *Parser) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        _ = self.advance();
        return self.recordError();
    }
    self.depth += 1;
    defer self.depth -= 1;

    const tok = self.pos;
    switch (self.peek()) {
        .dot_dot => {
            _ = self.advance();
            if (isRangePatEnd(self)) {
                const end_pat = try parseSinglePattern(self);
                return self.addNode(.pat_range, tok, null_node, end_pat);
            }
            return self.addNode(.pat_rest, tok, 0, 0);
        },
        .dot_dot_eq => {
            _ = self.advance();
            const end_pat = try parseSinglePattern(self);
            return self.addNode(.pat_range, tok, null_node, end_pat);
        },
        .amp, .amp_amp => {
            _ = self.advance();
            _ = self.eat(.kw_mut);
            const inner = try parseSinglePattern(self);
            return self.addNode(.pat_ref, tok, inner, null_node);
        },
        .l_paren => {
            _ = self.advance();
            var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
            defer elems.deinit(self.gpa);
            const has_comma = try self.commaList(.r_paren, &elems, parsePattern);
            if (!has_comma and elems.items.len == 1) return elems.items[0];
            const span = try self.pushSpan(elems.items);
            return self.addNode(.pat_tuple, tok, span.start, span.end);
        },
        .l_bracket => {
            _ = self.advance();
            var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
            defer elems.deinit(self.gpa);
            _ = try self.commaList(.r_bracket, &elems, parsePattern);
            const span = try self.pushSpan(elems.items);
            return self.addNode(.pat_slice, tok, span.start, span.end);
        },
        .minus, .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => {
            const is_neg: u32 = if (self.peek() == .minus) blk: {
                _ = self.advance();
                break :blk 1;
            } else 0;
            const lit_tok = self.advance();
            const lit_node = try self.addNode(.pat_lit, lit_tok, is_neg, 0);
            if (self.peek() == .dot_dot or self.peek() == .dot_dot_eq or self.peek() == .dot_dot_dot) {
                const rtok = self.advance();
                const rhs = if (isRangePatEnd(self)) try parseSinglePattern(self) else null_node;
                return self.addNode(.pat_range, rtok, lit_node, rhs);
            }
            return lit_node;
        },
        .kw_ref, .kw_mut => {
            const is_ref: u32 = if (self.eat(.kw_ref)) 2 else 0;
            const is_mut: u32 = if (self.eat(.kw_mut)) 1 else 0;
            const id_tok = self.advance();
            var sub: NodeIndex = null_node;
            if (self.eat(.at)) {
                sub = try parseSinglePattern(self);
            }
            return self.addNode(.pat_ident, id_tok, sub, is_ref | is_mut);
        },
        .lt => {
            // Qualified path pattern `<T as Trait>::ASSOC`
            _ = self.advance();
            _ = try type_rules.parseType(self);
            if (self.eat(.kw_as)) _ = try type_rules.parseType(self);
            _ = self.eatGt();
            while (self.eat(.colon_colon)) {
                if (self.peek().isAnyKeywordOrIdent()) _ = self.advance();
            }
            return self.addNode(.pat_path, tok, tok, self.pos);
        },
        else => {
            if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "_")) {
                _ = self.advance();
                return self.addNode(.pat_wild, tok, 0, 0);
            }
            // Path, binding, tuple struct, struct pattern, or range path pattern.
            _ = self.eat(.colon_colon);
            if (self.peek().isAnyKeywordOrIdent()) {
                _ = self.advance();
            } else {
                return self.recordError();
            }
            while (self.peek() == .colon_colon) {
                _ = self.advance();
                if (self.peek() == .lt) {
                    try self.skipAngleBalanced();
                } else if (self.peek().isAnyKeywordOrIdent()) {
                    _ = self.advance();
                } else break;
            }
            if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
                _ = self.advance();
                const end_tok = self.skipBalanced(null);
                self.ast.summary.macro_call_count += 1;
                return self.addNode(.pat_macro, tok, tok, end_tok);
            }
            if (self.eat(.at)) {
                const sub = try parseSinglePattern(self);
                return self.addNode(.pat_ident, tok, sub, 0);
            }
            if (self.peek() == .l_paren) {
                _ = self.advance();
                var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer elems.deinit(self.gpa);
                _ = try self.commaList(.r_paren, &elems, parsePattern);
                const span = try self.pushSpan(elems.items);
                return self.addNode(.pat_tuple_struct, tok, span.start, span.end);
            }
            if (self.peek() == .l_brace) {
                _ = self.advance();
                var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer elems.deinit(self.gpa);
                while (self.peek() != .r_brace and self.peek() != .eof) {
                    const before = self.pos;
                    _ = try attrs.parseOuterAttrs(self);
                    if (self.peek() == .r_brace) break;
                    if (self.eat(.dot_dot)) {
                        try elems.append(self.gpa, try self.addNode(.pat_rest, before, 0, 0));
                        _ = self.eat(.comma);
                        break;
                    }
                    const is_ref: u32 = if (self.eat(.kw_ref)) 2 else 0;
                    const is_mut: u32 = if (self.eat(.kw_mut)) 1 else 0;
                    const ftok = self.advance();
                    if (self.eat(.colon)) {
                        const sub = try parsePattern(self);
                        try elems.append(self.gpa, try self.addNode(.pat_field, ftok, sub, 0));
                    } else {
                        try elems.append(self.gpa, try self.addNode(.pat_ident, ftok, null_node, is_ref | is_mut));
                    }
                    _ = self.listSeparator(before, .r_brace);
                }
                _ = self.eat(.r_brace);
                const span = try self.pushSpan(elems.items);
                return self.addNode(.pat_struct, tok, span.start, span.end);
            }
            if (self.peek() == .dot_dot or self.peek() == .dot_dot_eq or self.peek() == .dot_dot_dot) {
                const rtok = self.advance();
                const rhs = if (isRangePatEnd(self)) try parseSinglePattern(self) else null_node;
                return self.addNode(.pat_range, rtok, tok, rhs);
            }
            return self.addNode(.pat_path, tok, tok, self.pos);
        },
    }
}

fn isRangePatEnd(self: *const Parser) bool {
    return switch (self.peek()) {
        .minus, .int_lit, .float_lit, .char_lit, .byte_lit, .ident, .raw_ident, .colon_colon, .kw_self, .kw_Self, .kw_super, .kw_crate => true,
        else => false,
    };
}
