const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const TokenTag = lexer.TokenTag;
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const Ast = @import("ast.zig").Ast;
const attrs = @import("attributes.zig");
const exprs = @import("expressions.zig");

pub fn elementEnabled(self: *Parser) Allocator.Error!bool {
    const meta = try attrs.parseOuterAttrs(self);
    return meta.enabled(self.cfg_env);
}

pub fn elementExpr(self: *Parser, enabled: bool) Allocator.Error!NodeIndex {
    if (enabled) return exprs.parseExpr(self, true);
    // Use the grammar to locate the separator (closures and generics contain
    // commas), keeping disabled nodes and diagnostics out of the file AST.
    const saved = self.ast;
    var discard: Ast = .{};
    defer discard.deinit(self.gpa);
    self.ast = &discard;
    defer self.ast = saved;
    _ = try self.addNode(.root, self.pos, 0, 0);
    _ = try exprs.parseExpr(self, true);
    return null_node;
}

pub fn parseListElement(self: *Parser, elems: *std.ArrayListUnmanaged(NodeIndex)) Allocator.Error!void {
    const expr = try elementExpr(self, try elementEnabled(self));
    if (expr != null_node) try elems.append(self.gpa, expr);
}

const ExprElements = struct {
    buffer: []NodeIndex,
    inline_len: usize = 0,
    overflow: std.ArrayListUnmanaged(NodeIndex) = .empty,

    fn reserve(self: *ExprElements, gpa: Allocator, count: usize) Allocator.Error![]NodeIndex {
        if (self.overflow.items.len == 0) {
            const start = self.inline_len;
            if (count <= self.buffer.len - start) {
                self.inline_len += count;
                return self.buffer[start..self.inline_len];
            }
            try self.overflow.ensureUnusedCapacity(gpa, start + count);
            self.overflow.appendSliceAssumeCapacity(self.buffer[0..start]);
        }
        return self.overflow.addManyAsSlice(gpa, count);
    }

    fn items(self: *const ExprElements) []const NodeIndex {
        return if (self.overflow.items.len == 0) self.buffer[0..self.inline_len] else self.overflow.items;
    }
};

inline fn arrayLiteral(tag: TokenTag) bool {
    return switch (tag) {
        .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => true,
        else => false,
    };
}

pub fn parseParenOrTupleExpr(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // (
    if (self.eat(.r_paren)) {
        return self.addNode(.expr_tuple, tok, 0, 0);
    }
    const first = try exprs.parseExpr(self, true);
    if (self.eat(.r_paren)) {
        return self.addNode(.expr_paren, tok, first, null_node);
    }
    var inline_elems: [8]NodeIndex = undefined;
    var elems = ExprElements{ .buffer = &inline_elems };
    defer elems.overflow.deinit(self.gpa);
    (try elems.reserve(self.gpa, 1))[0] = first;
    _ = self.eat(.comma);
    while (self.peek() != .r_paren and self.peek() != .eof) {
        const before = self.pos;
        (try elems.reserve(self.gpa, 1))[0] = try exprs.parseExpr(self, true);
        _ = self.listSeparator(before, .r_paren);
    }
    _ = self.eat(.r_paren);
    const span = try self.pushSpan(elems.items());
    return self.addNode(.expr_tuple, tok, span.start, span.end);
}

pub fn parseArrayExpr(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // [
    if (self.eat(.r_bracket)) {
        return self.addNode(.expr_array, tok, 0, 0);
    }
    if (self.depth < max_depth and arrayLiteral(self.peek())) {
        const pair = self.peekAt(1) == .comma and arrayLiteral(self.peekAt(2));
        const after: u32 = if (pair) 3 else 1;
        const close = after + @as(u32, @intFromBool(self.peekAt(after) == .comma));
        if (self.peekAt(close) == .r_bracket) {
            var literals: [2]NodeIndex = undefined;
            literals[0] = try self.addNode(.expr_literal, self.pos, 0, 0);
            if (pair) literals[1] = try self.addNode(.expr_literal, self.pos + 2, 0, 0);
            self.pos += close + 1;
            const span = try self.pushSpan(literals[0..if (pair) @as(usize, 2) else 1]);
            return self.addNode(.expr_array, tok, span.start, span.end);
        }
    }
    const first = try elementExpr(self, try elementEnabled(self));
    if (self.eat(.semi)) {
        const count_expr = try exprs.parseExpr(self, true);
        _ = self.eat(.r_bracket);
        if (first == null_node) return self.addNode(.expr_array, tok, 0, 0);
        return self.addNode(.expr_array_repeat, tok, first, count_expr);
    }
    var inline_elems: [16]NodeIndex = undefined;
    var elems = ExprElements{ .buffer = &inline_elems };
    defer elems.overflow.deinit(self.gpa);
    if (first != null_node) (try elems.reserve(self.gpa, 1))[0] = first;
    _ = self.eat(.comma);
    while (self.peek() != .r_bracket and self.peek() != .eof) {
        const before = self.pos;
        // Batch complete two-literal rows. Requiring the outer comma
        // excludes postfix/infix continuations and repeat expressions.
        if (self.depth + 1 < max_depth and self.peek() == .l_bracket) {
            while (self.tags.len - self.pos >= 6) {
                const row = self.tags[self.pos..][0..6];
                if (row[0] != .l_bracket or !arrayLiteral(row[1]) or row[2] != .comma or
                    !arrayLiteral(row[3]) or row[4] != .r_bracket or row[5] != .comma) break;
                self.pos += 6;
            }
            if (self.pos != before) {
                const count = (self.pos - before) / 6;
                const indices = try elems.reserve(self.gpa, count);
                const nodes = &self.ast.nodes;
                try nodes.ensureUnusedCapacity(self.gpa, 3 * count);
                const extra = &self.ast.extra_data;
                try extra.ensureUnusedCapacity(self.gpa, 2 * count);
                for (indices, 0..) |*index, i| {
                    const open = before + @as(u32, @intCast(i * 6));
                    const base: u32 = @intCast(nodes.len);
                    const offset: u32 = @intCast(extra.items.len);
                    inline for (.{ 1, 3 }) |delta| nodes.appendAssumeCapacity(.{
                        .tag = .expr_literal,
                        .main_tok = open + delta,
                        .lhs = 0,
                        .rhs = 0,
                    });
                    extra.appendSliceAssumeCapacity(&.{ base, base + 1 });
                    nodes.appendAssumeCapacity(.{ .tag = .expr_array, .main_tok = open, .lhs = offset, .rhs = offset + 2 });
                    index.* = base + 2;
                }
                continue;
            }
        }
        // Keep parseExprBp's depth recovery. Each complete literal here
        // occupies two tokens except for a final literal without a comma.
        while (self.depth < max_depth) {
            if (!arrayLiteral(self.peek())) break;
            switch (self.peekAt(1)) {
                .comma => self.pos += 2,
                .r_bracket => {
                    self.pos += 1;
                    break;
                },
                else => break,
            }
        }
        if (self.pos != before) {
            const count = (self.pos - before + 1) / 2;
            const indices = try elems.reserve(self.gpa, count);
            const nodes = &self.ast.nodes;
            try nodes.ensureUnusedCapacity(self.gpa, count);
            const start = nodes.len;
            nodes.len += count;
            @memset(nodes.items(.tag)[start..], .expr_literal);
            @memset(nodes.items(.lhs)[start..], 0);
            @memset(nodes.items(.rhs)[start..], 0);
            for (nodes.items(.main_tok)[start..], indices, 0..) |*literal, *index, i| {
                literal.* = before + @as(u32, @intCast(i * 2));
                index.* = @intCast(start + i);
            }
            continue;
        }
        const expr = try elementExpr(self, try elementEnabled(self));
        if (expr != null_node) (try elems.reserve(self.gpa, 1))[0] = expr;
        _ = self.listSeparator(before, .r_bracket);
    }
    _ = self.eat(.r_bracket);
    const span = try self.pushSpan(elems.items());
    return self.addNode(.expr_array, tok, span.start, span.end);
}

pub fn parseArguments(self: *Parser) Allocator.Error!u32 {
    const args_start = self.scratch.items.len;
    defer self.scratch.shrinkRetainingCapacity(args_start);
    while (self.peek() != .r_paren and self.peek() != .eof) {
        const before = self.pos;
        try parseListElement(self, &self.scratch);
        _ = self.listSeparator(before, .r_paren);
    }
    _ = self.eat(.r_paren);
    const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
    try self.ast.extra_data.append(self.gpa, @intCast(self.scratch.items.len - args_start));
    try self.ast.extra_data.appendSlice(self.gpa, self.scratch.items[args_start..]);
    return extra_start;
}
