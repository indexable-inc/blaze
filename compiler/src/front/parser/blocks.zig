const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const AttrMeta = @import("attributes.zig").AttrMeta;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const attrs = @import("attributes.zig");
const decls = @import("declarations.zig");
const exprs = @import("expressions.zig");
const pats = @import("patterns.zig");
const type_rules = @import("types.zig");

pub fn parseBlock(self: *Parser) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        const tok = self.pos;
        _ = self.skipBalanced(.l_brace);
        return self.addNode(.expr_block, tok, 0, 0);
    }
    self.depth += 1;
    defer self.depth -= 1;

    const open_tok = self.advance(); // {
    const stmts_start = self.scratch.items.len;
    defer self.scratch.shrinkRetainingCapacity(stmts_start);

    // Inner attributes inside blocks `#![...]`.
    while (self.atInnerAttr()) {
        try self.scratch.append(self.gpa, try attrs.parseInnerAttr(self, .nested));
    }

    while (self.peek() != .r_brace and self.peek() != .eof) {
        const before = self.pos;
        if (self.eat(.semi)) continue;
        const meta = try attrs.parseOuterAttrs(self);
        const stmt = try parseStmt(self, meta);
        if (meta.is_cfg_disabled) {
            try attrs.recordAttrs(self, meta, stmt);
        } else {
            try self.scratch.append(self.gpa, stmt);
        }
        if (self.pos == before) {
            _ = try self.recordError();
            _ = self.advance();
        }
    }
    _ = self.eat(.r_brace);

    const span = try self.pushSpan(self.scratch.items[stmts_start..]);
    return self.addNode(.expr_block, open_tok, span.start, span.end);
}

fn parseStmt(self: *Parser, meta: AttrMeta) Allocator.Error!NodeIndex {
    if (self.peek() == .kw_let) {
        return parseLetStmt(self);
    }

    if (startsItem(self)) {
        const item = try decls.parseItem(self, .normal);
        try attrs.recordAttrs(self, meta, item);
        return self.addNode(.stmt_item, self.ast.nodes.items(.main_tok)[item], item, null_node);
    }

    const expr = try exprs.parseStmtOrArmExpr(self, false);
    if (self.eat(.semi)) {
        return self.addNode(.stmt_expr_semi, self.ast.nodes.items(.main_tok)[expr], expr, null_node);
    }
    return self.addNode(.stmt_expr, self.ast.nodes.items(.main_tok)[expr], expr, null_node);
}

pub fn startsPureFn(self: *const Parser) bool {
    return self.peek() == .ident and self.peekAt(1) == .kw_fn and std.mem.eql(u8, self.tokSlice(self.pos), "pure");
}
fn startsItem(self: *const Parser) bool {
    return switch (self.peek()) {
        .kw_pub, .kw_fn, .kw_struct, .kw_enum, .kw_trait, .kw_impl, .kw_type, .kw_static, .kw_use, .kw_mod, .kw_extern => true,
        .kw_macro_rules => self.peekAt(1) == .bang,
        .ident => startsPureFn(self) or (std.mem.eql(u8, self.tokSlice(self.pos), "macro") and self.peekAt(1).isIdentLike()),
        .kw_union => self.peekAt(1).isIdentLike(),
        .kw_const => self.peekAt(1) != .l_brace and self.peekAt(1) != .pipe and self.peekAt(1) != .pipe_pipe and self.peekAt(1) != .kw_move, // `const { ... }` is an expression; `const X` / `const fn` is an item.
        .kw_unsafe => switch (self.peekAt(1)) {
            .kw_fn, .kw_trait, .kw_impl, .kw_extern => true,
            else => false,
        },
        .kw_async => self.peekAt(1) == .kw_fn or (self.peekAt(1) == .kw_unsafe and self.peekAt(2) == .kw_fn),
        .kw_default => switch (self.peekAt(1)) {
            .kw_fn, .kw_impl, .kw_const, .kw_type, .kw_unsafe => true,
            else => false,
        },
        else => false,
    };
}

fn parseLetStmt(self: *Parser) Allocator.Error!NodeIndex {
    const let_tok = self.advance(); // let
    const pat = try pats.parsePattern(self);
    var ty: NodeIndex = null_node;
    if (self.eat(.colon)) {
        ty = try type_rules.parseType(self);
    }
    var init_expr: NodeIndex = null_node;
    var else_block: NodeIndex = null_node;
    if (self.eat(.eq)) {
        init_expr = try exprs.parseExpr(self, true);
        if (self.eat(.kw_else)) {
            else_block = try parseBlock(self);
        }
    }
    _ = self.eat(.semi);
    const span = try self.pushSpan(&.{ pat, ty, else_block });
    return self.addNode(.stmt_let, let_tok, span.start, init_expr);
}

pub fn parseIfExpr(self: *Parser) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        _ = self.advance();
        return self.recordError();
    }
    self.depth += 1;
    defer self.depth -= 1;

    const if_tok = self.advance(); // if
    const cond = try exprs.parseExpr(self, false);
    const then_blk = if (self.peek() == .l_brace) try parseBlock(self) else try self.recordError();
    var else_branch: NodeIndex = null_node;
    if (self.eat(.kw_else)) {
        if (self.peek() == .kw_if) {
            else_branch = try parseIfExpr(self);
        } else if (self.peek() == .l_brace) {
            else_branch = try parseBlock(self);
        } else {
            else_branch = try self.recordError();
        }
    }
    const span = try self.pushSpan(&.{ cond, then_blk, else_branch });
    return self.addNode(.expr_if, if_tok, span.start, span.end);
}

pub fn parseMatchExpr(self: *Parser) Allocator.Error!NodeIndex {
    const match_tok = self.advance(); // match
    const scrutinee = try exprs.parseExpr(self, false);
    var arms: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer arms.deinit(self.gpa);
    try arms.append(self.gpa, scrutinee);

    if (self.eat(.l_brace)) {
        while (self.atInnerAttr()) {
            _ = try attrs.parseInnerAttr(self, .nested);
        }
        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            const arm_meta = try attrs.parseOuterAttrs(self);
            if (self.peek() == .r_brace) break;
            const arm_tok = self.pos;
            const pat = try pats.parsePattern(self);
            var guard_expr: NodeIndex = null_node;
            if (self.eat(.kw_if)) {
                guard_expr = try exprs.parseExpr(self, true);
            }
            _ = self.eat(.fat_arrow);
            const body = try exprs.parseStmtOrArmExpr(self, true);
            const arm_node = try self.addNode(.expr_match_arm, arm_tok, pat, body);
            try attrs.recordAttrs(self, arm_meta, arm_node);
            if (guard_expr != null_node) try self.ast.match_arm_guards.put(self.gpa, arm_node, guard_expr);
            try arms.append(self.gpa, arm_node);
            _ = self.eat(.comma);
            if (self.pos == before) _ = self.advance();
        }
        _ = self.eat(.r_brace);
    }

    const span = try self.pushSpan(arms.items);
    return self.addNode(.expr_match, match_tok, span.start, span.end);
}

pub fn parseWhileExpr(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // while
    const cond = try exprs.parseExpr(self, false);
    const body = if (self.peek() == .l_brace) try parseBlock(self) else try self.recordError();
    return self.addNode(.expr_while, tok, cond, body);
}

pub fn parseForExpr(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // for
    const pat = try pats.parsePattern(self);
    _ = self.eat(.kw_in);
    const iter = try exprs.parseExpr(self, false);
    const body = if (self.peek() == .l_brace) try parseBlock(self) else try self.recordError();
    const span = try self.pushSpan(&.{ pat, iter, body });
    return self.addNode(.expr_for, tok, span.start, span.end);
}

pub fn parseLoopExpr(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // loop
    const body = if (self.peek() == .l_brace) try parseBlock(self) else try self.recordError();
    return self.addNode(.expr_loop, tok, body, null_node);
}

pub fn parseClosure(self: *Parser, start_tok: u32, allow_struct_lit: bool) Allocator.Error!NodeIndex {
    var param_pairs: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer param_pairs.deinit(self.gpa);

    if (self.eat(.pipe_pipe)) {
        // Zero-arg closure `|| body`
    } else if (self.eat(.pipe)) {
        while (self.peek() != .pipe and self.peek() != .eof) {
            const before = self.pos;
            _ = try attrs.parseOuterAttrs(self);
            if (self.peek() == .pipe) break;
            const pat = try pats.parseSinglePattern(self);
            var pty: NodeIndex = null_node;
            if (self.eat(.colon)) {
                pty = try type_rules.parseType(self);
            }
            try param_pairs.append(self.gpa, pat);
            try param_pairs.append(self.gpa, pty);
            _ = self.listSeparator(before, .pipe);
        }
        _ = self.eat(.pipe);
    }
    var ret_ty: NodeIndex = null_node;
    const body = if (self.eat(.arrow)) blk: {
        ret_ty = try type_rules.parseType(self);
        break :blk if (self.peek() == .l_brace) try parseBlock(self) else try exprs.parseExpr(self, allow_struct_lit);
    } else try exprs.parseExpr(self, allow_struct_lit);

    const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
    try self.ast.extra_data.append(self.gpa, ret_ty);
    try self.ast.extra_data.append(self.gpa, @intCast(param_pairs.items.len / 2));
    try self.ast.extra_data.appendSlice(self.gpa, param_pairs.items);
    return self.addNode(.expr_closure, start_tok, extra_start, body);
}
