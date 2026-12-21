const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const TokenTag = lexer.TokenTag;
const Parser = @import("cursor.zig");
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const attrs = @import("attributes.zig");
const decls = @import("declarations.zig");
const blocks = @import("blocks.zig");
const exprs = @import("expressions.zig");
const pats = @import("patterns.zig");
const type_rules = @import("types.zig");

pub fn parseGenerics(self: *Parser) Allocator.Error!NodeIndex {
    if (self.peek() != .lt) return null_node;
    const start_tok = self.pos;
    try self.skipAngleBalanced();
    return self.addNode(.generic_params, start_tok, start_tok, self.pos);
}

fn parseWhereClause(self: *Parser) Allocator.Error!NodeIndex {
    if (self.peek() != .kw_where) return null_node;
    const start_tok = self.advance(); // where
    while (self.peek() != .eof and self.peek() != .l_brace and self.peek() != .semi and self.peek() != .eq) {
        if (self.peek() == .kw_const and self.peekAt(1) == .l_brace) {
            _ = self.advance();
            _ = try blocks.parseBlock(self);
        } else if (self.peek() == .l_paren or self.peek() == .l_bracket) {
            _ = self.skipBalanced(null);
        } else if (self.peek() == .lt) {
            _ = try parseGenerics(self);
        } else {
            _ = self.advance();
        }
    }
    return self.addNode(.where_clause, start_tok, start_tok, self.pos);
}

pub fn parseFnItem(self: *Parser) Allocator.Error!NodeIndex {
    const fn_tok = self.advance(); // fn
    const name_tok = if (self.peek().isIdentLike()) self.advance() else self.pos;
    self.ast.summary.fn_count += 1;

    _ = try parseGenerics(self);

    // Parameter list `( ... )`.
    const params_start = self.scratch.items.len;
    defer self.scratch.shrinkRetainingCapacity(params_start);
    if (self.eat(.l_paren)) {
        while (self.peek() != .r_paren and self.peek() != .eof) {
            const before = self.pos;
            _ = try attrs.parseOuterAttrs(self);
            const param_tok = self.pos;
            if (self.peek() == .dot_dot_dot) {
                _ = self.advance();
                try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, null_node, null_node));
            } else if (isSelfParam(self)) {
                _ = self.eat(.amp);
                if (self.peek() == .lifetime) _ = self.advance();
                _ = self.eat(.kw_mut);
                _ = self.eat(.kw_self);
                var self_ty: NodeIndex = null_node;
                if (self.eat(.colon)) {
                    self_ty = try type_rules.parseType(self);
                }
                try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, null_node, self_ty));
            } else {
                const pat = try pats.parsePattern(self);
                var ty: NodeIndex = null_node;
                if (self.eat(.colon)) {
                    if (!self.eat(.dot_dot_dot)) ty = try type_rules.parseType(self);
                }
                try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, pat, ty));
            }
            _ = self.listSeparator(before, .r_paren);
        }
        _ = self.eat(.r_paren);
    }

    // Optional return type `-> Ty`.
    var ret_ty: NodeIndex = null_node;
    if (self.eat(.arrow)) {
        ret_ty = try type_rules.parseType(self);
    }

    if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "using")) {
        _ = self.advance();
        while (true) {
            if (!self.peek().isIdentLike()) {
                _ = try self.recordError();
                break;
            }
            _ = self.advance();
            if (self.eat(.colon)) _ = try type_rules.parseType(self);
            if (!self.eat(.comma)) break;
        }
    }
    _ = try parseWhereClause(self);

    var body: NodeIndex = null_node;
    const deferred = self.deferred_bodies != null and self.peek() == .l_brace;
    const opening = self.pos;
    if (deferred) {
        _ = self.skipBalanced(.l_brace);
    } else if (self.peek() == .l_brace) {
        const enclosing = self.function_name;
        self.function_name = name_tok;
        defer self.function_name = enclosing;
        body = try blocks.parseBlock(self);
    } else {
        _ = self.eat(.semi);
    }

    const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
    try self.ast.extra_data.append(self.gpa, name_tok);
    try self.ast.extra_data.append(self.gpa, ret_ty);
    try self.ast.extra_data.append(self.gpa, @intCast(self.scratch.items.len - params_start));
    try self.ast.extra_data.appendSlice(self.gpa, self.scratch.items[params_start..]);
    const item = try self.addNode(.item_fn, fn_tok, extra_start, body);
    if (deferred) try self.deferred_bodies.?.put(self.gpa, item, opening);
    return item;
}

fn isSelfParam(self: *const Parser) bool {
    var off: u32 = 0;
    if (self.peekAt(off) == .amp) {
        off += 1;
        if (self.peekAt(off) == .lifetime) off += 1;
    }
    if (self.peekAt(off) == .kw_mut) off += 1;
    return self.peekAt(off) == .kw_self;
}

const Aggregate = enum { record, union_type };
pub fn parseStructItem(self: *Parser, kind: Aggregate) Allocator.Error!NodeIndex {
    var is_unit = false;
    const kw_tok = self.advance(); // struct or union
    _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
    if (kind == .record) self.ast.summary.struct_count += 1;

    _ = try parseGenerics(self);

    var fields: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer fields.deinit(self.gpa);

    if (self.peek() == .l_paren) {
        // Tuple struct `struct Foo(pub T, U) where ...;`
        _ = self.advance();
        while (self.peek() != .r_paren and self.peek() != .eof) {
            const before = self.pos;
            const fmeta = try attrs.parseOuterAttrs(self);
            decls.parseVisibility(self);
            const ftok = self.pos;
            const ty = try type_rules.parseType(self);
            const field = try self.addNode(.field_decl, ftok, null_node, ty);
            try attrs.recordAttrs(self, fmeta, field);
            try fields.append(self.gpa, field);
            _ = self.listSeparator(before, .r_paren);
        }
        _ = self.eat(.r_paren);
        _ = try parseWhereClause(self);
        _ = self.eat(.semi);
    } else {
        _ = try parseWhereClause(self);
        if (self.eat(.l_brace)) {
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                const fmeta = try attrs.parseOuterAttrs(self);
                decls.parseVisibility(self);
                const ftok = self.pos;
                if (self.peek().isIdentLike()) _ = self.advance();
                var ty: NodeIndex = null_node;
                if (self.eat(.colon)) {
                    ty = try type_rules.parseType(self);
                    if (self.eat(.eq)) _ = try exprs.parseExpr(self, true);
                }
                const field = try self.addNode(.field_decl, ftok, ftok, ty);
                try attrs.recordAttrs(self, fmeta, field);
                try fields.append(self.gpa, field);
                _ = self.listSeparator(before, .r_brace);
            }
            _ = self.eat(.r_brace);
        } else {
            is_unit = self.eat(.semi) and kind == .record;
        }
    }

    const span = try self.pushSpan(fields.items);
    const node = try self.addNode(if (kind == .union_type) .item_union else .item_struct, kw_tok, span.start, span.end);
    if (is_unit) try self.ast.unit_structs.put(self.gpa, node, {});
    return node;
}

pub fn parseEnumItem(self: *Parser) Allocator.Error!NodeIndex {
    const kw_tok = self.advance(); // enum
    _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
    self.ast.summary.enum_count += 1;

    _ = try parseGenerics(self);
    _ = try parseWhereClause(self);

    var variants: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer variants.deinit(self.gpa);

    if (self.eat(.l_brace)) {
        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            const vmeta = try attrs.parseOuterAttrs(self);
            if (self.peek() == .r_brace) break;
            const vtok = self.advance();
            var payload_extra: u32 = null_node;
            var field_name_span: ?[2]u32 = null;
            if (self.peek() == .l_paren) {
                _ = self.advance();
                var p_tys: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer p_tys.deinit(self.gpa);
                while (self.peek() != .r_paren and self.peek() != .eof) {
                    const fb = self.pos;
                    const fmeta = try attrs.parseOuterAttrs(self);
                    decls.parseVisibility(self);
                    const pt = try type_rules.parseType(self);
                    try attrs.recordAttrs(self, fmeta, pt);
                    try p_tys.append(self.gpa, pt);
                    if (!self.eat(.comma) and self.pos == fb and self.peek() != .r_paren) _ = self.advance();
                }
                _ = self.eat(.r_paren);
                if (p_tys.items.len > 0) {
                    payload_extra = @intCast(self.ast.extra_data.items.len);
                    try self.ast.extra_data.append(self.gpa, @intCast(p_tys.items.len));
                    try self.ast.extra_data.appendSlice(self.gpa, p_tys.items);
                }
            } else if (self.peek() == .l_brace) {
                _ = self.advance();
                var p_tys: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer p_tys.deinit(self.gpa);
                var f_names: std.ArrayListUnmanaged(u32) = .empty;
                defer f_names.deinit(self.gpa);
                while (self.peek() != .r_brace and self.peek() != .eof) {
                    const fb = self.pos;
                    const fmeta = try attrs.parseOuterAttrs(self);
                    decls.parseVisibility(self);
                    const ftok = if (self.peek().isIdentLike()) self.advance() else self.pos;
                    if (self.eat(.colon)) {
                        const pt = try type_rules.parseType(self);
                        try attrs.recordAttrs(self, fmeta, pt);
                        try p_tys.append(self.gpa, pt);
                        try f_names.append(self.gpa, ftok);
                    }
                    if (!self.eat(.comma) and self.pos == fb and self.peek() != .r_brace) _ = self.advance();
                }
                _ = self.eat(.r_brace);
                if (p_tys.items.len > 0) {
                    payload_extra = @intCast(self.ast.extra_data.items.len);
                    try self.ast.extra_data.append(self.gpa, @intCast(p_tys.items.len));
                    try self.ast.extra_data.appendSlice(self.gpa, p_tys.items);
                    const fn_start: u32 = @intCast(self.ast.extra_data.items.len);
                    try self.ast.extra_data.appendSlice(self.gpa, f_names.items);
                    field_name_span = .{ fn_start, @intCast(f_names.items.len) };
                }
            }
            var discr: NodeIndex = null_node;
            if (self.eat(.eq)) {
                discr = try exprs.parseExpr(self, true);
            }
            const vnode = try self.addNode(.enum_variant, vtok, payload_extra, discr);
            try attrs.recordAttrs(self, vmeta, vnode);
            if (field_name_span) |fns| try self.ast.enum_variant_field_names.put(self.gpa, vnode, fns);
            try variants.append(self.gpa, vnode);
            _ = self.listSeparator(before, .r_brace);
        }
        _ = self.eat(.r_brace);
    }

    const span = try self.pushSpan(variants.items);
    return self.addNode(.item_enum, kw_tok, span.start, span.end);
}

pub fn parseTraitItem(self: *Parser) Allocator.Error!NodeIndex {
    const kw_tok = self.advance(); // trait
    _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
    self.ast.summary.trait_count += 1;

    _ = try parseGenerics(self);
    if (self.eat(.colon) or self.eat(.eq)) {
        try skipTypeBounds(self, .l_brace);
    }
    _ = try parseWhereClause(self);

    const span = try decls.parseMembers(self, .normal, &.{});
    return self.addNode(.item_trait, kw_tok, span.start, span.end);
}

pub fn parseImplItem(self: *Parser) Allocator.Error!NodeIndex {
    const kw_tok = self.advance(); // impl
    self.ast.summary.impl_count += 1;
    const name = if (self.peek().isIdentLike() and self.peekAt(1) == .colon) self.advance() else null;
    if (name != null) _ = self.advance();

    _ = try parseGenerics(self);
    _ = self.eat(.kw_const);
    const negative = self.peekAt(1) != .l_brace and self.peekAt(1) != .kw_where and self.eat(.bang);
    const first_ty = try type_rules.parseType(self);
    var trait_ty: NodeIndex = null_node;
    var self_ty: NodeIndex = first_ty;
    if (self.eat(.kw_for)) {
        trait_ty = first_ty;
        if (self.peek() == .dot_dot) {
            _ = self.advance(); // `impl Trait for .. {}`
            self_ty = null_node;
        } else {
            self_ty = try type_rules.parseType(self);
        }
    }
    var capability: ?u32 = null;
    if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "using")) {
        _ = self.advance();
        if (!self.peek().isIdentLike()) return self.recordError();
        capability = self.advance();
        if (!self.eat(.colon)) return self.recordError();
        _ = try type_rules.parseType(self);
    }
    _ = try parseWhereClause(self);

    const span = try decls.parseMembers(self, .normal, &.{ trait_ty, self_ty });
    const node = try self.addNode(.item_impl, kw_tok, span.start, span.end);
    if (capability) |cap| try self.ast.impl_capabilities.put(self.gpa, node, cap);
    if (name) |token| {
        if (negative or trait_ty == null_node or self_ty == null_node) _ = try self.recordError();
        try self.ast.named_impls.put(self.gpa, node, token);
    }
    if (negative) try self.ast.negative_impls.put(self.gpa, node, {});
    return node;
}

pub fn parseTypeAliasItem(self: *Parser) Allocator.Error!NodeIndex {
    const kw_tok = self.advance(); // type
    const name_tok = if (self.peek().isIdentLike()) self.advance() else self.pos;
    _ = try parseGenerics(self);
    if (self.eat(.colon)) {
        try skipTypeBounds(self, .eq);
    }
    _ = try parseWhereClause(self);
    var target: NodeIndex = null_node;
    if (self.eat(.eq)) {
        target = try type_rules.parseType(self);
        _ = try parseWhereClause(self);
    }
    _ = self.eat(.semi);
    return self.addNode(.item_type_alias, kw_tok, name_tok, target);
}

pub fn parseConstOrStaticItem(self: *Parser) Allocator.Error!NodeIndex {
    const is_const = self.peek() == .kw_const;
    const kw_tok = self.advance(); // const or static
    if (!is_const) _ = self.eat(.kw_mut);
    const name_tok = self.advance();
    var ty: NodeIndex = null_node;
    if (self.eat(.colon)) {
        ty = try type_rules.parseType(self);
    }
    var init_expr: NodeIndex = null_node;
    if (self.eat(.eq)) {
        init_expr = try exprs.parseExpr(self, true);
    }
    _ = self.eat(.semi);
    _ = name_tok;
    return self.addNode(if (is_const) .item_const else .item_static, kw_tok, ty, init_expr);
}

fn skipTypeBounds(self: *Parser, comptime stop: TokenTag) Allocator.Error!void {
    while (self.peek() != .eof and self.peek() != stop and self.peek() != .kw_where and self.peek() != .semi) {
        if (self.peek() == .l_paren or self.peek() == .l_bracket) {
            _ = self.skipBalanced(null);
        } else if (self.peek() == .lt) {
            try self.skipAngleBalanced();
        } else {
            _ = self.advance();
        }
    }
}
