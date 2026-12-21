const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const attrs = @import("attributes.zig");
const item_rules = @import("items.zig");
const blocks = @import("blocks.zig");

pub fn parseFile(self: *Parser) Allocator.Error!void {
    var items: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer items.deinit(self.gpa);

    // Parse leading inner attributes `#![...]`.
    while (self.atInnerAttr()) {
        const attr = try attrs.parseInnerAttr(self, .file);
        try items.append(self.gpa, attr);
    }

    while (self.peek() != .eof) {
        const before = self.pos;
        if (self.atInnerAttr()) {
            const attr = try attrs.parseInnerAttr(self, .nested);
            try items.append(self.gpa, attr);
            continue;
        }
        if (self.eat(.semi)) continue;
        const item = try parseItem(self, .normal);
        try items.append(self.gpa, item);
        if (self.pos == before) {
            _ = try self.recordError();
            _ = self.advance();
        }
    }

    const span = try self.pushSpan(items.items);
    self.ast.nodes.items(.lhs)[0] = span.start;
    self.ast.nodes.items(.rhs)[0] = span.end;
}

pub fn parseVisibility(self: *Parser) void {
    if (self.peek() != .kw_pub) return;
    _ = self.advance();
    if (self.peek() == .l_paren) {
        _ = self.skipBalanced(.l_paren);
    }
}

const ItemScope = enum { normal, foreign };
pub fn parseItem(self: *Parser, scope: ItemScope) Allocator.Error!NodeIndex {
    if (self.depth >= max_depth) {
        _ = self.advance();
        return self.recordError();
    }
    self.depth += 1;
    defer self.depth -= 1;

    const attr_meta = try attrs.parseOuterAttrs(self);
    parseVisibility(self);

    if (scope == .foreign and self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "safe") and (self.peekAt(1) == .kw_fn or self.peekAt(1) == .kw_static)) _ = self.advance();
    if (blocks.startsPureFn(self)) _ = self.advance();
    // Item modifiers: `default`, `const`, `async`, `unsafe`, `auto`, `extern ("ABI")?`.
    if (self.peek() == .kw_default and self.peekAt(1) != .bang) {
        _ = self.advance();
    }
    if (self.peek() == .kw_const and switch (self.peekAt(1)) {
        .kw_fn, .kw_impl, .kw_trait, .kw_unsafe, .kw_extern => true,
        else => false,
    }) {
        _ = self.advance();
    }
    if (self.peek() == .kw_async and (self.peekAt(1) == .kw_fn or self.peekAt(1) == .kw_unsafe)) {
        _ = self.advance();
    }
    if (self.peek() == .kw_unsafe) {
        self.ast.summary.unsafe_count += 1;
        _ = self.advance();
    }
    if (self.peek() == .kw_auto and self.peekAt(1) == .kw_trait) {
        _ = self.advance();
    }
    if (self.peek() == .kw_extern) {
        self.ast.summary.extern_count += 1;
        const ext_tok = self.advance();
        if (self.peek() == .kw_crate) {
            const n = try parseExternCrate(self, ext_tok);
            try attrs.recordAttrs(self, attr_meta, n);
            return n;
        }
        // Optional ABI string literal (`extern "C"` or `extern r#"C"#`).
        if (self.peek() == .str_lit or self.peek() == .raw_str_lit) {
            _ = self.advance();
        }
        if (self.peek() == .l_brace) {
            const n = try parseForeignMod(self, ext_tok);
            try attrs.recordAttrs(self, attr_meta, n);
            return n;
        }
    }

    self.ast.summary.item_count += 1;

    if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "final") and self.peekAt(1) == .kw_fn) _ = self.advance();
    if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "macro") and self.peekAt(1).isIdentLike()) {
        const tok = self.advance();
        const name = self.advance();
        if (self.peek() == .l_paren) _ = self.skipBalanced(null);
        if (self.peek() != .l_brace) return self.recordError();
        const end = self.skipBalanced(null);
        self.ast.summary.macro_def_count += 1;
        const node = try self.addNode(if (attr_meta.builtin_macro) .item_builtin_macro else .item_macro_rules, tok, name, end);
        try attrs.recordAttrs(self, attr_meta, node);
        return node;
    }
    const item_node = switch (self.peek()) {
        .kw_fn => try item_rules.parseFnItem(self),
        .kw_struct => try item_rules.parseStructItem(self, .record),
        .kw_union => blk: {
            // Weak keyword: only a union item if followed by an identifier (not `!` or `(`).
            if (self.peekAt(1).isIdentLike()) {
                break :blk try item_rules.parseStructItem(self, .union_type);
            }
            break :blk try parseItemMacroCall(self);
        },
        .kw_enum => try item_rules.parseEnumItem(self),
        .kw_trait => try item_rules.parseTraitItem(self),
        .kw_impl => try item_rules.parseImplItem(self),
        .kw_type => try item_rules.parseTypeAliasItem(self),
        .kw_const, .kw_static => try item_rules.parseConstOrStaticItem(self),
        .kw_use => try parseUseItem(self),
        .kw_mod => try parseModItem(self),
        .kw_macro_rules => blk: {
            if (self.peekAt(1) == .bang) {
                break :blk try parseMacroRulesItem(self, attr_meta.builtin_macro);
            }
            break :blk try parseItemMacroCall(self);
        },
        else => try parseItemMacroCall(self),
    };
    try attrs.recordAttrs(self, attr_meta, item_node);
    return item_node;
}

fn parseExternCrate(self: *Parser, ext_tok: u32) Allocator.Error!NodeIndex {
    _ = self.advance(); // crate
    const name_tok = self.advance();
    if (self.eat(.kw_as)) {
        _ = self.advance();
    }
    _ = self.eat(.semi);
    self.ast.summary.item_count += 1;
    return self.addNode(.item_extern_crate, ext_tok, name_tok, self.pos);
}

fn parseForeignMod(self: *Parser, ext_tok: u32) Allocator.Error!NodeIndex {
    const span = try parseMembers(self, .foreign, &.{});
    self.ast.summary.item_count += 1;
    return self.addNode(.item_foreign_mod, ext_tok, span.start, span.end);
}

fn parseUseItem(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // use
    const start = self.pos;
    var brace_depth: u32 = 0;
    while (self.peek() != .eof) {
        const t = self.peek();
        if (t == .l_brace) {
            brace_depth += 1;
        } else if (t == .r_brace) {
            if (brace_depth == 0) break;
            brace_depth -= 1;
        } else if (t == .semi and brace_depth == 0) {
            _ = self.advance();
            break;
        }
        _ = self.advance();
    }
    return self.addNode(.item_use, tok, start, self.pos);
}

fn parseModItem(self: *Parser) Allocator.Error!NodeIndex {
    const tok = self.advance(); // mod
    const name_tok = if (self.peek().isIdentLike()) self.advance() else self.pos;
    if (self.eat(.semi)) {
        return self.addNode(.item_mod, tok, name_tok, null_node);
    }
    if (self.peek() == .l_brace) {
        const span = try parseMembers(self, .normal, &.{});
        return self.addNode(.item_mod, tok, span.start, span.end);
    }
    return self.recordError();
}

fn parseMacroRulesItem(self: *Parser, builtin_macro: bool) Allocator.Error!NodeIndex {
    const tok = self.advance(); // macro_rules
    _ = self.advance(); // !
    const name_tok = self.advance();
    const body_tag = self.peek();
    const body_end = self.skipBalanced(null);
    if (body_tag != .l_brace) {
        _ = self.eat(.semi);
    }
    self.ast.summary.macro_def_count += 1;
    return self.addNode(if (builtin_macro) .item_builtin_macro else .item_macro_rules, tok, name_tok, body_end);
}

fn parseItemMacroCall(self: *Parser) Allocator.Error!NodeIndex {
    const start_tok = self.pos;
    // Parse macro path: optional `::`, then `ident (:: ident)* !`.
    _ = self.eat(.colon_colon);
    if (!self.peek().isIdentLike() and self.peek() != .kw_self and self.peek() != .kw_super and self.peek() != .kw_crate) {
        const err = try self.recordError();
        _ = self.advance();
        return err;
    }
    _ = self.advance();
    while (self.peek() == .colon_colon) {
        _ = self.advance();
        if (self.peek().isIdentLike() or self.peek() == .kw_self or self.peek() == .kw_super or self.peek() == .kw_crate) {
            _ = self.advance();
        } else break;
    }
    if (self.eat(.bang)) {
        // Optional macro_rules-like ident before delimiter: `macro_name! ident { ... }`
        if (self.peek().isIdentLike()) {
            _ = self.advance();
        }
        const open = self.peek();
        const end_tok = self.skipBalanced(null);
        if (open != .l_brace) {
            _ = self.eat(.semi);
        }
        self.ast.summary.macro_call_count += 1;
        return self.addNode(.item_macro_call, start_tok, start_tok, end_tok);
    }
    return self.recordError();
}

/// Impl spans begin with trait and self types. Keep offsets across nested
/// productions since they may grow the same scratch buffer.
pub fn parseMembers(self: *Parser, scope: ItemScope, prefix: []const NodeIndex) Allocator.Error!Parser.Span {
    const start = self.scratch.items.len;
    defer self.scratch.shrinkRetainingCapacity(start);
    try self.scratch.appendSlice(self.gpa, prefix);
    if (self.eat(.l_brace)) {
        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            if (self.atInnerAttr()) {
                try self.scratch.append(self.gpa, try attrs.parseInnerAttr(self, .nested));
                continue;
            }
            if (self.eat(.semi)) continue;
            const member = try parseItem(self, scope);
            try self.scratch.append(self.gpa, member);
            if (self.pos == before) _ = self.advance();
        }
        _ = self.eat(.r_brace);
    } else {
        _ = self.eat(.semi);
    }
    return self.pushSpan(self.scratch.items[start..]);
}
