const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const lexer = @import("../lexer.zig");
const TokenTag = lexer.TokenTag;
const NodeIndex = @import("ast.zig").NodeIndex;
const NodeTag = @import("ast.zig").NodeTag;
const Ast = @import("ast.zig").Ast;

const Parser = @This();
// Nested productions retain offsets across growth and pop their own suffix.
scratch: std.ArrayListUnmanaged(NodeIndex) = .empty,
cfg_env: *const macro.CfgEnv = &.{},
gpa: Allocator,
src: []const u8,
tags: []const TokenTag,
starts: []const u32,
lens: []const u32,
pos: u32,
ast: *Ast,
deferred_bodies: ?*std.AutoHashMapUnmanaged(NodeIndex, u32) = null,
// Unconsumed suffix of the angle closer at pos - 1.
pending: ?TokenTag = null,
depth: u32 = 0,
function_name: u32 = @import("ast.zig").null_node,

pub const max_depth: u32 = 256;

pub inline fn peek(self: *const Parser) TokenTag {
    return self.peekAt(0);
}

pub inline fn peekAt(self: *const Parser, offset: u32) TokenTag {
    if (offset == 0) if (self.pending) |suffix| return suffix;
    const idx = self.pos + offset - @as(u32, @intFromBool(self.pending != null));
    if (idx >= self.tags.len) return .eof;
    return self.tags[idx];
}

pub inline fn tokSlice(self: *const Parser, tok: u32) []const u8 {
    const s = self.starts[tok];
    return self.src[s .. s + self.lens[tok]];
}

pub inline fn advance(self: *Parser) u32 {
    if (self.pending != null) {
        self.pending = null;
        return self.pos - 1;
    }
    const cur = self.pos;
    if (self.peek() != .eof) self.pos += 1;
    return cur;
}

pub inline fn eat(self: *Parser, tag: TokenTag) bool {
    if (self.peek() == tag) {
        _ = self.advance();
        return true;
    }
    return false;
}

pub inline fn addNode(self: *Parser, tag: NodeTag, main_tok: u32, lhs: u32, rhs: u32) Allocator.Error!NodeIndex {
    const idx: NodeIndex = @intCast(self.ast.nodes.len);
    try self.ast.nodes.append(self.gpa, .{
        .tag = tag,
        .main_tok = main_tok,
        .lhs = lhs,
        .rhs = rhs,
    });
    return idx;
}

pub const Span = struct { start: u32, end: u32 };

pub inline fn pushSpan(self: *Parser, slice: []const u32) Allocator.Error!Span {
    const start: u32 = @intCast(self.ast.extra_data.items.len);
    try self.ast.extra_data.appendSlice(self.gpa, slice);
    const end: u32 = @intCast(self.ast.extra_data.items.len);
    return .{ .start = start, .end = end };
}

pub fn recordError(self: *Parser) Allocator.Error!NodeIndex {
    self.ast.summary.error_count += 1;
    const tok = self.pos;
    return self.addNode(.error_node, tok, 0, 0);
}

pub inline fn atInnerAttr(self: *const Parser) bool {
    return self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket;
}

pub fn skipBalanced(self: *Parser, comptime expected: ?TokenTag) u32 {
    const open = self.peek();
    if (expected) |tag| if (open != tag) return self.pos;
    const close: TokenTag = switch (open) {
        .l_paren => .r_paren,
        .l_bracket => .r_bracket,
        .l_brace => .r_brace,
        else => return self.pos,
    };

    _ = self.advance();
    var depth: u32 = 1;
    // Consuming the opener cleared any pending angle suffix. Scan the
    // compact tags directly, stopping at EOF even in truncated streams.
    for (self.tags[self.pos..]) |tag| {
        if (tag == .eof) break;
        self.pos += 1;
        if (tag == open) depth += 1;
        if (tag == close) {
            depth -= 1;
            if (depth == 0) break;
        }
    }
    return self.pos;
}

pub fn atGt(self: *const Parser) bool {
    return switch (self.peek()) {
        .gt, .gt_eq, .shr, .shr_eq => true,
        else => false,
    };
}

pub fn eatGt(self: *Parser) bool {
    const suffix: ?TokenTag = switch (self.peek()) {
        .gt => null,
        .gt_eq => .eq,
        .shr => .gt,
        .shr_eq => .gt_eq,
        else => return false,
    };
    _ = self.advance();
    self.pending = suffix;
    return true;
}

pub fn skipAngleBalanced(self: *Parser) Allocator.Error!void {
    if (self.peek() != .lt and self.peek() != .shl) return;
    const double = self.peek() == .shl;
    _ = self.advance();
    var depth: u32 = if (double) 2 else 1;
    while (self.peek() != .eof and depth > 0) {
        switch (self.peek()) {
            .ident => {
                const prev = self.tags[self.pos - 1];
                if ((prev.isIdentLike() or prev == .kw_Self or prev == .r_bracket or prev == .r_paren or prev == .gt or prev == .shr) and std.mem.eql(u8, self.tokSlice(self.pos), "via")) {
                    try self.ast.via_tokens.put(self.gpa, self.pos, {});
                    if (!self.peekAt(1).isIdentLike()) _ = try self.recordError();
                }
                _ = self.advance();
            },
            .shl => {
                depth += 2;
                _ = self.advance();
            },
            .lt => {
                depth += 1;
                _ = self.advance();
            },
            .gt, .gt_eq, .shr, .shr_eq => {
                _ = self.eatGt();
                depth -= 1;
            },
            .l_paren, .l_bracket, .l_brace => {
                _ = self.skipBalanced(null);
            },
            else => {
                _ = self.advance();
            },
        }
    }
}

/// Recover a stalled production without consuming the enclosing delimiter.
pub inline fn listSeparator(self: *Parser, before: u32, comptime close: TokenTag) bool {
    if (self.eat(.comma)) return true;
    if (self.pos == before and self.peek() != close) _ = self.advance();
    return false;
}

/// The opener has been consumed. A comma distinguishes (p,) from (p).
pub fn commaList(self: *Parser, comptime close: TokenTag, nodes: *std.ArrayListUnmanaged(NodeIndex), comptime parseElement: fn (*Parser) Allocator.Error!NodeIndex) Allocator.Error!bool {
    var separated = false;
    while (self.peek() != close and self.peek() != .eof) {
        const before = self.pos;
        try nodes.append(self.gpa, try parseElement(self));
        if (self.listSeparator(before, close)) separated = true;
    }
    _ = self.eat(close);
    return separated;
}
