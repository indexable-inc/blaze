const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const lexer = @import("../lexer.zig");
const TokenList = lexer.TokenList;
const Parser = @import("cursor.zig");
pub const NodeIndex = @import("ast.zig").NodeIndex;
pub const null_node = @import("ast.zig").null_node;
pub const NodeTag = @import("ast.zig").NodeTag;
pub const AstNode = @import("ast.zig").AstNode;
pub const bytes_per_node = @import("ast.zig").bytes_per_node;
pub const AstSummary = @import("ast.zig").AstSummary;
pub const DeriveFlags = @import("ast.zig").DeriveFlags;
pub const Repr = @import("ast.zig").Repr;
pub const Ast = @import("ast.zig").Ast;
const decls = @import("declarations.zig");
const exprs = @import("expressions.zig");
const lists = @import("elements.zig");
const pats = @import("patterns.zig");
const type_rules = @import("types.zig");

pub fn parse(gpa: Allocator, src: []const u8, tokens: *const TokenList) Allocator.Error!Ast {
    return parseWithCfg(gpa, src, tokens, &.{});
}

pub fn parseWithCfg(gpa: Allocator, src: []const u8, tokens: *const TokenList, cfg_env: *const macro.CfgEnv) Allocator.Error!Ast {
    return parseItems(gpa, src, tokens, cfg_env, null);
}

pub fn parseItems(gpa: Allocator, src: []const u8, tokens: *const TokenList, cfg_env: *const macro.CfgEnv, deferred_bodies: ?*std.AutoHashMapUnmanaged(NodeIndex, u32)) Allocator.Error!Ast {
    var ast = Ast{};
    errdefer ast.deinit(gpa);

    const tok_count = tokens.len;
    // Dense literal tables use one node per two tokens. Leave room for
    // surrounding expressions so the final items do not copy all four columns.
    const reserve = tok_count / 2 + tok_count / 64 + 16;
    try ast.nodes.setCapacity(gpa, reserve);
    try ast.extra_data.ensureTotalCapacityPrecise(gpa, reserve);

    // Reserve node 0 as `.root`.
    try ast.nodes.append(gpa, .{
        .tag = .root,
        .main_tok = 0,
        .lhs = 0,
        .rhs = 0,
    });

    var p = Parser{
        .cfg_env = cfg_env,
        .gpa = gpa,
        .src = src,
        .tags = tokens.items(.tag),
        .starts = tokens.items(.start),
        .lens = tokens.items(.len),
        .pos = 0,
        .deferred_bodies = deferred_bodies,
        .ast = &ast,
    };
    defer p.scratch.deinit(gpa);

    try decls.parseFile(&p);
    if (deferred_bodies != null or ast.summary.macro_call_count != 0) try ast.retainCfg(gpa, cfg_env);
    return ast;
}

/// The shared outline stays immutable even when different workers
/// instantiate methods from the same impl concurrently.
pub fn parseBody(gpa: Allocator, src: []const u8, tokens: *const TokenList, opening: u32, function_name: u32, ast: *Ast) !NodeIndex {
    try ast.nodes.append(gpa, .{ .tag = .root, .main_tok = 0, .lhs = 0, .rhs = 0 });
    var p = Parser{ .gpa = gpa, .src = src, .tags = tokens.items(.tag), .starts = tokens.items(.start), .lens = tokens.items(.len), .pos = opening, .function_name = function_name, .cfg_env = &ast.cfg_env, .ast = ast };
    defer p.scratch.deinit(gpa);
    const block = try @import("blocks.zig").parseBlock(&p);
    if (ast.summary.error_count != 0) return error.InvalidLibraryBody;
    return block;
}

pub const ParsedMacroArgs = struct {
    ast: Ast,
    args: std.ArrayListUnmanaged(NodeIndex) = .empty,
    is_repeat: bool = false,

    pub fn deinit(self: *ParsedMacroArgs, gpa: Allocator) void {
        self.args.deinit(gpa);
        self.ast.deinit(gpa);
    }
};

/// Parse a half-open token range. Keep the prefix so all token IDs remain absolute.
pub fn parseExprsFromTokens(gpa: Allocator, src: []const u8, tokens: *const TokenList, start_tok: u32, end_tok: u32, cfg_env: *const macro.CfgEnv) Allocator.Error!ParsedMacroArgs {
    var out = ParsedMacroArgs{ .ast = .{} };
    errdefer out.deinit(gpa);
    var p = Parser{
        .gpa = gpa,
        .src = src,
        .tags = tokens.items(.tag)[0..end_tok],
        .starts = tokens.items(.start),
        .lens = tokens.items(.len),
        .pos = start_tok,
        .ast = &out.ast,
        .cfg_env = cfg_env,
    };
    defer p.scratch.deinit(gpa);
    out.ast.cfg_env = cfg_env.*;
    _ = try p.addNode(.root, start_tok, 0, 0);
    while (p.peek() != .eof) {
        try lists.parseListElement(&p, &out.args);
        if (p.peek() == .eof) break;
        if (!out.is_repeat and p.eat(.comma)) continue;
        if (out.args.items.len == 1 and p.eat(.semi) and p.peek() != .eof) {
            out.is_repeat = true;
            continue;
        }
        _ = try p.recordError();
        break;
    }
    const span = try p.pushSpan(out.args.items);
    out.ast.nodes.items(.lhs)[0] = span.start;
    out.ast.nodes.items(.rhs)[0] = span.end;
    return out;
}

pub const ParsedMatchesMacro = struct {
    ast: Ast,
    expr: NodeIndex = null_node,
    pat: NodeIndex = null_node,
    guard: NodeIndex = null_node,

    pub fn deinit(self: *ParsedMatchesMacro, gpa: Allocator) void {
        self.ast.deinit(gpa);
    }
};

/// Parse `matches!(expr, pat [if guard] [,])` from a half-open token range.
pub fn parseMatchesFromTokens(gpa: Allocator, src: []const u8, tokens: *const TokenList, start_tok: u32, end_tok: u32, cfg_env: *const macro.CfgEnv, assertion: bool) Allocator.Error!ParsedMatchesMacro {
    var out = ParsedMatchesMacro{ .ast = .{} };
    errdefer out.deinit(gpa);
    var p = Parser{
        .gpa = gpa,
        .src = src,
        .tags = tokens.items(.tag)[0..end_tok],
        .starts = tokens.items(.start),
        .lens = tokens.items(.len),
        .pos = start_tok,
        .ast = &out.ast,
        .cfg_env = cfg_env,
    };
    defer p.scratch.deinit(gpa);
    out.ast.cfg_env = cfg_env.*;
    _ = try p.addNode(.root, start_tok, 0, 0);
    out.expr = try exprs.parseExpr(&p, true);
    if (!p.eat(.comma)) {
        _ = try p.recordError();
        return out;
    }
    out.pat = try pats.parsePattern(&p);
    if (p.eat(.kw_if)) {
        out.guard = try exprs.parseExpr(&p, true);
    }
    if (p.eat(.comma) and assertion) {
        // assert_matches accepts the same optional formatting arguments as assert.
        while (p.peek() != .eof) {
            _ = try exprs.parseExpr(&p, true);
            if (!p.eat(.comma)) break;
        }
    }
    if (p.peek() != .eof) _ = try p.recordError();
    return out;
}

pub const ParsedPrecondition = struct {
    const Binding = struct { name_tok: u32, ty: NodeIndex, arg: NodeIndex };
    ast: Ast = .{},
    bindings: std.ArrayListUnmanaged(Binding) = .empty,
    condition: NodeIndex = null_node,

    pub fn deinit(self: *ParsedPrecondition, gpa: Allocator) void {
        self.bindings.deinit(gpa);
        self.ast.deinit(gpa);
    }
};

/// Parse the typed arguments of core's assert_unsafe_precondition. Each
/// initializer is a caller expression, before any of the bindings are visible.
pub fn parsePrecondition(gpa: Allocator, src: []const u8, tokens: *const TokenList, start_tok: u32, end_tok: u32, cfg_env: *const macro.CfgEnv) Allocator.Error!ParsedPrecondition {
    var out: ParsedPrecondition = .{};
    errdefer out.deinit(gpa);
    var p = Parser{
        .gpa = gpa,
        .src = src,
        .tags = tokens.items(.tag)[0..end_tok],
        .starts = tokens.items(.start),
        .lens = tokens.items(.len),
        .pos = start_tok,
        .ast = &out.ast,
        .cfg_env = cfg_env,
    };
    defer p.scratch.deinit(gpa);
    out.ast.cfg_env = cfg_env.*;
    _ = try p.addNode(.root, start_tok, 0, 0);
    parse: {
        if (!p.eat(.ident) or !p.eat(.comma)) break :parse;
        _ = try exprs.parseExpr(&p, true);
        if (!p.eat(.comma) or !p.eat(.l_paren)) break :parse;
        while (p.peek() != .r_paren) {
            const name_tok = p.pos;
            if (!(p.eat(.ident) or p.eat(.raw_ident)) or !p.eat(.colon)) break :parse;
            const ty = try type_rules.parseType(&p);
            if (!p.eat(.eq)) break :parse;
            try out.bindings.append(gpa, .{ .name_tok = name_tok, .ty = ty, .arg = try exprs.parseExpr(&p, true) });
            if (!p.eat(.comma)) break;
        }
        if (!p.eat(.r_paren) or !p.eat(.fat_arrow)) break :parse;
        out.condition = try exprs.parseExpr(&p, true);
        _ = p.eat(.comma);
        if (p.peek() == .eof) return out;
    }
    _ = try p.recordError();
    return out;
}
