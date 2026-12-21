//! Flat-SoA RPO Rust AST (`std.MultiArrayList(AstNode)`).
//!
//! Memory layout (mirrors Zig's `std.zig.Ast` L1-resident SoA architecture):
//! - Every AST node is stored in `std.MultiArrayList(AstNode)`:
//!   `tag: NodeTag (1B)`, `main_tok: u32 (4B)`, `lhs: u32 (4B)`, `rhs: u32 (4B)`
//!   -> **13 bytes/node** across 4 contiguous flat arrays, zero heap pointers,
//!   zero pointer chasing!
//! - Variable-length child lists live in flat `extra_data: std.ArrayListUnmanaged(u32)`
//!   addressed by `(start, end)` indices stored in `(lhs, rhs)`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("macro.zig");
const lexer = @import("lexer.zig");
const TokenTag = lexer.TokenTag;
const TokenList = lexer.TokenList;

pub const NodeIndex = u32;
pub const null_node: NodeIndex = std.math.maxInt(u32);

pub const NodeTag = enum(u8) {
    root = 0,
    error_node,

    // Attributes & visibility
    inner_attr,
    outer_attr,
    visibility,

    // Top-level & module items
    item_use,
    item_mod,
    item_extern_crate,
    item_foreign_mod,
    item_fn,
    item_struct,
    item_union,
    item_enum,
    item_trait,
    item_impl,
    item_type_alias,
    item_const,
    item_static,
    item_macro_rules,
    item_builtin_macro,
    item_macro_call,

    // Sub-item components
    field_decl,
    enum_variant,
    fn_param,
    generic_params,
    where_clause,

    // Statements
    stmt_let,
    stmt_expr,
    stmt_expr_semi,
    stmt_item,

    // Expressions
    expr_block,
    expr_unsafe_block,
    expr_async_block,
    expr_const_block,
    expr_try_block,
    expr_literal,
    expr_path,
    expr_unary,
    expr_binary,
    expr_assign,
    expr_cast,
    expr_range,
    expr_call,
    expr_method_call,
    expr_field,
    expr_index,
    expr_try,
    expr_await,
    expr_if,
    expr_match,
    expr_match_arm,
    expr_while,
    expr_for,
    expr_loop,
    expr_break,
    expr_continue,
    expr_return,
    expr_closure,
    expr_tuple,
    expr_array,
    expr_array_repeat,
    expr_struct_lit,
    expr_struct_field,
    expr_paren,
    expr_macro_call,
    expr_let_cond,

    // Patterns
    pat_wild,
    pat_ident,
    pat_lit,
    pat_path,
    pat_range,
    pat_ref,
    pat_tuple,
    pat_slice,
    pat_struct,
    pat_tuple_struct,
    pat_or,
    pat_rest,
    pat_field,
    pat_macro,

    // Types
    ty_path,
    ty_ref,
    ty_ptr,
    ty_slice,
    ty_array,
    ty_tuple,
    ty_never,
    ty_infer,
    ty_impl_trait,
    ty_dyn_trait,
    ty_fn_ptr,
    ty_paren,
    ty_macro,
};

comptime {
    if (@sizeOf(NodeTag) != 1) @compileError("NodeTag must be 1 byte");
}

pub const AstNode = struct {
    tag: NodeTag,
    main_tok: u32,
    lhs: u32,
    rhs: u32,
};

/// Exact SoA byte footprint per AST node across the 4 parallel arrays (1 + 4 + 4 + 4 = 13 bytes).
pub const bytes_per_node: usize = @sizeOf(NodeTag) + @sizeOf(u32) + @sizeOf(u32) + @sizeOf(u32);

comptime {
    if (bytes_per_node != 13) @compileError("SoA AstNode must be 13 bytes/node");
}

pub const AstSummary = struct {
    has_no_std: bool = false,
    has_no_core: bool = false,
    unsafe_count: u32 = 0,
    extern_count: u32 = 0,
    item_count: u32 = 0,
    fn_count: u32 = 0,
    struct_count: u32 = 0,
    enum_count: u32 = 0,
    trait_count: u32 = 0,
    impl_count: u32 = 0,
    macro_def_count: u32 = 0,
    macro_call_count: u32 = 0,
    error_count: u32 = 0,
};

pub const DeriveFlags = packed struct(u8) {
    clone: bool = false,
    copy: bool = false,
    partial_eq: bool = false,
    eq: bool = false,
    debug: bool = false,
    default: bool = false,
    hash: bool = false,
    _pad: u1 = 0,

    pub fn any(self: DeriveFlags) bool {
        return @as(u8, @bitCast(self)) != 0;
    }
};

pub const Repr = struct {
    const Integer = enum { u8, u16, u32, u64, usize, i8, i16, i32, i64, isize };

    is_c: bool = false,
    min_align: u32 = 1,
    integer: ?Integer = null,
};

pub const Ast = struct {
    nodes: std.MultiArrayList(AstNode) = .{},
    extra_data: std.ArrayListUnmanaged(u32) = .empty,
    summary: AstSummary = .{},
    // Temporary macro ASTs borrow the file AST's snapshot.
    cfg_env: macro.CfgEnv = .{},
    cfg_storage: ?std.heap.ArenaAllocator = null,

    /// Active link_name string token, after cfg_attr evaluation.
    link_names: std.AutoHashMapUnmanaged(NodeIndex, u32) = .empty,
    /// Borrowed from source during module discovery. The store persists resolved edges.
    module_paths: std.AutoHashMapUnmanaged(NodeIndex, []const u8) = .empty,
    /// Nodes excluded by a predicate other than exact #[cfg(test)].
    negative_impls: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    cfg_disabled_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    /// Items annotated with #[cfg(test)].
    cfg_test_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    ignore_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    should_panic_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    test_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    /// Items annotated with `#[derive(...)]`.
    derive_flags: std.AutoHashMapUnmanaged(NodeIndex, DeriveFlags) = .empty,
    /// Match arm guards (`expr_match_arm` -> guard expr node).
    match_arm_guards: std.AutoHashMapUnmanaged(NodeIndex, NodeIndex) = .empty,
    /// Method call turbofish token spans (`expr_method_call` -> `{ open_lt + 1, close_gt }`).
    method_turbofish: std.AutoHashMapUnmanaged(NodeIndex, [2]u32) = .empty,
    /// Struct-like enum variant field name tokens (`enum_variant` -> `{ extra_start, count }`).
    enum_variant_field_names: std.AutoHashMapUnmanaged(NodeIndex, [2]u32) = .empty,
    /// Enum variants annotated with `#[default]`.
    default_nodes: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    /// Only semicolon structs introduce a value without a call or braces.
    unit_structs: std.AutoHashMapUnmanaged(NodeIndex, void) = .empty,
    /// Representation constraints from outer attributes.
    reprs: std.AutoHashMapUnmanaged(NodeIndex, Repr) = .empty,

    fn retainCfg(self: *Ast, gpa: Allocator, env: *const macro.CfgEnv) Allocator.Error!void {
        self.cfg_storage = std.heap.ArenaAllocator.init(gpa);
        const alloc = self.cfg_storage.?.allocator();
        const defaults = macro.CfgEnv{};
        inline for (@typeInfo(macro.CfgEnv).@"struct".field_names) |field| {
            const value = @field(env.*, field);
            @field(self.cfg_env, field) = switch (@TypeOf(value)) {
                bool => value,
                []const u8 => if (std.mem.eql(u8, value, @field(defaults, field)))
                    @field(defaults, field)
                else
                    try alloc.dupe(u8, value),
                ?[]const u8 => if (value) |v| try alloc.dupe(u8, v) else null,
                []const []const u8 => blk: {
                    const features = try alloc.alloc([]const u8, value.len);
                    for (features, value) |*dst, src| dst.* = try alloc.dupe(u8, src);
                    break :blk features;
                },
                else => @compileError("unhandled CfgEnv field"),
            };
        }
    }

    pub fn deinit(self: *Ast, gpa: Allocator) void {
        if (self.cfg_storage) |*storage| storage.deinit();
        self.nodes.deinit(gpa);
        self.extra_data.deinit(gpa);
        self.link_names.deinit(gpa);
        self.module_paths.deinit(gpa);
        self.negative_impls.deinit(gpa);
        self.cfg_disabled_nodes.deinit(gpa);
        self.cfg_test_nodes.deinit(gpa);
        self.ignore_nodes.deinit(gpa);
        self.should_panic_nodes.deinit(gpa);
        self.test_nodes.deinit(gpa);
        self.derive_flags.deinit(gpa);
        self.match_arm_guards.deinit(gpa);
        self.method_turbofish.deinit(gpa);
        self.enum_variant_field_names.deinit(gpa);
        self.default_nodes.deinit(gpa);
        self.unit_structs.deinit(gpa);
        self.reprs.deinit(gpa);
        self.* = .{};
    }

    pub fn nodeCount(self: *const Ast) usize {
        return self.nodes.len;
    }

    pub fn rootItems(self: *const Ast) []const NodeIndex {
        if (self.nodes.len == 0) return &.{};
        const lhs = self.nodes.items(.lhs)[0];
        const rhs = self.nodes.items(.rhs)[0];
        return self.extra_data.items[lhs..rhs];
    }

    pub const FnInfo = struct {
        name_tok: u32,
        ret_ty: NodeIndex,
        params: []const NodeIndex,
        body: NodeIndex,
    };

    pub fn fnInfo(self: *const Ast, node: NodeIndex) FnInfo {
        const extra_start = self.nodes.items(.lhs)[node];
        const body = self.nodes.items(.rhs)[node];
        const name_tok = self.extra_data.items[extra_start];
        const ret_ty = self.extra_data.items[extra_start + 1];
        const param_count = self.extra_data.items[extra_start + 2];
        const p_start = extra_start + 3;
        return .{
            .name_tok = name_tok,
            .ret_ty = ret_ty,
            .params = self.extra_data.items[p_start .. p_start + param_count],
            .body = body,
        };
    }

    pub fn callArgs(self: *const Ast, node: NodeIndex) []const NodeIndex {
        const extra_start = self.nodes.items(.rhs)[node];
        const arg_count = self.extra_data.items[extra_start];
        return self.extra_data.items[extra_start + 1 .. extra_start + 1 + arg_count];
    }

    pub fn methodCallArgs(self: *const Ast, node: NodeIndex) []const NodeIndex {
        const extra_start = self.nodes.items(.rhs)[node];
        const arg_count = self.extra_data.items[extra_start];
        return self.extra_data.items[extra_start + 1 .. extra_start + 1 + arg_count];
    }

    pub fn isNegativeImpl(self: *const Ast, node: NodeIndex) bool {
        return self.negative_impls.contains(node);
    }

    pub const ImplInfo = struct {
        is_negative: bool = false,
        negated_trait_ty: NodeIndex = null_node,
        trait_ty: NodeIndex,
        self_ty: NodeIndex,
        members: []const NodeIndex,
    };

    pub fn implInfo(self: *const Ast, node: NodeIndex) ImplInfo {
        const start = self.nodes.items(.lhs)[node];
        const end = self.nodes.items(.rhs)[node];
        const slice = self.extra_data.items[start..end];
        if (slice.len < 2) {
            return .{ .trait_ty = null_node, .self_ty = null_node, .members = &.{} };
        }
        const negative = self.isNegativeImpl(node);
        return .{
            .is_negative = negative,
            .negated_trait_ty = if (negative) slice[0] else null_node,
            .trait_ty = if (negative) null_node else slice[0],
            .self_ty = slice[1],
            .members = slice[2..],
        };
    }

    pub const LetInfo = struct {
        pat: NodeIndex,
        ty: NodeIndex,
        init_expr: NodeIndex,
        else_block: NodeIndex,
    };

    pub fn letInfo(self: *const Ast, node: NodeIndex) LetInfo {
        const extra_start = self.nodes.items(.lhs)[node];
        const init_expr = self.nodes.items(.rhs)[node];
        return .{
            .pat = self.extra_data.items[extra_start],
            .ty = self.extra_data.items[extra_start + 1],
            .init_expr = init_expr,
            .else_block = self.extra_data.items[extra_start + 2],
        };
    }

    pub fn enumVariantPayloads(self: *const Ast, variant_node: NodeIndex) []const NodeIndex {
        const extra_start = self.nodes.items(.lhs)[variant_node];
        if (extra_start == null_node) return &.{};
        const count = self.extra_data.items[extra_start];
        return self.extra_data.items[extra_start + 1 .. extra_start + 1 + count];
    }

    pub fn enumVariantFieldNames(self: *const Ast, variant_node: NodeIndex) ?[]const u32 {
        const span = self.enum_variant_field_names.get(variant_node) orelse return null;
        return self.extra_data.items[span[0] .. span[0] + span[1]];
    }

    pub const ClosureInfo = struct {
        ret_ty: NodeIndex,
        param_count: u32,
        /// Interleaved pairs `[pat0, ty0, pat1, ty1, ...]`.
        param_pairs: []const NodeIndex,
        body: NodeIndex,
    };

    pub fn closureInfo(self: *const Ast, node: NodeIndex) ClosureInfo {
        const extra_start = self.nodes.items(.lhs)[node];
        const body = self.nodes.items(.rhs)[node];
        const ret_ty = self.extra_data.items[extra_start];
        const param_count = self.extra_data.items[extra_start + 1];
        const p_start = extra_start + 2;
        return .{
            .ret_ty = ret_ty,
            .param_count = param_count,
            .param_pairs = self.extra_data.items[p_start .. p_start + param_count * 2],
            .body = body,
        };
    }
};

pub fn parse(gpa: Allocator, src: []const u8, tokens: *const TokenList) Allocator.Error!Ast {
    return parseWithCfg(gpa, src, tokens, &.{});
}

pub fn parseWithCfg(gpa: Allocator, src: []const u8, tokens: *const TokenList, cfg_env: *const macro.CfgEnv) Allocator.Error!Ast {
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
        .ast = &ast,
    };
    defer p.scratch.deinit(gpa);

    try p.parseFile();
    if (ast.summary.macro_call_count != 0) try ast.retainCfg(gpa, cfg_env);
    return ast;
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
        try p.parseListElement(&out.args);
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
    out.expr = try p.parseExpr(true);
    if (!p.eat(.comma)) {
        _ = try p.recordError();
        return out;
    }
    out.pat = try p.parsePattern();
    if (p.eat(.kw_if)) {
        out.guard = try p.parseExpr(true);
    }
    if (p.eat(.comma) and assertion) {
        // assert_matches accepts the same optional formatting arguments as assert.
        while (p.peek() != .eof) {
            _ = try p.parseExpr(true);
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
        _ = try p.parseExpr(true);
        if (!p.eat(.comma) or !p.eat(.l_paren)) break :parse;
        while (p.peek() != .r_paren) {
            const name_tok = p.pos;
            if (!(p.eat(.ident) or p.eat(.raw_ident)) or !p.eat(.colon)) break :parse;
            const ty = try p.parseType();
            if (!p.eat(.eq)) break :parse;
            try out.bindings.append(gpa, .{ .name_tok = name_tok, .ty = ty, .arg = try p.parseExpr(true) });
            if (!p.eat(.comma)) break;
        }
        if (!p.eat(.r_paren) or !p.eat(.fat_arrow)) break :parse;
        out.condition = try p.parseExpr(true);
        _ = p.eat(.comma);
        if (p.peek() == .eof) return out;
    }
    _ = try p.recordError();
    return out;
}

const Parser = struct {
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
    // Unconsumed suffix of the angle closer at pos - 1.
    pending: ?TokenTag = null,
    depth: u32 = 0,

    const max_depth: u32 = 256;

    inline fn peek(self: *const Parser) TokenTag {
        return self.peekAt(0);
    }

    inline fn peekAt(self: *const Parser, offset: u32) TokenTag {
        if (offset == 0) if (self.pending) |suffix| return suffix;
        const idx = self.pos + offset - @as(u32, @intFromBool(self.pending != null));
        if (idx >= self.tags.len) return .eof;
        return self.tags[idx];
    }

    inline fn tokSlice(self: *const Parser, tok: u32) []const u8 {
        const s = self.starts[tok];
        return self.src[s .. s + self.lens[tok]];
    }

    inline fn advance(self: *Parser) u32 {
        if (self.pending != null) {
            self.pending = null;
            return self.pos - 1;
        }
        const cur = self.pos;
        if (self.peek() != .eof) self.pos += 1;
        return cur;
    }

    inline fn eat(self: *Parser, tag: TokenTag) bool {
        if (self.peek() == tag) {
            _ = self.advance();
            return true;
        }
        return false;
    }

    inline fn addNode(self: *Parser, tag: NodeTag, main_tok: u32, lhs: u32, rhs: u32) Allocator.Error!NodeIndex {
        const idx: NodeIndex = @intCast(self.ast.nodes.len);
        try self.ast.nodes.append(self.gpa, .{
            .tag = tag,
            .main_tok = main_tok,
            .lhs = lhs,
            .rhs = rhs,
        });
        return idx;
    }

    inline fn pushSpan(self: *Parser, slice: []const u32) Allocator.Error!struct { start: u32, end: u32 } {
        const start: u32 = @intCast(self.ast.extra_data.items.len);
        try self.ast.extra_data.appendSlice(self.gpa, slice);
        const end: u32 = @intCast(self.ast.extra_data.items.len);
        return .{ .start = start, .end = end };
    }

    fn recordError(self: *Parser) Allocator.Error!NodeIndex {
        self.ast.summary.error_count += 1;
        const tok = self.pos;
        return self.addNode(.error_node, tok, 0, 0);
    }

    fn parseFile(self: *Parser) Allocator.Error!void {
        var items: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer items.deinit(self.gpa);

        // Parse leading inner attributes `#![...]`.
        while (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
            const attr = try self.parseInnerAttr(true);
            try items.append(self.gpa, attr);
        }

        while (self.peek() != .eof) {
            const before = self.pos;
            if (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                const attr = try self.parseInnerAttr(false);
                try items.append(self.gpa, attr);
                continue;
            }
            if (self.eat(.semi)) continue;
            const item = try self.parseItem();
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

    fn parseInnerAttr(self: *Parser, file_scope: bool) Allocator.Error!NodeIndex {
        const start_tok = self.advance(); // #
        _ = self.advance(); // !
        const lbr = self.pos;
        if (self.peek() == .l_bracket) {
            const end_tok = self.skipBalanced(.l_bracket, .r_bracket);
            if (end_tok > lbr + 1 and self.tags[end_tok - 1] == .r_bracket) {
                var meta: AttrMeta = .{};
                self.applyAttr(&meta, lbr + 1, end_tok - 1, 0);
                if (meta.no_std) self.ast.summary.has_no_std = true;
                if (meta.no_core) self.ast.summary.has_no_core = true;
                if (file_scope and (meta.is_cfg_disabled or (meta.is_cfg_test and !self.cfg_env.is_test))) try self.ast.cfg_disabled_nodes.put(self.gpa, 0, {});
            }
            return self.addNode(.inner_attr, start_tok, lbr, end_tok);
        }
        return self.recordError();
    }

    const AttrMeta = struct {
        no_std: bool = false,
        no_core: bool = false,
        builtin_macro: bool = false,
        count: u32 = 0,
        link_name: ?u32 = null,
        module_path: ?[]const u8 = null,
        is_cfg_disabled: bool = false,
        is_cfg_test: bool = false,
        is_ignore: bool = false,
        is_should_panic: bool = false,
        is_test: bool = false,
        is_default: bool = false,
        repr: Repr = .{},
        derives: DeriveFlags = .{},
    };

    fn recordAttrs(self: *Parser, meta: AttrMeta, node: NodeIndex) Allocator.Error!void {
        if (meta.link_name) |tok| try self.ast.link_names.put(self.gpa, node, tok);
        if (meta.module_path) |path| {
            if (node != null_node and self.ast.nodes.items(.tag)[node] == .item_mod)
                try self.ast.module_paths.put(self.gpa, node, path);
        }
        if (meta.is_cfg_disabled) try self.ast.cfg_disabled_nodes.put(self.gpa, node, {});
        if (meta.is_cfg_test) try self.ast.cfg_test_nodes.put(self.gpa, node, {});
        if (meta.is_test) try self.ast.test_nodes.put(self.gpa, node, {});
        if (meta.is_should_panic) try self.ast.should_panic_nodes.put(self.gpa, node, {});
        if (meta.is_ignore) try self.ast.ignore_nodes.put(self.gpa, node, {});
        if (meta.is_default) try self.ast.default_nodes.put(self.gpa, node, {});
        if (meta.repr.is_c or meta.repr.min_align > 1 or meta.repr.integer != null) try self.ast.reprs.put(self.gpa, node, meta.repr);
        if (meta.derives.any()) try self.ast.derive_flags.put(self.gpa, node, meta.derives);
    }

    fn applyAttr(self: *Parser, meta: *AttrMeta, start: u32, end_tok: u32, depth: u32) void {
        if (depth >= max_depth) {
            self.ast.summary.error_count += 1;
            meta.is_cfg_disabled = true;
            return;
        }
        // Walk only the attribute path, never nested predicates or arguments.
        var last = start;
        if (last < end_tok and self.tags[last] == .colon_colon) last += 1;
        while (last + 2 < end_tok and self.tags[last].isIdentLike() and self.tags[last + 1] == .colon_colon) last += 2;
        if (last + 1 == end_tok and self.tags[last] == .ident and
            std.mem.eql(u8, self.tokSlice(last), "test"))
        {
            meta.is_test = true;
        }
        if (start < end_tok and self.tags[start].isIdentLike()) {
            const attr_name = self.tokSlice(start);
            if (std.mem.eql(u8, attr_name, "rustc_builtin_macro")) meta.builtin_macro = true;
            if (start + 1 == end_tok and std.mem.eql(u8, attr_name, "no_std")) {
                meta.no_std = true;
            } else if (start + 1 == end_tok and std.mem.eql(u8, attr_name, "no_core")) {
                meta.no_core = true;
            } else if (std.mem.eql(u8, attr_name, "should_panic")) {
                meta.is_should_panic = true;
            } else if (std.mem.eql(u8, attr_name, "ignore")) {
                meta.is_ignore = true;
            } else if (std.mem.eql(u8, attr_name, "link_name") and start + 3 == end_tok and self.tags[start + 1] == .eq and
                (self.tags[start + 2] == .str_lit or self.tags[start + 2] == .raw_str_lit))
            {
                meta.link_name = start + 2;
            } else if (std.mem.eql(u8, attr_name, "path") and start + 3 == end_tok and self.tags[start + 1] == .eq and
                (self.tags[start + 2] == .str_lit or self.tags[start + 2] == .raw_str_lit))
            {
                if (meta.module_path == null) meta.module_path = macro.unquoteStr(self.tokSlice(start + 2));
            } else if (std.mem.eql(u8, attr_name, "cfg") or std.mem.eql(u8, attr_name, "cfg_attr")) {
                if (start + 3 > end_tok or self.tags[start + 1] != .l_paren or self.tags[end_tok - 1] != .r_paren) return;
                const first = start + 2;
                const limit = end_tok - 1;
                if (std.mem.eql(u8, attr_name, "cfg")) {
                    if (first + 1 == limit and self.tags[first] == .ident and std.mem.eql(u8, self.tokSlice(first), "test")) {
                        meta.is_cfg_test = true;
                    } else if (!macro.evalCfgTokens(self.cfg_env, self.src, self.tags, self.starts, self.lens, first, limit)) {
                        meta.is_cfg_disabled = true;
                    }
                    return;
                }

                // Split only at top-level commas. Inactive payloads have no effects.
                var part = first;
                var nesting: u32 = 0;
                var i = first;
                while (i <= limit) : (i += 1) {
                    if (i == limit or (nesting == 0 and self.tags[i] == .comma)) {
                        if (part == first) {
                            if (!macro.evalCfgTokens(self.cfg_env, self.src, self.tags, self.starts, self.lens, first, i)) return;
                        } else if (part < i) {
                            self.applyAttr(meta, part, i, depth + 1);
                        }
                        part = i + 1;
                    } else switch (self.tags[i]) {
                        .l_paren, .l_bracket, .l_brace => nesting += 1,
                        .r_paren, .r_bracket, .r_brace => nesting -|= 1,
                        else => {},
                    }
                }
            } else if (std.mem.eql(u8, attr_name, "default")) {
                meta.is_default = true;
            } else if (std.mem.eql(u8, attr_name, "repr")) {
                var k = start + 1;
                while (k < end_tok) : (k += 1) {
                    if (self.tags[k] == .ident and std.mem.eql(u8, self.tokSlice(k), "C")) {
                        meta.repr.is_c = true;
                    } else if (k + 3 < end_tok and std.mem.eql(u8, self.tokSlice(k), "align") and
                        self.tags[k + 1] == .l_paren and self.tags[k + 3] == .r_paren)
                    {
                        const n = std.fmt.parseInt(u32, self.tokSlice(k + 2), 0) catch 0;
                        if (n == 0 or n > (1 << 29) or !std.math.isPowerOfTwo(n)) {
                            self.ast.summary.error_count += 1;
                        } else {
                            meta.repr.min_align = @max(meta.repr.min_align, n);
                        }
                        k += 3;
                    } else if (self.tags[k] == .ident) {
                        if (std.meta.stringToEnum(Repr.Integer, self.tokSlice(k))) |integer| meta.repr.integer = integer;
                    }
                }
            } else if (std.mem.eql(u8, attr_name, "derive")) {
                var k = start + 1;
                while (k < end_tok) : (k += 1) {
                    if (self.tags[k] == .ident) {
                        const dn = self.tokSlice(k);
                        if (std.mem.eql(u8, dn, "Clone")) meta.derives.clone = true else if (std.mem.eql(u8, dn, "Copy")) meta.derives.copy = true else if (std.mem.eql(u8, dn, "PartialEq")) meta.derives.partial_eq = true else if (std.mem.eql(u8, dn, "Eq")) meta.derives.eq = true else if (std.mem.eql(u8, dn, "Debug")) meta.derives.debug = true else if (std.mem.eql(u8, dn, "Default")) meta.derives.default = true else if (std.mem.eql(u8, dn, "Hash")) meta.derives.hash = true;
                    }
                }
            }
        }
    }

    fn skipOuterAttrsMeta(self: *Parser) Allocator.Error!AttrMeta {
        var meta: AttrMeta = .{};
        while (self.peek() == .pound and self.peekAt(1) == .l_bracket) {
            const start_tok = self.advance(); // #
            const lbr = self.pos;
            const end_tok = self.skipBalanced(.l_bracket, .r_bracket);
            if (end_tok > lbr + 1 and self.tags[end_tok - 1] == .r_bracket)
                self.applyAttr(&meta, lbr + 1, end_tok - 1, 0);
            _ = try self.addNode(.outer_attr, start_tok, lbr, end_tok);
            meta.count += 1;
        }
        return meta;
    }

    fn skipOuterAttrs(self: *Parser) Allocator.Error!u32 {
        const meta = try self.skipOuterAttrsMeta();
        return meta.count;
    }

    fn skipBalanced(self: *Parser, open: TokenTag, close: TokenTag) u32 {
        if (self.peek() != open) return self.pos;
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

    fn skipBalancedAny(self: *Parser) u32 {
        return switch (self.peek()) {
            .l_paren => self.skipBalanced(.l_paren, .r_paren),
            .l_bracket => self.skipBalanced(.l_bracket, .r_bracket),
            .l_brace => self.skipBalanced(.l_brace, .r_brace),
            else => self.pos,
        };
    }

    fn parseVisibility(self: *Parser) void {
        if (self.peek() != .kw_pub) return;
        _ = self.advance();
        if (self.peek() == .l_paren) {
            _ = self.skipBalanced(.l_paren, .r_paren);
        }
    }

    fn parseItem(self: *Parser) Allocator.Error!NodeIndex {
        return self.parseItemContext(false);
    }
    fn parseItemContext(self: *Parser, foreign: bool) Allocator.Error!NodeIndex {
        if (self.depth >= max_depth) {
            _ = self.advance();
            return self.recordError();
        }
        self.depth += 1;
        defer self.depth -= 1;

        const attr_meta = try self.skipOuterAttrsMeta();
        self.parseVisibility();

        if (foreign and self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "safe") and (self.peekAt(1) == .kw_fn or self.peekAt(1) == .kw_static)) _ = self.advance();
        if (self.startsPureFn()) _ = self.advance();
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
                const n = try self.parseExternCrate(ext_tok);
                try self.recordAttrs(attr_meta, n);
                return n;
            }
            // Optional ABI string literal (`extern "C"` or `extern r#"C"#`).
            if (self.peek() == .str_lit or self.peek() == .raw_str_lit) {
                _ = self.advance();
            }
            if (self.peek() == .l_brace) {
                const n = try self.parseForeignMod(ext_tok);
                try self.recordAttrs(attr_meta, n);
                return n;
            }
        }

        self.ast.summary.item_count += 1;

        if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "final") and self.peekAt(1) == .kw_fn) _ = self.advance();
        if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "macro") and self.peekAt(1).isIdentLike()) {
            const tok = self.advance();
            const name = self.advance();
            if (self.peek() == .l_paren) _ = self.skipBalancedAny();
            if (self.peek() != .l_brace) return self.recordError();
            const end = self.skipBalancedAny();
            self.ast.summary.macro_def_count += 1;
            const node = try self.addNode(if (attr_meta.builtin_macro) .item_builtin_macro else .item_macro_rules, tok, name, end);
            try self.recordAttrs(attr_meta, node);
            return node;
        }
        const item_node = switch (self.peek()) {
            .kw_fn => try self.parseFnItem(),
            .kw_struct => try self.parseStructItem(false),
            .kw_union => blk: {
                // Weak keyword: only a union item if followed by an identifier (not `!` or `(`).
                if (self.peekAt(1).isIdentLike()) {
                    break :blk try self.parseStructItem(true);
                }
                break :blk try self.parseItemMacroCall();
            },
            .kw_enum => try self.parseEnumItem(),
            .kw_trait => try self.parseTraitItem(),
            .kw_impl => try self.parseImplItem(),
            .kw_type => try self.parseTypeAliasItem(),
            .kw_const => try self.parseConstOrStaticItem(true),
            .kw_static => try self.parseConstOrStaticItem(false),
            .kw_use => try self.parseUseItem(),
            .kw_mod => try self.parseModItem(),
            .kw_macro_rules => blk: {
                if (self.peekAt(1) == .bang) {
                    break :blk try self.parseMacroRulesItem(attr_meta.builtin_macro);
                }
                break :blk try self.parseItemMacroCall();
            },
            else => try self.parseItemMacroCall(),
        };
        try self.recordAttrs(attr_meta, item_node);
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
        _ = self.advance(); // {
        var members: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer members.deinit(self.gpa);
        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            if (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                try members.append(self.gpa, try self.parseInnerAttr(false));
                continue;
            }
            if (self.eat(.semi)) continue;
            try members.append(self.gpa, try self.parseItemContext(true));
            if (self.pos == before) _ = self.advance();
        }
        _ = self.eat(.r_brace);
        const span = try self.pushSpan(members.items);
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
        if (self.eat(.l_brace)) {
            var members: std.ArrayListUnmanaged(NodeIndex) = .empty;
            defer members.deinit(self.gpa);
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                if (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                    try members.append(self.gpa, try self.parseInnerAttr(false));
                    continue;
                }
                if (self.eat(.semi)) continue;
                try members.append(self.gpa, try self.parseItem());
                if (self.pos == before) _ = self.advance();
            }
            _ = self.eat(.r_brace);
            const span = try self.pushSpan(members.items);
            return self.addNode(.item_mod, tok, span.start, span.end);
        }
        return self.recordError();
    }

    fn parseMacroRulesItem(self: *Parser, builtin_macro: bool) Allocator.Error!NodeIndex {
        const tok = self.advance(); // macro_rules
        _ = self.advance(); // !
        const name_tok = self.advance();
        const body_tag = self.peek();
        const body_end = self.skipBalancedAny();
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
            const end_tok = self.skipBalancedAny();
            if (open != .l_brace) {
                _ = self.eat(.semi);
            }
            self.ast.summary.macro_call_count += 1;
            return self.addNode(.item_macro_call, start_tok, start_tok, end_tok);
        }
        return self.recordError();
    }

    fn parseGenerics(self: *Parser) Allocator.Error!NodeIndex {
        if (self.peek() != .lt) return null_node;
        const start_tok = self.pos;
        self.skipAngleBalanced();
        return self.addNode(.generic_params, start_tok, start_tok, self.pos);
    }

    fn parseWhereClause(self: *Parser) Allocator.Error!NodeIndex {
        if (self.peek() != .kw_where) return null_node;
        const start_tok = self.advance(); // where
        while (self.peek() != .eof and self.peek() != .l_brace and self.peek() != .semi and self.peek() != .eq) {
            if (self.peek() == .kw_const and self.peekAt(1) == .l_brace) {
                _ = self.advance();
                _ = try self.parseBlock();
            } else if (self.peek() == .l_paren or self.peek() == .l_bracket) {
                _ = self.skipBalancedAny();
            } else if (self.peek() == .lt) {
                _ = try self.parseGenerics();
            } else {
                _ = self.advance();
            }
        }
        return self.addNode(.where_clause, start_tok, start_tok, self.pos);
    }

    fn parseFnItem(self: *Parser) Allocator.Error!NodeIndex {
        const fn_tok = self.advance(); // fn
        const name_tok = if (self.peek().isIdentLike()) self.advance() else self.pos;
        self.ast.summary.fn_count += 1;

        _ = try self.parseGenerics();

        // Parameter list `( ... )`.
        const params_start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(params_start);
        if (self.eat(.l_paren)) {
            while (self.peek() != .r_paren and self.peek() != .eof) {
                const before = self.pos;
                _ = try self.skipOuterAttrs();
                const param_tok = self.pos;
                if (self.peek() == .dot_dot_dot) {
                    _ = self.advance();
                    try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, null_node, null_node));
                } else if (self.isSelfParam()) {
                    _ = self.eat(.amp);
                    if (self.peek() == .lifetime) _ = self.advance();
                    _ = self.eat(.kw_mut);
                    _ = self.eat(.kw_self);
                    var self_ty: NodeIndex = null_node;
                    if (self.eat(.colon)) {
                        self_ty = try self.parseType();
                    }
                    try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, null_node, self_ty));
                } else {
                    const pat = try self.parsePattern();
                    var ty: NodeIndex = null_node;
                    if (self.eat(.colon)) {
                        if (!self.eat(.dot_dot_dot)) ty = try self.parseType();
                    }
                    try self.scratch.append(self.gpa, try self.addNode(.fn_param, param_tok, pat, ty));
                }
                if (!self.eat(.comma)) {
                    if (self.pos == before and self.peek() != .r_paren) _ = self.advance();
                }
            }
            _ = self.eat(.r_paren);
        }

        // Optional return type `-> Ty`.
        var ret_ty: NodeIndex = null_node;
        if (self.eat(.arrow)) {
            ret_ty = try self.parseType();
        }

        if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "using")) {
            _ = self.advance();
            while (true) {
                if (!self.peek().isIdentLike()) {
                    _ = try self.recordError();
                    break;
                }
                _ = self.advance();
                if (self.eat(.colon)) _ = try self.parseType();
                if (!self.eat(.comma)) break;
            }
        }
        _ = try self.parseWhereClause();

        var body: NodeIndex = null_node;
        if (self.peek() == .l_brace) {
            body = try self.parseBlock();
        } else {
            _ = self.eat(.semi);
        }

        const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
        try self.ast.extra_data.append(self.gpa, name_tok);
        try self.ast.extra_data.append(self.gpa, ret_ty);
        try self.ast.extra_data.append(self.gpa, @intCast(self.scratch.items.len - params_start));
        try self.ast.extra_data.appendSlice(self.gpa, self.scratch.items[params_start..]);
        return self.addNode(.item_fn, fn_tok, extra_start, body);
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

    fn parseStructItem(self: *Parser, is_union: bool) Allocator.Error!NodeIndex {
        var is_unit = false;
        const kw_tok = self.advance(); // struct or union
        _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
        if (!is_union) self.ast.summary.struct_count += 1;

        _ = try self.parseGenerics();

        var fields: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer fields.deinit(self.gpa);

        if (self.peek() == .l_paren) {
            // Tuple struct `struct Foo(pub T, U) where ...;`
            _ = self.advance();
            while (self.peek() != .r_paren and self.peek() != .eof) {
                const before = self.pos;
                const fmeta = try self.skipOuterAttrsMeta();
                self.parseVisibility();
                const ftok = self.pos;
                const ty = try self.parseType();
                const field = try self.addNode(.field_decl, ftok, null_node, ty);
                try self.recordAttrs(fmeta, field);
                try fields.append(self.gpa, field);
                if (!self.eat(.comma)) {
                    if (self.pos == before and self.peek() != .r_paren) _ = self.advance();
                }
            }
            _ = self.eat(.r_paren);
            _ = try self.parseWhereClause();
            _ = self.eat(.semi);
        } else {
            _ = try self.parseWhereClause();
            if (self.eat(.l_brace)) {
                while (self.peek() != .r_brace and self.peek() != .eof) {
                    const before = self.pos;
                    const fmeta = try self.skipOuterAttrsMeta();
                    self.parseVisibility();
                    const ftok = self.pos;
                    if (self.peek().isIdentLike()) _ = self.advance();
                    var ty: NodeIndex = null_node;
                    if (self.eat(.colon)) {
                        ty = try self.parseType();
                        if (self.eat(.eq)) _ = try self.parseExpr(true);
                    }
                    const field = try self.addNode(.field_decl, ftok, ftok, ty);
                    try self.recordAttrs(fmeta, field);
                    try fields.append(self.gpa, field);
                    if (!self.eat(.comma)) {
                        if (self.pos == before and self.peek() != .r_brace) _ = self.advance();
                    }
                }
                _ = self.eat(.r_brace);
            } else {
                is_unit = self.eat(.semi) and !is_union;
            }
        }

        const span = try self.pushSpan(fields.items);
        const node = try self.addNode(if (is_union) .item_union else .item_struct, kw_tok, span.start, span.end);
        if (is_unit) try self.ast.unit_structs.put(self.gpa, node, {});
        return node;
    }

    fn parseEnumItem(self: *Parser) Allocator.Error!NodeIndex {
        const kw_tok = self.advance(); // enum
        _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
        self.ast.summary.enum_count += 1;

        _ = try self.parseGenerics();
        _ = try self.parseWhereClause();

        var variants: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer variants.deinit(self.gpa);

        if (self.eat(.l_brace)) {
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                const vmeta = try self.skipOuterAttrsMeta();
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
                        const fmeta = try self.skipOuterAttrsMeta();
                        self.parseVisibility();
                        const pt = try self.parseType();
                        try self.recordAttrs(fmeta, pt);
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
                        const fmeta = try self.skipOuterAttrsMeta();
                        self.parseVisibility();
                        const ftok = if (self.peek().isIdentLike()) self.advance() else self.pos;
                        if (self.eat(.colon)) {
                            const pt = try self.parseType();
                            try self.recordAttrs(fmeta, pt);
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
                    discr = try self.parseExpr(true);
                }
                const vnode = try self.addNode(.enum_variant, vtok, payload_extra, discr);
                try self.recordAttrs(vmeta, vnode);
                if (field_name_span) |fns| try self.ast.enum_variant_field_names.put(self.gpa, vnode, fns);
                try variants.append(self.gpa, vnode);
                if (!self.eat(.comma)) {
                    if (self.pos == before and self.peek() != .r_brace) _ = self.advance();
                }
            }
            _ = self.eat(.r_brace);
        }

        const span = try self.pushSpan(variants.items);
        return self.addNode(.item_enum, kw_tok, span.start, span.end);
    }

    fn parseTraitItem(self: *Parser) Allocator.Error!NodeIndex {
        const kw_tok = self.advance(); // trait
        _ = if (self.peek().isIdentLike()) self.advance() else self.pos;
        self.ast.summary.trait_count += 1;

        _ = try self.parseGenerics();
        if (self.eat(.colon) or self.eat(.eq)) {
            self.skipTypeBoundsUntilBraceOrWhere();
        }
        _ = try self.parseWhereClause();

        var members: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer members.deinit(self.gpa);
        if (self.eat(.l_brace)) {
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                if (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                    try members.append(self.gpa, try self.parseInnerAttr(false));
                    continue;
                }
                if (self.eat(.semi)) continue;
                try members.append(self.gpa, try self.parseItem());
                if (self.pos == before) _ = self.advance();
            }
            _ = self.eat(.r_brace);
        } else {
            _ = self.eat(.semi);
        }

        const span = try self.pushSpan(members.items);
        return self.addNode(.item_trait, kw_tok, span.start, span.end);
    }

    fn parseImplItem(self: *Parser) Allocator.Error!NodeIndex {
        const kw_tok = self.advance(); // impl
        self.ast.summary.impl_count += 1;

        _ = try self.parseGenerics();
        _ = self.eat(.kw_const);
        const negative = self.peekAt(1) != .l_brace and self.peekAt(1) != .kw_where and self.eat(.bang);
        const first_ty = try self.parseType();
        var trait_ty: NodeIndex = null_node;
        var self_ty: NodeIndex = first_ty;
        if (self.eat(.kw_for)) {
            trait_ty = first_ty;
            if (self.peek() == .dot_dot) {
                _ = self.advance(); // `impl Trait for .. {}`
                self_ty = null_node;
            } else {
                self_ty = try self.parseType();
            }
        }
        _ = try self.parseWhereClause();

        var members: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer members.deinit(self.gpa);
        try members.append(self.gpa, trait_ty);
        try members.append(self.gpa, self_ty);
        if (self.eat(.l_brace)) {
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                if (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                    try members.append(self.gpa, try self.parseInnerAttr(false));
                    continue;
                }
                if (self.eat(.semi)) continue;
                try members.append(self.gpa, try self.parseItem());
                if (self.pos == before) _ = self.advance();
            }
            _ = self.eat(.r_brace);
        } else {
            _ = self.eat(.semi);
        }

        const span = try self.pushSpan(members.items);
        const node = try self.addNode(.item_impl, kw_tok, span.start, span.end);
        if (negative) try self.ast.negative_impls.put(self.gpa, node, {});
        return node;
    }

    fn parseTypeAliasItem(self: *Parser) Allocator.Error!NodeIndex {
        const kw_tok = self.advance(); // type
        const name_tok = if (self.peek().isIdentLike()) self.advance() else self.pos;
        _ = try self.parseGenerics();
        if (self.eat(.colon)) {
            self.skipTypeBoundsUntilEqSemiWhere();
        }
        _ = try self.parseWhereClause();
        var target: NodeIndex = null_node;
        if (self.eat(.eq)) {
            target = try self.parseType();
            _ = try self.parseWhereClause();
        }
        _ = self.eat(.semi);
        return self.addNode(.item_type_alias, kw_tok, name_tok, target);
    }

    fn parseConstOrStaticItem(self: *Parser, is_const: bool) Allocator.Error!NodeIndex {
        const kw_tok = self.advance(); // const or static
        if (!is_const) _ = self.eat(.kw_mut);
        const name_tok = self.advance();
        var ty: NodeIndex = null_node;
        if (self.eat(.colon)) {
            ty = try self.parseType();
        }
        var init_expr: NodeIndex = null_node;
        if (self.eat(.eq)) {
            init_expr = try self.parseExpr(true);
        }
        _ = self.eat(.semi);
        _ = name_tok;
        return self.addNode(if (is_const) .item_const else .item_static, kw_tok, ty, init_expr);
    }

    fn skipTypeBoundsUntilBraceOrWhere(self: *Parser) void {
        while (self.peek() != .eof and self.peek() != .l_brace and self.peek() != .kw_where and self.peek() != .semi) {
            if (self.peek() == .l_paren or self.peek() == .l_bracket) {
                _ = self.skipBalancedAny();
            } else if (self.peek() == .lt) {
                self.skipAngleBalanced();
            } else {
                _ = self.advance();
            }
        }
    }

    fn skipTypeBoundsUntilEqSemiWhere(self: *Parser) void {
        while (self.peek() != .eof and self.peek() != .eq and self.peek() != .semi and self.peek() != .kw_where) {
            if (self.peek() == .l_paren or self.peek() == .l_bracket) {
                _ = self.skipBalancedAny();
            } else if (self.peek() == .lt) {
                self.skipAngleBalanced();
            } else {
                _ = self.advance();
            }
        }
    }

    fn atGt(self: *const Parser) bool {
        return switch (self.peek()) {
            .gt, .gt_eq, .shr, .shr_eq => true,
            else => false,
        };
    }

    fn eatGt(self: *Parser) bool {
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

    fn skipAngleBalanced(self: *Parser) void {
        if (self.peek() != .lt and self.peek() != .shl) return;
        const double = self.peek() == .shl;
        _ = self.advance();
        var depth: u32 = if (double) 2 else 1;
        while (self.peek() != .eof and depth > 0) {
            switch (self.peek()) {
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
                    _ = self.skipBalancedAny();
                },
                else => {
                    _ = self.advance();
                },
            }
        }
    }

    // =========================================================================
    // Blocks & Statements
    // =========================================================================

    fn parseBlock(self: *Parser) Allocator.Error!NodeIndex {
        if (self.depth >= max_depth) {
            const tok = self.pos;
            _ = self.skipBalanced(.l_brace, .r_brace);
            return self.addNode(.expr_block, tok, 0, 0);
        }
        self.depth += 1;
        defer self.depth -= 1;

        const open_tok = self.advance(); // {
        const stmts_start = self.scratch.items.len;
        defer self.scratch.shrinkRetainingCapacity(stmts_start);

        // Inner attributes inside blocks `#![...]`.
        while (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
            try self.scratch.append(self.gpa, try self.parseInnerAttr(false));
        }

        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            if (self.eat(.semi)) continue;
            const meta = try self.skipOuterAttrsMeta();
            const stmt = try self.parseStmt(meta);
            if (meta.is_cfg_disabled) {
                try self.recordAttrs(meta, stmt);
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
            return self.parseLetStmt();
        }

        if (self.startsItem()) {
            const item = try self.parseItem();
            try self.recordAttrs(meta, item);
            return self.addNode(.stmt_item, self.ast.nodes.items(.main_tok)[item], item, null_node);
        }

        const expr = try self.parseStmtOrArmExpr(false);
        if (self.eat(.semi)) {
            return self.addNode(.stmt_expr_semi, self.ast.nodes.items(.main_tok)[expr], expr, null_node);
        }
        return self.addNode(.stmt_expr, self.ast.nodes.items(.main_tok)[expr], expr, null_node);
    }

    fn startsPureFn(self: *const Parser) bool {
        return self.peek() == .ident and self.peekAt(1) == .kw_fn and std.mem.eql(u8, self.tokSlice(self.pos), "pure");
    }
    fn startsItem(self: *const Parser) bool {
        return switch (self.peek()) {
            .kw_pub, .kw_fn, .kw_struct, .kw_enum, .kw_trait, .kw_impl, .kw_type, .kw_static, .kw_use, .kw_mod, .kw_extern => true,
            .kw_macro_rules => self.peekAt(1) == .bang,
            .ident => self.startsPureFn() or (std.mem.eql(u8, self.tokSlice(self.pos), "macro") and self.peekAt(1).isIdentLike()),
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
        const pat = try self.parsePattern();
        var ty: NodeIndex = null_node;
        if (self.eat(.colon)) {
            ty = try self.parseType();
        }
        var init_expr: NodeIndex = null_node;
        var else_block: NodeIndex = null_node;
        if (self.eat(.eq)) {
            init_expr = try self.parseExpr(true);
            if (self.eat(.kw_else)) {
                else_block = try self.parseBlock();
            }
        }
        _ = self.eat(.semi);
        const span = try self.pushSpan(&.{ pat, ty, else_block });
        return self.addNode(.stmt_let, let_tok, span.start, init_expr);
    }

    // =========================================================================
    // Expressions (Pratt Precedence Climbing)
    // =========================================================================

    fn parseExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
        return self.parseExprBp(1, allow_struct_lit);
    }

    fn startsWithBinding(self: *const Parser) bool {
        return self.peek() == .ident and self.peekAt(1).isIdentLike() and self.peekAt(2) == .eq and std.mem.eql(u8, self.tokSlice(self.pos), "with");
    }

    fn isBlockExprStart(self: *const Parser) bool {
        return switch (self.peek()) {
            .ident => self.startsWithBinding(),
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
                break :blk else_branch == null_node or self.isUnitOnlyBlockExpr(then_blk) or self.isUnitOnlyBlockExpr(else_branch);
            },
            .expr_block => blk: {
                const start = lhss[node];
                const end = rhss[node];
                if (start >= end) break :blk true;
                const last_stmt = self.ast.extra_data.items[end - 1];
                if (tags[last_stmt] != .stmt_expr) break :blk true;
                break :blk self.isUnitOnlyBlockExpr(lhss[last_stmt]);
            },
            .expr_unsafe_block, .expr_const_block, .expr_try_block => self.isUnitOnlyBlockExpr(lhss[node]),
            else => false,
        };
    }

    fn parseStmtOrArmExpr(self: *Parser, in_arm: bool) Allocator.Error!NodeIndex {
        if (!self.isBlockExprStart()) return self.parseExpr(true);
        const primary = try self.parsePrimaryExpr(true);
        // Unit-producing block statements (`if c { ... }` without `else`, `while`, `for`,
        // or blocks without a tail value) cannot continue into a binary/postfix operator —
        // even when macro expansion has collapsed newlines onto a single line.
        if (self.isUnitOnlyBlockExpr(primary)) return primary;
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
        const lhs = try self.parsePostfixExpr(primary, true);
        return self.parseInfixTail(lhs, 1, true);
    }

    fn infixBp(tag: TokenTag) struct { l: u8, r: u8 } {
        return switch (tag) {
            // Assignment (right-associative)
            .eq, .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq, .amp_eq, .pipe_eq, .caret_eq, .shl_eq, .shr_eq => .{ .l = 2, .r = 1 },
            // Ranges
            .dot_dot, .dot_dot_eq => .{ .l = 3, .r = 4 },
            // Logical OR
            .pipe_pipe => .{ .l = 5, .r = 6 },
            // Logical AND
            .amp_amp => .{ .l = 7, .r = 8 },
            // Comparison
            .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq => .{ .l = 9, .r = 10 },
            // Bitwise OR
            .pipe => .{ .l = 11, .r = 12 },
            // Bitwise XOR
            .caret => .{ .l = 13, .r = 14 },
            // Bitwise AND
            .amp => .{ .l = 15, .r = 16 },
            // Shifts
            .shl, .shr => .{ .l = 17, .r = 18 },
            // Additive
            .plus, .minus => .{ .l = 19, .r = 20 },
            // Multiplicative
            .star, .slash, .percent => .{ .l = 21, .r = 22 },
            // Cast `as`
            .kw_as => .{ .l = 23, .r = 24 },
            else => .{ .l = 0, .r = 0 },
        };
    }

    fn isAssignOp(tag: TokenTag) bool {
        return switch (tag) {
            .eq, .plus_eq, .minus_eq, .star_eq, .slash_eq, .percent_eq, .amp_eq, .pipe_eq, .caret_eq, .shl_eq, .shr_eq => true,
            else => false,
        };
    }

    fn parseExprBp(self: *Parser, min_bp: u8, allow_struct_lit: bool) Allocator.Error!NodeIndex {
        if (self.depth >= max_depth) {
            _ = self.advance();
            return self.recordError();
        }
        self.depth += 1;
        defer self.depth -= 1;

        const lhs = try self.parsePrefixExpr(allow_struct_lit);
        return self.parseInfixTail(lhs, min_bp, allow_struct_lit);
    }

    fn parseInfixTail(self: *Parser, initial_lhs: NodeIndex, min_bp: u8, allow_struct_lit: bool) Allocator.Error!NodeIndex {
        var lhs = initial_lhs;

        while (true) {
            const op = self.peek();
            const bp = infixBp(op);
            if (bp.l == 0 or bp.l < min_bp) break;

            const op_tok = self.advance();

            if (op == .kw_as) {
                const ty = try self.parseTypeWithBounds(false);
                lhs = try self.addNode(.expr_cast, op_tok, lhs, ty);
                continue;
            }

            if (op == .dot_dot or op == .dot_dot_eq) {
                const rhs = if (self.canStartExpr(allow_struct_lit)) try self.parseExprBp(bp.r, allow_struct_lit) else null_node;
                lhs = try self.addNode(.expr_range, op_tok, lhs, rhs);
                continue;
            }

            const rhs = try self.parseExprBp(bp.r, allow_struct_lit);
            const node_tag: NodeTag = if (isAssignOp(op)) .expr_assign else .expr_binary;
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
        if (self.peek() == .pound) _ = try self.skipOuterAttrs();
        const tag = self.peek();
        switch (tag) {
            .minus, .bang, .star => {
                const op_tok = self.advance();
                const rhs = try self.parseExprBp(25, allow_struct_lit);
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
                const rhs = try self.parseExprBp(25, allow_struct_lit);
                return self.addNode(.expr_unary, op_tok, rhs, is_mut);
            },
            .dot_dot, .dot_dot_eq => {
                const op_tok = self.advance();
                const rhs = if (self.canStartExpr(allow_struct_lit)) try self.parseExprBp(4, allow_struct_lit) else null_node;
                return self.addNode(.expr_range, op_tok, null_node, rhs);
            },
            .kw_return => {
                const tok = self.advance();
                const val = if (self.canStartExpr(true)) try self.parseExpr(allow_struct_lit) else null_node;
                return self.addNode(.expr_return, tok, val, null_node);
            },
            .kw_break => {
                const tok = self.advance();
                if (self.peek() == .lifetime) _ = self.advance();
                const val = if (self.canStartExpr(allow_struct_lit))
                    try self.parseExpr(allow_struct_lit)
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
                const pat = try self.parsePattern();
                _ = self.eat(.eq);
                const rhs = try self.parseExprBp(8, allow_struct_lit);
                return self.addNode(.expr_let_cond, tok, pat, rhs);
            },
            else => {
                const primary = try self.parsePrimaryExpr(allow_struct_lit);
                return self.parsePostfixExpr(primary, allow_struct_lit);
            },
        }
    }

    fn parsePrimaryExpr(self: *Parser, allow_struct_lit: bool) Allocator.Error!NodeIndex {
        if (self.startsWithBinding()) {
            self.pos += 3;
            _ = try self.parseExpr(false);
            if (self.peek() != .l_brace) return self.recordError();
            return self.parseBlock();
        }
        const tag = self.peek();
        switch (tag) {
            .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => {
                const tok = self.advance();
                return self.addNode(.expr_literal, tok, 0, 0);
            },
            .l_brace => return self.parseBlock(),
            .kw_unsafe => {
                if (self.peekAt(1) == .l_brace) {
                    const tok = self.advance();
                    self.ast.summary.unsafe_count += 1;
                    const blk = try self.parseBlock();
                    return self.addNode(.expr_unsafe_block, tok, blk, null_node);
                }
                return self.recordError();
            },
            .kw_async => {
                const tok = self.advance();
                _ = self.eat(.kw_move);
                if (self.peek() == .l_brace) {
                    const blk = try self.parseBlock();
                    return self.addNode(.expr_async_block, tok, blk, null_node);
                }
                if (self.peek() == .pipe or self.peek() == .pipe_pipe) {
                    return self.parseClosure(tok, allow_struct_lit);
                }
                return self.recordError();
            },
            .kw_const => {
                if (self.peekAt(1) == .l_brace) {
                    const tok = self.advance();
                    const blk = try self.parseBlock();
                    return self.addNode(.expr_const_block, tok, blk, null_node);
                }
                const tok = self.advance();
                _ = self.eat(.kw_move);
                if (self.peek() == .pipe or self.peek() == .pipe_pipe) return self.parseClosure(tok, allow_struct_lit);
                return self.recordError();
            },
            .kw_try => {
                if (self.peekAt(1) == .l_brace) {
                    const tok = self.advance();
                    const blk = try self.parseBlock();
                    return self.addNode(.expr_try_block, tok, blk, null_node);
                }
                // `try` is a weak keyword — treat as identifier path!
                return self.parsePathOrMacroOrStructExpr(allow_struct_lit);
            },
            .kw_move => {
                const tok = self.advance();
                if (self.peek() == .pipe or self.peek() == .pipe_pipe) {
                    return self.parseClosure(tok, allow_struct_lit);
                }
                return self.recordError();
            },
            .pipe, .pipe_pipe => return self.parseClosure(self.pos, allow_struct_lit),
            .kw_if => return self.parseIfExpr(),
            .kw_match => return self.parseMatchExpr(),
            .kw_while => return self.parseWhileExpr(),
            .kw_for => {
                if (self.peekAt(1) == .lt) {
                    // `for<'a> |x: &'a T| ...` higher-ranked closure
                    const tok = self.advance();
                    _ = try self.parseGenerics();
                    _ = self.eat(.kw_async);
                    _ = self.eat(.kw_move);
                    return self.parseClosure(tok, allow_struct_lit);
                }
                return self.parseForExpr();
            },
            .kw_loop => return self.parseLoopExpr(),
            .lifetime => {
                // Labelled loop or block: `'outer: loop { ... }` / `'a: { ... }`
                const lbl = self.advance();
                _ = self.eat(.colon);
                return switch (self.peek()) {
                    .kw_while => self.parseWhileExpr(),
                    .kw_for => self.parseForExpr(),
                    .kw_loop => self.parseLoopExpr(),
                    .l_brace => self.parseBlock(),
                    else => self.addNode(.expr_literal, lbl, 0, 0),
                };
            },
            .l_paren => return self.parseParenOrTupleExpr(),
            .l_bracket => return self.parseArrayExpr(),
            .lt, .shl => {
                // Qualified path `<T as Trait>::Item`
                const start_tok = self.advance();
                if (self.tags[start_tok] == .shl) self.pending = .lt;
                _ = try self.parseType();
                if (self.eat(.kw_as)) {
                    _ = try self.parseType();
                }
                _ = self.eatGt();
                while (self.eat(.colon_colon)) {
                    if (self.peek() == .lt) {
                        self.skipAngleBalanced();
                    } else if (self.peek().isAnyKeywordOrIdent()) {
                        _ = self.advance();
                    }
                }
                return self.addNode(.expr_path, start_tok, start_tok, self.pos);
            },
            .colon_colon, .ident, .raw_ident, .kw_self, .kw_Self, .kw_super, .kw_crate, .kw_macro_rules, .kw_union, .kw_default, .kw_auto, .kw_raw, .kw_gen => {
                return self.parsePathOrMacroOrStructExpr(allow_struct_lit);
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
                self.skipAngleBalanced();
            } else if (self.peek().isAnyKeywordOrIdent()) {
                _ = self.advance();
            } else break;
        }

        // Macro call `path!(...)` / `path![...]` / `path!{...}`.
        if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
            _ = self.advance(); // !
            const end_tok = self.skipBalancedAny();
            self.ast.summary.macro_call_count += 1;
            return self.addNode(.expr_macro_call, start_tok, start_tok, end_tok);
        }

        // Struct literal `Path { a: 1, b, ..rest }` (only when allowed by enclosing context).
        if (allow_struct_lit and self.peek() == .l_brace) {
            return self.parseStructLit(start_tok);
        }

        return self.addNode(.expr_path, start_tok, start_tok, self.pos);
    }

    fn elementEnabled(self: *Parser) Allocator.Error!bool {
        const meta = try self.skipOuterAttrsMeta();
        return !meta.is_cfg_disabled and (!meta.is_cfg_test or self.cfg_env.is_test);
    }

    fn elementExpr(self: *Parser, enabled: bool) Allocator.Error!NodeIndex {
        if (enabled) return self.parseExpr(true);
        // Use the grammar to locate the separator (closures and generics contain
        // commas), keeping disabled nodes and diagnostics out of the file AST.
        const saved = self.ast;
        var discard: Ast = .{};
        defer discard.deinit(self.gpa);
        self.ast = &discard;
        defer self.ast = saved;
        _ = try self.addNode(.root, self.pos, 0, 0);
        _ = try self.parseExpr(true);
        return null_node;
    }

    fn parseListElement(self: *Parser, elems: *std.ArrayListUnmanaged(NodeIndex)) Allocator.Error!void {
        const expr = try self.elementExpr(try self.elementEnabled());
        if (expr != null_node) try elems.append(self.gpa, expr);
    }

    fn parseStructLit(self: *Parser, path_tok: u32) Allocator.Error!NodeIndex {
        _ = self.advance(); // {
        var fields: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer fields.deinit(self.gpa);

        while (self.peek() != .r_brace and self.peek() != .eof) {
            const before = self.pos;
            const enabled = try self.elementEnabled();
            if (self.peek() == .r_brace) break;
            if (self.eat(.dot_dot)) {
                if (self.peek() != .r_brace) {
                    const base = try self.elementExpr(enabled);
                    if (enabled) try fields.append(self.gpa, base);
                }
                _ = self.eat(.comma);
                break;
            }
            const ftok = self.advance();
            var val: NodeIndex = null_node;
            if (self.eat(.colon)) {
                val = try self.elementExpr(enabled);
            }
            if (enabled) try fields.append(self.gpa, try self.addNode(.expr_struct_field, ftok, ftok, val));
            if (!self.eat(.comma)) {
                if (self.pos == before and self.peek() != .r_brace) _ = self.advance();
            }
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
                    const args_start = self.scratch.items.len;
                    defer self.scratch.shrinkRetainingCapacity(args_start);
                    while (self.peek() != .r_paren and self.peek() != .eof) {
                        const before = self.pos;
                        try self.parseListElement(&self.scratch);
                        if (!self.eat(.comma)) {
                            if (self.pos == before and self.peek() != .r_paren) _ = self.advance();
                        }
                    }
                    _ = self.eat(.r_paren);
                    const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
                    try self.ast.extra_data.append(self.gpa, @intCast(self.scratch.items.len - args_start));
                    try self.ast.extra_data.appendSlice(self.gpa, self.scratch.items[args_start..]);
                    lhs = try self.addNode(.expr_call, tok, lhs, extra_start);
                },
                .l_bracket => {
                    const tok = self.advance();
                    const idx_expr = try self.parseExpr(true);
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
                            self.skipAngleBalanced();
                            const end_gt = if (self.pos > lt_tok + 1) self.pos - 1 else lt_tok + 1;
                            tf_span = .{ lt_tok + 1, end_gt };
                        }
                        if (self.peek() == .l_paren) {
                            _ = self.advance();
                            const args_start = self.scratch.items.len;
                            defer self.scratch.shrinkRetainingCapacity(args_start);
                            while (self.peek() != .r_paren and self.peek() != .eof) {
                                const before = self.pos;
                                try self.parseListElement(&self.scratch);
                                if (!self.eat(.comma)) {
                                    if (self.pos == before and self.peek() != .r_paren) _ = self.advance();
                                }
                            }
                            _ = self.eat(.r_paren);
                            const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
                            try self.ast.extra_data.append(self.gpa, @intCast(self.scratch.items.len - args_start));
                            try self.ast.extra_data.appendSlice(self.gpa, self.scratch.items[args_start..]);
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

    fn parseIfExpr(self: *Parser) Allocator.Error!NodeIndex {
        if (self.depth >= max_depth) {
            _ = self.advance();
            return self.recordError();
        }
        self.depth += 1;
        defer self.depth -= 1;

        const if_tok = self.advance(); // if
        const cond = try self.parseExpr(false);
        const then_blk = if (self.peek() == .l_brace) try self.parseBlock() else try self.recordError();
        var else_branch: NodeIndex = null_node;
        if (self.eat(.kw_else)) {
            if (self.peek() == .kw_if) {
                else_branch = try self.parseIfExpr();
            } else if (self.peek() == .l_brace) {
                else_branch = try self.parseBlock();
            } else {
                else_branch = try self.recordError();
            }
        }
        const span = try self.pushSpan(&.{ cond, then_blk, else_branch });
        return self.addNode(.expr_if, if_tok, span.start, span.end);
    }

    fn parseMatchExpr(self: *Parser) Allocator.Error!NodeIndex {
        const match_tok = self.advance(); // match
        const scrutinee = try self.parseExpr(false);
        var arms: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer arms.deinit(self.gpa);
        try arms.append(self.gpa, scrutinee);

        if (self.eat(.l_brace)) {
            while (self.peek() == .pound and self.peekAt(1) == .bang and self.peekAt(2) == .l_bracket) {
                _ = try self.parseInnerAttr(false);
            }
            while (self.peek() != .r_brace and self.peek() != .eof) {
                const before = self.pos;
                const arm_meta = try self.skipOuterAttrsMeta();
                if (self.peek() == .r_brace) break;
                const arm_tok = self.pos;
                const pat = try self.parsePattern();
                var guard_expr: NodeIndex = null_node;
                if (self.eat(.kw_if)) {
                    guard_expr = try self.parseExpr(true);
                }
                _ = self.eat(.fat_arrow);
                const body = try self.parseStmtOrArmExpr(true);
                const arm_node = try self.addNode(.expr_match_arm, arm_tok, pat, body);
                try self.recordAttrs(arm_meta, arm_node);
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

    fn parseWhileExpr(self: *Parser) Allocator.Error!NodeIndex {
        const tok = self.advance(); // while
        const cond = try self.parseExpr(false);
        const body = if (self.peek() == .l_brace) try self.parseBlock() else try self.recordError();
        return self.addNode(.expr_while, tok, cond, body);
    }

    fn parseForExpr(self: *Parser) Allocator.Error!NodeIndex {
        const tok = self.advance(); // for
        const pat = try self.parsePattern();
        _ = self.eat(.kw_in);
        const iter = try self.parseExpr(false);
        const body = if (self.peek() == .l_brace) try self.parseBlock() else try self.recordError();
        const span = try self.pushSpan(&.{ pat, iter, body });
        return self.addNode(.expr_for, tok, span.start, span.end);
    }

    fn parseLoopExpr(self: *Parser) Allocator.Error!NodeIndex {
        const tok = self.advance(); // loop
        const body = if (self.peek() == .l_brace) try self.parseBlock() else try self.recordError();
        return self.addNode(.expr_loop, tok, body, null_node);
    }

    fn parseClosure(self: *Parser, start_tok: u32, allow_struct_lit: bool) Allocator.Error!NodeIndex {
        var param_pairs: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer param_pairs.deinit(self.gpa);

        if (self.eat(.pipe_pipe)) {
            // Zero-arg closure `|| body`
        } else if (self.eat(.pipe)) {
            while (self.peek() != .pipe and self.peek() != .eof) {
                const before = self.pos;
                _ = try self.skipOuterAttrs();
                if (self.peek() == .pipe) break;
                const pat = try self.parseSinglePattern();
                var pty: NodeIndex = null_node;
                if (self.eat(.colon)) {
                    pty = try self.parseType();
                }
                try param_pairs.append(self.gpa, pat);
                try param_pairs.append(self.gpa, pty);
                if (!self.eat(.comma)) {
                    if (self.pos == before and self.peek() != .pipe) _ = self.advance();
                }
            }
            _ = self.eat(.pipe);
        }
        var ret_ty: NodeIndex = null_node;
        const body = if (self.eat(.arrow)) blk: {
            ret_ty = try self.parseType();
            break :blk if (self.peek() == .l_brace) try self.parseBlock() else try self.parseExpr(allow_struct_lit);
        } else try self.parseExpr(allow_struct_lit);

        const extra_start: u32 = @intCast(self.ast.extra_data.items.len);
        try self.ast.extra_data.append(self.gpa, ret_ty);
        try self.ast.extra_data.append(self.gpa, @intCast(param_pairs.items.len / 2));
        try self.ast.extra_data.appendSlice(self.gpa, param_pairs.items);
        return self.addNode(.expr_closure, start_tok, extra_start, body);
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

    fn parseParenOrTupleExpr(self: *Parser) Allocator.Error!NodeIndex {
        const tok = self.advance(); // (
        if (self.eat(.r_paren)) {
            return self.addNode(.expr_tuple, tok, 0, 0);
        }
        const first = try self.parseExpr(true);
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
            (try elems.reserve(self.gpa, 1))[0] = try self.parseExpr(true);
            if (!self.eat(.comma) and self.pos == before and self.peek() != .r_paren) _ = self.advance();
        }
        _ = self.eat(.r_paren);
        const span = try self.pushSpan(elems.items());
        return self.addNode(.expr_tuple, tok, span.start, span.end);
    }

    fn parseArrayExpr(self: *Parser) Allocator.Error!NodeIndex {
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
        const first = try self.elementExpr(try self.elementEnabled());
        if (self.eat(.semi)) {
            const count_expr = try self.parseExpr(true);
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
            const expr = try self.elementExpr(try self.elementEnabled());
            if (expr != null_node) (try elems.reserve(self.gpa, 1))[0] = expr;
            if (!self.eat(.comma) and self.pos == before and self.peek() != .r_bracket) _ = self.advance();
        }
        _ = self.eat(.r_bracket);
        const span = try self.pushSpan(elems.items());
        return self.addNode(.expr_array, tok, span.start, span.end);
    }

    // =========================================================================
    // Patterns
    // =========================================================================

    fn parsePattern(self: *Parser) Allocator.Error!NodeIndex {
        _ = self.eat(.pipe); // Optional leading `|` in Rust 2021+ or-patterns
        var lhs = try self.parseSinglePattern();
        while (self.eat(.pipe)) {
            const rhs = try self.parseSinglePattern();
            lhs = try self.addNode(.pat_or, self.pos, lhs, rhs);
        }
        return lhs;
    }

    fn parseSinglePattern(self: *Parser) Allocator.Error!NodeIndex {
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
                if (self.isRangePatEnd()) {
                    const end_pat = try self.parseSinglePattern();
                    return self.addNode(.pat_range, tok, null_node, end_pat);
                }
                return self.addNode(.pat_rest, tok, 0, 0);
            },
            .dot_dot_eq => {
                _ = self.advance();
                const end_pat = try self.parseSinglePattern();
                return self.addNode(.pat_range, tok, null_node, end_pat);
            },
            .amp, .amp_amp => {
                _ = self.advance();
                _ = self.eat(.kw_mut);
                const inner = try self.parseSinglePattern();
                return self.addNode(.pat_ref, tok, inner, null_node);
            },
            .l_paren => {
                _ = self.advance();
                var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer elems.deinit(self.gpa);
                var has_comma = false;
                while (self.peek() != .r_paren and self.peek() != .eof) {
                    const before = self.pos;
                    try elems.append(self.gpa, try self.parsePattern());
                    if (self.eat(.comma)) {
                        has_comma = true;
                    } else if (self.pos == before and self.peek() != .r_paren) {
                        _ = self.advance();
                    }
                }
                _ = self.eat(.r_paren);
                if (!has_comma and elems.items.len == 1) return elems.items[0];
                const span = try self.pushSpan(elems.items);
                return self.addNode(.pat_tuple, tok, span.start, span.end);
            },
            .l_bracket => {
                _ = self.advance();
                var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer elems.deinit(self.gpa);
                while (self.peek() != .r_bracket and self.peek() != .eof) {
                    const before = self.pos;
                    try elems.append(self.gpa, try self.parsePattern());
                    if (!self.eat(.comma) and self.pos == before and self.peek() != .r_bracket) _ = self.advance();
                }
                _ = self.eat(.r_bracket);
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
                    const rhs = if (self.isRangePatEnd()) try self.parseSinglePattern() else null_node;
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
                    sub = try self.parseSinglePattern();
                }
                return self.addNode(.pat_ident, id_tok, sub, is_ref | is_mut);
            },
            .lt => {
                // Qualified path pattern `<T as Trait>::ASSOC`
                _ = self.advance();
                _ = try self.parseType();
                if (self.eat(.kw_as)) _ = try self.parseType();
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
                        self.skipAngleBalanced();
                    } else if (self.peek().isAnyKeywordOrIdent()) {
                        _ = self.advance();
                    } else break;
                }
                if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
                    _ = self.advance();
                    const end_tok = self.skipBalancedAny();
                    self.ast.summary.macro_call_count += 1;
                    return self.addNode(.pat_macro, tok, tok, end_tok);
                }
                if (self.eat(.at)) {
                    const sub = try self.parseSinglePattern();
                    return self.addNode(.pat_ident, tok, sub, 0);
                }
                if (self.peek() == .l_paren) {
                    _ = self.advance();
                    var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                    defer elems.deinit(self.gpa);
                    while (self.peek() != .r_paren and self.peek() != .eof) {
                        const before = self.pos;
                        try elems.append(self.gpa, try self.parsePattern());
                        if (!self.eat(.comma) and self.pos == before and self.peek() != .r_paren) _ = self.advance();
                    }
                    _ = self.eat(.r_paren);
                    const span = try self.pushSpan(elems.items);
                    return self.addNode(.pat_tuple_struct, tok, span.start, span.end);
                }
                if (self.peek() == .l_brace) {
                    _ = self.advance();
                    var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                    defer elems.deinit(self.gpa);
                    while (self.peek() != .r_brace and self.peek() != .eof) {
                        const before = self.pos;
                        _ = try self.skipOuterAttrs();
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
                            const sub = try self.parsePattern();
                            try elems.append(self.gpa, try self.addNode(.pat_field, ftok, sub, 0));
                        } else {
                            try elems.append(self.gpa, try self.addNode(.pat_ident, ftok, null_node, is_ref | is_mut));
                        }
                        if (!self.eat(.comma) and self.pos == before and self.peek() != .r_brace) _ = self.advance();
                    }
                    _ = self.eat(.r_brace);
                    const span = try self.pushSpan(elems.items);
                    return self.addNode(.pat_struct, tok, span.start, span.end);
                }
                if (self.peek() == .dot_dot or self.peek() == .dot_dot_eq or self.peek() == .dot_dot_dot) {
                    const rtok = self.advance();
                    const rhs = if (self.isRangePatEnd()) try self.parseSinglePattern() else null_node;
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

    // =========================================================================
    // Types
    // =========================================================================

    fn parseType(self: *Parser) Allocator.Error!NodeIndex {
        return self.parseTypeWithBounds(true);
    }

    fn parseTypeWithBounds(self: *Parser, allow_plus_bounds: bool) Allocator.Error!NodeIndex {
        if (self.depth >= max_depth) {
            _ = self.advance();
            return self.recordError();
        }
        self.depth += 1;
        defer self.depth -= 1;

        if (self.startsPureFn()) _ = self.advance();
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
                const inner = try self.parseTypeWithBounds(allow_plus_bounds);
                break :blk try self.addNode(.ty_ref, tok, inner, is_mut);
            },
            .star => blk: {
                _ = self.advance();
                _ = self.eat(.kw_const) or self.eat(.kw_mut);
                const inner = try self.parseTypeWithBounds(allow_plus_bounds);
                break :blk try self.addNode(.ty_ptr, tok, inner, null_node);
            },
            .l_bracket => blk: {
                _ = self.advance();
                const elem = try self.parseType();
                if (self.eat(.semi)) {
                    const len_expr = try self.parseExpr(true);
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
                const first = try self.parseType();
                if (self.eat(.r_paren)) {
                    break :blk try self.addNode(.ty_paren, tok, first, null_node);
                }
                var elems: std.ArrayListUnmanaged(NodeIndex) = .empty;
                defer elems.deinit(self.gpa);
                try elems.append(self.gpa, first);
                _ = self.eat(.comma);
                while (self.peek() != .r_paren and self.peek() != .eof) {
                    const before = self.pos;
                    try elems.append(self.gpa, try self.parseType());
                    if (!self.eat(.comma) and self.pos == before and self.peek() != .r_paren) _ = self.advance();
                }
                _ = self.eat(.r_paren);
                const span = try self.pushSpan(elems.items);
                break :blk try self.addNode(.ty_tuple, tok, span.start, span.end);
            },
            .kw_impl => blk: {
                _ = self.advance();
                const inner = try self.parseTypeBoundTerm();
                while (self.eat(.plus)) {
                    if (self.peek() == .lifetime) {
                        _ = self.advance();
                    } else if (self.peek() != .comma and self.peek() != .r_paren and !self.atGt() and self.peek() != .l_brace and self.peek() != .semi) {
                        _ = try self.parseTypeBoundTerm();
                    }
                }
                break :blk try self.addNode(.ty_impl_trait, tok, inner, null_node);
            },
            .kw_dyn => blk: {
                _ = self.advance();
                const inner = try self.parseTypeBoundTerm();
                while (self.eat(.plus)) {
                    if (self.peek() == .lifetime) {
                        _ = self.advance();
                    } else if (self.peek() != .comma and self.peek() != .r_paren and !self.atGt() and self.peek() != .l_brace and self.peek() != .semi) {
                        _ = try self.parseTypeBoundTerm();
                    }
                }
                break :blk try self.addNode(.ty_dyn_trait, tok, inner, null_node);
            },
            .kw_for, .kw_unsafe, .kw_extern, .kw_fn => blk: {
                if (self.peek() == .kw_for) {
                    _ = self.advance();
                    _ = try self.parseGenerics();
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
                            try inputs.append(self.gpa, try self.parseType());
                            if (!self.eat(.comma)) break;
                        }
                        _ = self.eat(.r_paren);
                    }
                    const span = try self.pushSpan(inputs.items);
                    const params = try self.addNode(.ty_tuple, open, span.start, span.end);
                    var ret: NodeIndex = null_node;
                    if (self.eat(.arrow)) ret = try self.parseType();
                    break :blk try self.addNode(.ty_fn_ptr, tok, params, ret);
                }
                // Higher-ranked trait bound `for<'a> Trait<'a>`
                break :blk try self.parseTypePath(allow_plus_bounds);
            },
            .lt, .shl => blk: {
                // Qualified type `<T as Trait>::Item`
                const double = self.peek() == .shl;
                _ = self.advance();
                if (double) self.pending = .lt;
                _ = try self.parseType();
                if (self.eat(.kw_as)) _ = try self.parseType();
                _ = self.eatGt();
                while (self.eat(.colon_colon)) {
                    if (self.peek().isAnyKeywordOrIdent()) _ = self.advance();
                    if (self.peek() == .lt) self.skipAngleBalanced();
                }
                break :blk try self.addNode(.ty_path, tok, tok, self.pos);
            },
            else => blk: {
                if (self.peek() == .ident and std.mem.eql(u8, self.tokSlice(self.pos), "_")) {
                    _ = self.advance();
                    break :blk try self.addNode(.ty_infer, tok, 0, 0);
                }
                break :blk try self.parseTypePath(allow_plus_bounds);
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
                    _ = try self.parseTypeBoundTerm();
                }
            } else break;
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
            _ = try self.parseGenerics();
            if (self.peek() == .l_bracket and self.peekAt(1) == .kw_const and self.peekAt(2) == .r_bracket) self.pos += 3;
        }
        if (self.peek() == .l_paren) {
            const tok = self.pos;
            _ = self.skipBalanced(.l_paren, .r_paren);
            return self.addNode(.ty_paren, tok, tok, self.pos);
        }
        if (self.peek() == .lifetime) {
            const tok = self.advance();
            return self.addNode(.ty_path, tok, tok, self.pos);
        }
        return self.parseTypePath(true);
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
                    self.skipAngleBalanced();
                } else if (self.peek().isAnyKeywordOrIdent()) {
                    _ = self.advance();
                } else break;
            } else if (self.peek() == .lt or (allow_double_angle and self.peek() == .shl)) {
                self.skipAngleBalanced();
            } else if (self.peek() == .l_paren) {
                // `Fn(A, B) -> C`
                _ = self.skipBalanced(.l_paren, .r_paren);
                if (self.eat(.arrow)) {
                    _ = try self.parseType();
                }
            } else break;
        }
        if (self.peek() == .bang and (self.peekAt(1) == .l_paren or self.peekAt(1) == .l_bracket or self.peekAt(1) == .l_brace)) {
            _ = self.advance();
            const end_tok = self.skipBalancedAny();
            self.ast.summary.macro_call_count += 1;
            return self.addNode(.ty_macro, start_tok, start_tok, end_tok);
        }
        return self.addNode(.ty_path, start_tok, start_tok, self.pos);
    }
};
