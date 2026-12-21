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
const macro = @import("../macro/mod.zig");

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
    ty_via, // lhs: base type, main_tok: via, rhs: witness path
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
    unexpanded: bool = false,

    pub fn any(self: DeriveFlags) bool {
        return @as(u8, @bitCast(self)) != 0;
    }
};

pub const Repr = struct {
    pub const Integer = enum { u8, u16, u32, u64, usize, i8, i16, i32, i64, isize };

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
    named_impls: std.AutoHashMapUnmanaged(NodeIndex, u32) = .empty,
    /// Includes occurrences in balanced generic argument spans.
    witness_scopes: std.AutoHashMapUnmanaged(u32, [2]u32) = .empty,
    impl_capabilities: std.AutoHashMapUnmanaged(NodeIndex, u32) = .empty,
    via_tokens: std.AutoHashMapUnmanaged(u32, void) = .empty,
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

    pub fn retainCfg(self: *Ast, gpa: Allocator, env: *const macro.CfgEnv) Allocator.Error!void {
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
        self.named_impls.deinit(gpa);
        self.witness_scopes.deinit(gpa);
        self.impl_capabilities.deinit(gpa);
        self.via_tokens.deinit(gpa);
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
        name_tok: ?u32 = null,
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
            .name_tok = self.named_impls.get(node),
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
