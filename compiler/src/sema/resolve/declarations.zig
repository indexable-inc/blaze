const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const FileId = @import("scopes.zig").FileId;
const NodeIndex = @import("scopes.zig").NodeIndex;
const ScopeId = @import("scopes.zig").ScopeId;
const ItemKind = @import("scopes.zig").ItemKind;
const LocalName = @import("parallel.zig").LocalName;
const Extraction = @import("parallel.zig").Extraction;
const extractTypeHead = @import("paths.zig").extractTypeHead;
const tokText = @import("paths.zig").tokText;
const virtualSignature = @import("traits.zig").virtualSignature;

// The parser appends each block after its children. Visit blocks in reverse
// so a function's module scope is known before any nested item is registered.
// Only the block owns these names, never the module or workspace maps.
pub fn collectBlockItems(gpa: Allocator, ws: *const workspace.Workspace, out: *Extraction, fi: FileId) Allocator.Error!void {
    const ast = &ws.files.items(.ast)[fi];
    const tags = ast.nodes.items(.tag);
    if (std.mem.indexOfScalar(u8, std.mem.sliceAsBytes(tags), @backingInt(parser.NodeTag.stmt_item)) == null) return;
    const toks = ast.nodes.items(.main_tok);
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    var bodies: std.AutoHashMapUnmanaged(NodeIndex, ScopeId) = .empty;
    defer bodies.deinit(gpa);
    try bodies.ensureTotalCapacity(gpa, @intCast(out.decls.items.len));
    var work: std.ArrayList(NodeIndex) = .empty;
    defer work.deinit(gpa);
    for (out.decls.items) |d| {
        if (d.kind == .fn_def or d.kind == .method_def) {
            const body = ast.fnInfo(d.node).body;
            if (body != parser.null_node) try bodies.put(gpa, body, d.scope);
        } else if (d.kind == .const_def or d.kind == .static_def) {
            const init_node = rhs[d.node];
            if (init_node == parser.null_node) continue;
            work.clearRetainingCapacity();
            try work.append(gpa, init_node);
            while (work.pop()) |n| {
                if (n == parser.null_node or n >= tags.len) continue;
                switch (tags[n]) {
                    .expr_block => try bodies.put(gpa, n, d.scope),
                    .expr_closure, .expr_struct_field, .expr_let_cond => try work.append(gpa, rhs[n]),
                    .expr_match_arm => {
                        if (ast.match_arm_guards.get(n)) |guard| try work.append(gpa, guard);
                        try work.append(gpa, rhs[n]);
                    },
                    .expr_call, .expr_method_call => {
                        try work.append(gpa, lhs[n]);
                        for (ast.callArgs(n)) |arg| try work.append(gpa, arg);
                    },
                    .expr_tuple, .expr_array, .expr_struct_lit, .expr_if, .expr_match => {
                        if (lhs[n] <= rhs[n] and rhs[n] <= ast.extra_data.items.len) {
                            for (ast.extra_data.items[lhs[n]..rhs[n]]) |ch| try work.append(gpa, ch);
                        }
                    },
                    .expr_for => {
                        const parts = ast.extra_data.items[lhs[n]..rhs[n]];
                        try work.appendSlice(gpa, parts[1..]); // Skip the pattern.
                    },
                    .expr_unary, .expr_paren, .expr_cast, .expr_field, .expr_unsafe_block, .expr_const_block, .expr_try_block, .expr_try, .expr_async_block, .expr_await, .expr_loop, .expr_return, .expr_break => try work.append(gpa, lhs[n]),
                    .expr_binary, .expr_array_repeat, .expr_index, .expr_range, .expr_assign, .expr_while => {
                        try work.append(gpa, lhs[n]);
                        try work.append(gpa, rhs[n]);
                    },
                    else => {},
                }
            }
        }
    }
    var active: ?struct { node: NodeIndex, scope: ScopeId } = null;
    var ancestors: std.ArrayList(NodeIndex) = .empty;
    defer ancestors.deinit(gpa);
    var cursor = tags.len;
    // Skip runs of non-block AST nodes without branching per node.
    const TagVec = @Vector(16, u8);
    while (cursor > 0) {
        if (cursor >= 16) {
            const chunk: TagVec = std.mem.sliceAsBytes(tags)[cursor - 16 ..][0..16].*;
            const matches: u16 = @bitCast(chunk == @as(TagVec, @splat(@backingInt(parser.NodeTag.expr_block))));
            if (matches == 0) {
                cursor -= 16;
                continue;
            }
            cursor -= if (@import("builtin").cpu.arch.endian() == .little) @clz(matches) else @ctz(matches);
        }
        cursor -= 1;
        if (tags[cursor] != .expr_block) continue;
        const block: NodeIndex = @intCast(cursor);
        if (bodies.get(block)) |scope| {
            active = .{ .node = block, .scope = scope };
            ancestors.clearRetainingCapacity();
        }
        const body = active orelse continue;
        if (toks[block] < toks[body.node]) {
            active = null;
            continue;
        }
        // Reverse postorder visits later siblings first. Crossing an opening
        // brace leaves that sibling and returns to its enclosing block.
        while (ancestors.getLastOrNull()) |last| {
            if (toks[last] < toks[block]) break;
            _ = ancestors.pop();
        }
        const before = out.decls.items.len;
        for (ast.extra_data.items[lhs[block]..rhs[block]]) |stmt| {
            if (tags[stmt] != .stmt_item) continue;
            const node = lhs[stmt];
            if (node == parser.null_node or ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            if (tags[node] == .item_foreign_mod or tags[node] == .item_impl) {
                const first = out.decls.items.len;
                if (tags[node] == .item_impl) {
                    // Local impl bodies need signatures and borrow checks too.
                    // Keep their names in this block, out of module trait tables.
                    const info = ast.implInfo(node);
                    const owner = try out.record(gpa, extractTypeHead(ws, fi, info.self_ty));
                    const tr = try out.record(gpa, extractTypeHead(ws, fi, info.trait_ty));
                    try collectItems(gpa, ws, out, fi, body.scope, owner, tr, false, node, info.members);
                } else try collectItems(gpa, ws, out, fi, body.scope, .empty, .empty, false, null, &.{node});
                for (out.decls.items[first..]) |*decl| {
                    decl.block = block;
                    decl.parent_block = ancestors.getLastOrNull() orelse parser.null_node;
                }
                continue;
            }
            const kind: ItemKind = switch (tags[node]) {
                .item_fn => .fn_def,
                .item_const => .const_def,
                .item_static => .static_def,
                .item_struct => .struct_def,
                .item_enum => .enum_def,
                else => continue,
            };
            var name_tok = if (kind == .fn_def) ast.fnInfo(node).name_tok else toks[node] + 1;
            const tok_tags = ws.files.items(.lexed)[fi].tokens.items(.tag);
            if (kind == .static_def and name_tok < tok_tags.len and tok_tags[name_tok] == .kw_mut) name_tok += 1;
            const name = tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], name_tok);
            try out.decls.append(gpa, .{
                .kind = kind,
                .derives = if (kind == .struct_def or kind == .enum_def) ast.derive_flags.get(node) else null,
                .name = try out.record(gpa, name),
                .scope = body.scope,
                .node = node,
                .block = block,
                .parent_block = ancestors.getLastOrNull() orelse parser.null_node,
            });
        }
        if (out.decls.items.len != before) try ancestors.append(gpa, block);
    }
}

pub fn collectItems(
    gpa: Allocator,
    ws: *const workspace.Workspace,
    out: *Extraction,
    file_id: FileId,
    scope: ScopeId,
    owner_type: LocalName,
    trait_name: LocalName,
    in_trait_def: bool,
    impl_node: ?NodeIndex,
    item_nodes: []const NodeIndex,
) Allocator.Error!void {
    const ast = &ws.files.items(.ast)[file_id];
    const disabled = ast.cfg_disabled_nodes.count() != 0;
    const skip_tests = !ws.include_tests and ast.cfg_test_nodes.count() != 0;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const toks = ast.nodes.items(.main_tok);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);
    for (item_nodes) |node| {
        if ((disabled and ast.cfg_disabled_nodes.contains(node)) or (skip_tests and ast.cfg_test_nodes.contains(node))) continue;

        switch (tags[node]) {
            .item_impl => {
                const cached = if (out.cached) |idx| idx.implInfo(node) else null;
                const info = if (cached) |c| c.info else ast.implInfo(node);
                const owner = try out.record(gpa, if (cached) |c| c.owner else extractTypeHead(ws, file_id, info.self_ty));
                const trait = try out.record(gpa, if (cached) |c| c.trait else extractTypeHead(ws, file_id, info.trait_ty));
                if (ast.named_impls.get(node)) |name| {
                    try out.named.append(gpa, .{ .name = try out.record(gpa, tokText(src, lexed, name)), .trait = trait, .node = node, .scope = scope });
                    try collectItems(gpa, ws, out, file_id, scope, owner, trait, false, node, info.members);
                    continue;
                }
                const param = if (owner == .empty) null else selfParamToken(ws, file_id, node, info.self_ty, out.names.items[@backingInt(owner) - 1]);
                const blanket = param != null and tags[info.self_ty] == .ty_ref;
                // Reference impls dispatch on the leading bound of the
                // referent, inline or in a where predicate.
                var bound: ?LocalName = null;
                if (param) |p| {
                    const parameter = if (blanket) lhss[info.self_ty] else info.self_ty;
                    if (trait != .empty and tags[parameter] == .ty_path and
                        rhss[parameter] == lhss[parameter] + 1 and (blanket or tok_tags[rhss[parameter]] == .l_brace))
                    {
                        var t = p + 1;
                        const end = rhss[parameter];
                        if (blanket and tok_tags[t] != .colon and tok_tags[end] == .kw_where) {
                            var pred = end + 1;
                            while (pred + 1 < tok_tags.len and tok_tags[pred] != .l_brace) : (pred += 1) {
                                if ((tok_tags[pred - 1] == .kw_where or tok_tags[pred - 1] == .comma) and
                                    tok_tags[pred] == .ident and tok_tags[pred + 1] == .colon and
                                    std.mem.eql(u8, tokText(src, lexed, pred), tokText(src, lexed, p)))
                                {
                                    t = pred + 1;
                                    break;
                                }
                            }
                        }
                        var path: LocalName = .empty;
                        if (tok_tags[t] == .colon) {
                            t += 1;
                            while (t < tok_tags.len) {
                                if (tok_tags[t] == .question and t + 1 < tok_tags.len and tok_tags[t + 1] == .ident) {
                                    t += 2;
                                } else if (tok_tags[t] == .lifetime) {
                                    t += 1;
                                } else break;
                                if (t < tok_tags.len and tok_tags[t] == .plus) t += 1 else break;
                            }
                            if (t < tok_tags.len and tok_tags[t] == .ident) {
                                while (t + 2 < tok_tags.len and tok_tags[t + 1] == .colon_colon and tok_tags[t + 2] == .ident) t += 2;
                                path = try out.record(gpa, tokText(src, lexed, t));
                                t += 1;
                            }
                        }
                        while (!blanket and tok_tags[t] == .plus and tok_tags[t + 1] == .ident) {
                            const marker = tokText(src, lexed, t + 1);
                            if (!std.mem.eql(u8, marker, "Send") and !std.mem.eql(u8, marker, "Sync") and
                                !std.mem.eql(u8, marker, "Debug") and !std.mem.eql(u8, marker, "UnwindSafe") and
                                !std.mem.eql(u8, marker, "RefUnwindSafe")) break;
                            t += 2;
                        }
                        if (blanket or (tok_tags[t] == .gt and tok_tags[t + 1] != .bang)) bound = path;
                    }
                }
                if (trait != .empty) try out.impls.append(gpa, .{ .owner = owner, .trait = trait, .blanket = blanket, .bound = bound, .node = node, .scope = scope });
                if (owner != .empty and (!blanket or trait != .empty)) {
                    const start = out.decls.items.len;
                    try collectItems(gpa, ws, out, file_id, scope, owner, trait, false, node, info.members);
                    if (blanket or bound != null) {
                        for (out.decls.items[start..]) |*decl| {
                            decl.is_blanket = true;
                            decl.is_ref_blanket = blanket;
                            decl.bounded_member = (bound orelse .empty) != .empty;
                        }
                    }
                }
            },
            .item_fn => {
                const info = ast.fnInfo(node);
                const cached_name = if (out.cached) |idx| idx.methodName(node) else null;
                const bytes = cached_name orelse tokText(src, lexed, info.name_tok);
                if (in_trait_def) out.trait_methods += 1 else if (trait_name != .empty) out.method_nodes += 1;
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (owner_type != .empty) .method_def else .fn_def,
                    .owner = owner_type,
                    .trait = trait_name,
                    .in_trait = in_trait_def,
                    .virtual = in_trait_def and info.params.len != 0 and lhss[info.params[0]] == parser.null_node and virtualSignature(ws, file_id, info.name_tok),
                    .impl_node = impl_node orelse parser.null_node,
                    .name = try out.record(gpa, bytes),
                });
            },
            .item_struct, .item_union, .item_enum, .item_trait, .item_mod => {
                const kw = toks[node];
                const name = try out.record(gpa, tokText(src, lexed, if (kw + 1 < tok_tags.len) kw + 1 else kw));
                const kind: ItemKind = switch (tags[node]) {
                    .item_struct => .struct_def,
                    .item_union => .union_def,
                    .item_enum => .enum_def,
                    .item_trait => .trait_def,
                    .item_mod => .module,
                    else => unreachable,
                };
                const child = if (kind == .module and rhss[node] == parser.null_node) ws.lookupModFile(file_id, node) else null;
                try out.decls.append(gpa, .{
                    .kind = kind,
                    .node = node,
                    .scope = scope,
                    .name = name,
                    .child = child orelse workspace.NONE,
                    .derives = if (kind == .module or kind == .trait_def) null else ast.derive_flags.get(node),
                });
                if (kind == .module and child == null) {
                    out.scopes += 1;
                    if (rhss[node] != parser.null_node) try collectItems(gpa, ws, out, file_id, out.scopes, .empty, .empty, false, null, ast.extra_data.items[lhss[node]..rhss[node]]);
                } else if (kind == .trait_def) try collectItems(gpa, ws, out, file_id, scope, name, name, true, null, ast.extra_data.items[lhss[node]..rhss[node]]);
            },
            .item_type_alias, .item_const, .item_static => {
                var tok = lhss[node];
                if (tags[node] != .item_type_alias) {
                    tok = toks[node] + 1;
                    if (tok < tok_tags.len and tok_tags[tok] == .kw_mut) tok += 1;
                }
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (tags[node] == .item_type_alias) .type_alias else if (tags[node] == .item_const) .const_def else .static_def,
                    .owner = owner_type,
                    .trait = trait_name,
                    .in_trait = in_trait_def,
                    .impl_node = impl_node orelse parser.null_node,
                    .name = try out.record(gpa, tokText(src, lexed, tok)),
                });
            },
            .item_extern_crate, .item_use => {
                if (!out.has_glob and tags[node] == .item_use and lhss[node] < rhss[node] and rhss[node] <= tok_tags.len)
                    out.has_glob = std.mem.indexOfScalar(lexer.TokenTag, tok_tags[lhss[node]..rhss[node]], .star) != null;
                try out.imports.append(gpa, .{
                    .item = @intCast(out.decls.items.len),
                    .start = lhss[node],
                    .end = rhss[node],
                });
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (tags[node] == .item_use) .use_import else .extern_crate,
                    .name = if (tags[node] == .item_use) .empty else try out.record(gpa, tokText(src, lexed, lhss[node])),
                });
            },
            .item_foreign_mod => {
                const first = out.decls.items.len;
                try collectItems(gpa, ws, out, file_id, scope, .empty, .empty, false, null, ast.extra_data.items[lhss[node]..rhss[node]]);
                for (out.decls.items[first..]) |*decl| decl.is_foreign = true;
            },
            else => {},
        }
    }
}

pub fn selfParamToken(
    ws: *const workspace.Workspace,
    file_id: FileId,
    impl_node: NodeIndex,
    self_ty_node: NodeIndex,
    self_name: []const u8,
) ?u32 {
    if (self_ty_node == parser.null_node) return null;
    const ast = &ws.files.items(.ast)[file_id];
    if (ast.nodes.items(.tag)[self_ty_node] != .ty_ref and ast.nodes.items(.tag)[self_ty_node] != .ty_path) return null;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    const impl_tok = ast.nodes.items(.main_tok)[impl_node];
    if (impl_tok + 1 >= tok_tags.len or tok_tags[impl_tok + 1] != .lt) return null;

    var t = impl_tok + 2;
    var depth: u32 = 1;
    while (t < tok_tags.len and depth > 0) : (t += 1) {
        switch (tok_tags[t]) {
            .lt => depth += 1,
            .gt => depth -= 1,
            .shr => depth = if (depth >= 2) depth - 2 else 0,
            else => {
                if (depth == 1 and tok_tags[t] == .ident and std.mem.eql(u8, tokText(src, lexed, t), self_name)) {
                    // Check if preceded by `<` or `,` (generic type parameter name, not a bound after `:`).
                    if (t > 0 and (tok_tags[t - 1] == .lt or tok_tags[t - 1] == .comma)) return t;
                }
            },
        }
    }
    return null;
}
