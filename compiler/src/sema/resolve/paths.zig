const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const SymId = @import("scopes.zig").SymId;
const FileId = @import("scopes.zig").FileId;
const NodeIndex = @import("scopes.zig").NodeIndex;
const ItemId = @import("scopes.zig").ItemId;
const ScopeId = @import("scopes.zig").ScopeId;
const ResolveResult = @import("scopes.zig").ResolveResult;

// Follow each alias in its declaration scope. A temporary self edge
// stops cycles. Only paths ending in a nominal type share method tables.
pub fn resolveAliases(gpa: Allocator, ws: *const workspace.Workspace, out: *ResolveResult) Allocator.Error!void {
    const kinds = out.items.items(.kind);
    const scopes = out.items.items(.scope);
    const file_ids = out.items.items(.file_id);
    const ast_nodes = out.items.items(.ast_node);
    var chain: std.ArrayList(ItemId) = .empty;
    defer chain.deinit(gpa);
    for (kinds, 0..) |kind, id| {
        if (kind != .type_alias or out.items.items(.owner_type)[id] != .empty) continue;
        chain.clearRetainingCapacity();
        var item: ItemId = @intCast(id);
        while (kinds[item] == .type_alias) {
            const slot = try out.alias_owners.getOrPut(gpa, item);
            if (slot.found_existing) {
                item = slot.value_ptr.*;
                break;
            }
            slot.value_ptr.* = item;
            try chain.append(gpa, item);
            const file = file_ids[item];
            const ast = &ws.files.items(.ast)[file];
            var ty = ast.nodes.items(.rhs)[ast_nodes[item]];
            while (ty != parser.null_node and ast.nodes.items(.tag)[ty] == .ty_paren)
                ty = ast.nodes.items(.lhs)[ty];
            if (ty == parser.null_node or ast.nodes.items(.tag)[ty] != .ty_path) break;
            const path = implPath(ws, file, ty);
            const name = ws.interner.lookup(tokText(ws.files.items(.src)[file], &ws.files.items(.lexed)[file], path.head)) orelse break;
            item = out.pathType(ws, file, scopes[item], path.first, path.head, name, null) orelse break;
        }
        if (kinds[item] != .type_alias) {
            for (chain.items) |alias| out.alias_owners.getPtr(alias).?.* = item;
        }
    }
}
pub const io_error_owner = "std::io::Error";

pub const ImplOwner = union(enum) { item: ItemId, builtin: SymId };

pub fn implPath(ws: *const workspace.Workspace, file: FileId, ty: NodeIndex) struct { first: u32, head: u32 } {
    const ast = &ws.files.items(.ast)[file];
    const tags = ws.files.items(.lexed)[file].tokens.items(.tag);
    const start = ast.nodes.items(.lhs)[ty];
    const end = ast.nodes.items(.rhs)[ty];
    const first = start + @as(u32, @intFromBool(tags[start] == .colon_colon));
    var head = first;
    while (head + 2 < end and tags[head + 1] == .colon_colon and tags[head + 2] != .lt) head += 2;
    return .{ .first = first, .head = head };
}

// Resolve after imports settle. A qualified head must never bind to a
// same-named declaration in the impl's enclosing module.
pub fn implOwner(gpa: Allocator, ws: *workspace.Workspace, res: *const ResolveResult, file: FileId, scope: ScopeId, node: NodeIndex, name: SymId) !ImplOwner {
    const ast = &ws.files.items(.ast)[file];
    const lexed = &ws.files.items(.lexed)[file];
    const src = ws.files.items(.src)[file];
    var ty = ast.implInfo(node).self_ty;
    while (ty != parser.null_node) {
        switch (ast.nodes.items(.tag)[ty]) {
            .ty_ref, .ty_paren => ty = ast.nodes.items(.lhs)[ty],
            .ty_ptr => return .{ .builtin = name },
            else => break,
        }
    }
    if (ty != parser.null_node and ast.nodes.items(.tag)[ty] == .ty_path) {
        const path = implPath(ws, file, ty);
        const first = path.first;
        const head = path.head;
        if (head == first) {
            if (res.lookupBuiltinAlias(scope, name)) |alias| {
                if (std.mem.eql(u8, ws.interner.get(alias.namespace), "io") and std.mem.eql(u8, ws.interner.get(alias.name), "Error"))
                    return .{ .builtin = try ws.interner.intern(gpa, io_error_owner) };
                return .{ .builtin = alias.name };
            }
        } else if (std.mem.eql(u8, ws.interner.get(name), "Error") and std.mem.eql(u8, tokText(src, lexed, head - 2), "io") and
            (head == first + 2 or (head == first + 4 and std.mem.eql(u8, tokText(src, lexed, first), "std"))))
            return .{ .builtin = try ws.interner.intern(gpa, io_error_owner) };
        if (res.pathType(ws, file, scope, first, head, name, null)) |item| return .{ .item = item };
    }
    return .{ .builtin = name };
}

pub fn extractTypeHead(ws: *const workspace.Workspace, file_id: FileId, ty_node: NodeIndex) []const u8 {
    if (ty_node == parser.null_node) return "";
    const ast = &ws.files.items(.ast)[file_id];
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    switch (tags[ty_node]) {
        .ty_path => {
            // Find the last path segment identifier before any `<...>` generic args.
            const s = lhss[ty_node];
            const e = rhss[ty_node];
            var last_id: ?u32 = null;
            var angle: u32 = 0;
            var t = s;
            while (t < e and t < tok_tags.len) : (t += 1) {
                switch (tok_tags[t]) {
                    .lt => angle += 1,
                    .gt => {
                        if (angle > 0) angle -= 1;
                    },
                    .shr => {
                        angle = if (angle >= 2) angle - 2 else 0;
                    },
                    else => {
                        if (angle == 0 and (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self)) {
                            last_id = t;
                        }
                    },
                }
            }
            if (last_id) |id_tok| {
                return tokText(src, lexed, id_tok);
            }
            return "";
        },
        .ty_slice => {
            const elem = lhss[ty_node];
            if (elem != parser.null_node and tags[elem] == .ty_path and rhss[elem] == lhss[elem] + 1 and
                std.mem.eql(u8, tokText(src, lexed, lhss[elem]), "u8"))
                return "[u8]";
            return "slice";
        },
        .ty_ptr => {
            const qualifier = ast.nodes.items(.main_tok)[ty_node] + 1;
            return if (qualifier < tok_tags.len and tok_tags[qualifier] == .kw_mut) "*mut" else "*const";
        },
        .ty_ref, .ty_paren => return extractTypeHead(ws, file_id, lhss[ty_node]),
        else => return "",
    }
}

pub inline fn tokText(src: []const u8, lexed: *const lexer.LexResult, tok_idx: u32) []const u8 {
    if (tok_idx >= lexed.tokens.len) return "";
    return lexed.slice(src, tok_idx);
}
