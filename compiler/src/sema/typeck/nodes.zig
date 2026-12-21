const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const FileId = types_mod.FileId;
const NodeIndex = types_mod.NodeIndex;
const TypeId = types_mod.TypeId;
const TY_VOID = types_mod.TY_VOID;
const TY_NEVER = types_mod.TY_NEVER;
const TY_STR = types_mod.TY_STR;
const TY_ERROR = types_mod.TY_ERROR;
const TypeSubst = types_mod.TypeSubst;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;
const paths_mod = @import("paths.zig");
const resolveTypeTokensUncached = paths_mod.resolveTypeTokensUncached;
const constants_mod = @import("constants.zig");
const evalConstArrayLen = constants_mod.evalConstArrayLen;

pub fn resolveTypeNode(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    self_ty: TypeId,
) Allocator.Error!TypeId {
    const subst = TypeSubst{
        .self_ty = self_ty,
        .self_owner_sym = ctx.structNameSym(self_ty) orelse .empty,
    };
    return resolveTypeNodeWithSubst(gpa, ws, res, ctx, file_id, ty_node, &subst);
}

pub fn resolveTypeNodeWithSubst(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    return resolveTypeInAst(&ws.files.items(.ast)[file_id], gpa, ws, res, ctx, file_id, ty_node, subst);
}

pub fn resolveTypeInAst(
    ast: *const parser.Ast,
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    if (ty_node == parser.null_node) return TY_VOID;
    const lexed = &ws.files.items(.lexed)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    switch (tags[ty_node]) {
        .ty_never => return TY_NEVER,
        .ty_infer => return ctx.freshVar(gpa),
        .ty_paren => return resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst),
        .ty_ref => {
            const inner = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const is_mut = rhss[ty_node] == 1;
            const child = lhss[ty_node];
            if (inner == TY_STR and tags[child] == .ty_path and rhss[child] > lhss[child] and
                std.mem.eql(u8, resolve.tokText(ws.files.items(.src)[file_id], lexed, rhss[child] - 1), "Path"))
                return ctx.internPathRef(gpa, is_mut);
            return ctx.internRef(gpa, inner, is_mut);
        },
        .ty_ptr => {
            const inner = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const main_tok = ast.nodes.items(.main_tok)[ty_node];
            const is_mut = (main_tok + 1 < tok_tags.len and tok_tags[main_tok + 1] == .kw_mut);
            return ctx.internPtr(gpa, inner, is_mut);
        },
        .ty_slice => {
            const elem = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            return ctx.internSlice(gpa, elem);
        },
        .ty_array => {
            const elem = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const len_node = rhss[ty_node];
            const arr_len = try evalConstArrayLen(gpa, ast, ws, res, ctx, file_id, len_node, subst);
            return ctx.internArray(gpa, elem, arr_len);
        },
        .ty_tuple => {
            const s = lhss[ty_node];
            const e = rhss[ty_node];
            if (s == e) return TY_VOID;
            var elems: std.ArrayListUnmanaged(TypeId) = .empty;
            defer elems.deinit(gpa);
            for (ast.extra_data.items[s..e]) |en| {
                try elems.append(gpa, try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, en, subst));
            }
            return ctx.internTuple(gpa, elems.items);
        },
        .ty_fn_ptr => {
            const ret_ty = if (rhss[ty_node] != parser.null_node)
                try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, rhss[ty_node], subst)
            else
                TY_VOID;
            const params = lhss[ty_node];
            const inputs = ast.extra_data.items[lhss[params]..rhss[params]];
            const types = try gpa.alloc(TypeId, inputs.len);
            defer gpa.free(types);
            for (inputs, types) |input, *ty| {
                if (input == parser.null_node) return TY_ERROR;
                ty.* = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, input, subst);
            }
            return ctx.internFnPtr(gpa, ret_ty, types);
        },
        .ty_impl_trait, .ty_dyn_trait => {
            const bound = lhss[ty_node];
            if (bound == parser.null_node or tags[bound] != .ty_path) return TY_ERROR;
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, ast.nodes.items(.main_tok)[ty_node], rhss[bound], subst);
        },
        .ty_via => {
            const base = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const witness = rhss[ty_node];
            if (witness == parser.null_node or tags[witness] != .ty_path) return TY_ERROR;
            return @import("contextual.zig").apply(gpa, ws, res, ctx, file_id, subst.scope orelse res.file_scopes.items[file_id], base, ast.nodes.items(.main_tok)[ty_node], rhss[witness]);
        },
        .ty_path => {
            const start_tok = lhss[ty_node];
            const end_tok = rhss[ty_node];
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst);
        },
        else => return TY_ERROR,
    }
}

pub fn resolveTypePathTokens(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    start_tok: u32,
    end_tok: u32,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);

    if (start_tok >= end_tok or start_tok >= tok_tags.len) return TY_ERROR;

    if (end_tok - start_tok >= 3 and ws.files.items(.ast)[file_id].via_tokens.contains(end_tok - 2)) {
        const base = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok, end_tok - 2, subst);
        return @import("contextual.zig").apply(gpa, ws, res, ctx, file_id, subst.scope orelse res.file_scopes.items[file_id], base, end_tok - 2, end_tok);
    }
    if (tok_tags[start_tok] == .kw_impl) {
        var buf: [32]u8 = undefined;
        const name = std.fmt.bufPrint(&buf, "$impl{d}_{d}", .{ file_id, start_tok }) catch unreachable;
        if (ctx.collecting_inputs) |*inputs| {
            const sym = try ws.interner.intern(gpa, name);
            inputs.record(sym);
            return ctx.internGenericParam(gpa, sym);
        }
        if (ws.interner.lookup(name)) |sym| {
            if (subst.lookup(sym)) |ty| return ty;
        }
    }

    // A bare identifier can reuse its declaration across signatures in
    // one scope. Substitutions shadow it and must never enter the cache.
    if (ctx.signature_names.len != 0 and end_tok == start_tok + 1 and tok_tags[start_tok] == .ident and subst.aliases == null and subst.block == parser.null_node) {
        const name = resolve.tokText(src, lexed, start_tok);
        if (name.len == 0 or std.mem.eql(u8, name, "_")) return TY_ERROR;
        const scope = subst.scope orelse res.file_scopes.items[file_id];
        const slot = name.len *% 37 +% @as(usize, name[0]) *% 17 +% name[name.len - 1];
        const entry = &ctx.signature_names[slot % ctx.signature_names.len];
        const hit = std.mem.eql(u8, entry.name, name);
        const sym = if (hit) entry.sym else try ws.interner.intern(gpa, name);
        if (subst.lookup(sym)) |ty| return ty;
        const edition = ws.editionAt(file_id, start_tok);
        if (hit and entry.scope == scope and entry.edition == edition) return entry.ty;
        const ty = try resolveTypeTokensUncached(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst, sym);
        if (ty != TY_ERROR) entry.* = .{ .edition = edition, .name = name, .scope = scope, .ty = ty, .sym = sym };
        return ty;
    }
    return resolveTypeTokensUncached(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst, null);
}
