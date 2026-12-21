const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser.zig");
const workspace = @import("../workspace.zig");
const resolve = @import("../resolve.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const ItemId = types_mod.ItemId;
const FileId = types_mod.FileId;
const NodeIndex = types_mod.NodeIndex;
const TypeId = types_mod.TypeId;
const TY_VOID = types_mod.TY_VOID;
const TY_ERROR = types_mod.TY_ERROR;
const StructId = types_mod.StructId;
const EnumId = types_mod.EnumId;
const unitEnumType = types_mod.unitEnumType;
const TypeSubst = types_mod.TypeSubst;
const FnSig = types_mod.FnSig;
const intern_mod = @import("intern.zig");
const recordError = intern_mod.recordError;
const internRaw = intern_mod.internRaw;
const rehash = intern_mod.rehash;
const context_mod = @import("context.zig");
const SignatureName = context_mod.SignatureName;
const TypeContext = context_mod.TypeContext;
const nodes_mod = @import("nodes.zig");
const resolveTypeNodeWithSubst = nodes_mod.resolveTypeNodeWithSubst;
const resolveTypePathTokens = nodes_mod.resolveTypePathTokens;
const generics_mod = @import("generics.zig");
const extractFnGenericParams = generics_mod.extractFnGenericParams;
const extractImplGenericParams = generics_mod.extractImplGenericParams;
const constants_mod = @import("constants.zig");
const evalConstU64 = constants_mod.evalConstU64;

/// Runs full workspace type registration, layout calculation, and signature checking
/// in Kahn topological order.
pub fn checkWorkspace(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
) !TypeContext {
    var ctx = try TypeContext.init(gpa);
    errdefer ctx.deinit(gpa);

    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);

    // Count compact kind tags before touching the per-file ASTs.
    var functions: u32 = 0;
    var structs: u32 = 0;
    var enums: u32 = 0;
    var aliases: u32 = 0;
    for (kinds) |kind| switch (kind) {
        .fn_def, .method_def => functions += 1,
        .struct_def, .union_def => structs += 1,
        .enum_def => enums += 1,
        .type_alias => aliases += 1,
        else => {},
    };
    ctx.fn_sigs.rows = try gpa.alloc(?FnSig, kinds.len);
    @memset(ctx.fn_sigs.rows, null);
    try ctx.fn_params.ensureTotalCapacity(gpa, @as(usize, functions) * 2);
    try ctx.structs.ensureTotalCapacity(gpa, structs);
    try ctx.enums.ensureTotalCapacity(gpa, enums);
    try ctx.item_to_type.ensureTotalCapacity(gpa, structs + enums + aliases);
    const type_count = ctx.types.len + structs + enums + functions / 4;
    try ctx.types.ensureTotalCapacity(gpa, type_count);
    if (type_count * 10 >= ctx.slots.len * 7) try rehash(&ctx, gpa, type_count * 2);

    var field_count: usize = 0;
    var variant_count: usize = 0;
    // Pass 1: Pre-declare all struct and enum TypeIds so mutually recursive types resolve cleanly.
    for (res.topo_order.items) |item_id| {
        switch (kinds[item_id]) {
            .struct_def, .union_def => {
                const sid: StructId = @intCast(ctx.structs.len);
                const fi = file_ids[item_id];
                const node = ast_nodes[item_id];
                const ast = &ws.files.items(.ast)[fi];
                field_count += ast.nodes.items(.rhs)[node] - ast.nodes.items(.lhs)[node];
                const repr = ast.reprs.get(node) orelse parser.Repr{};
                ctx.structs.appendAssumeCapacity(.{
                    .item_id = item_id,
                    .name = names[item_id],
                    .is_union = kinds[item_id] == .union_def,
                    .is_tuple = false,
                    .is_repr_c = repr.is_c,
                    .field_start = 0,
                    .field_len = 0,
                    .size = 0,
                    .@"align" = repr.min_align,
                    .layout_state = .unpublished,
                });
                const tid = try internRaw(&ctx, gpa, .struct_ty, sid, 0);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, tid);
            },
            .enum_def => {
                const eid: EnumId = @intCast(ctx.enums.len);
                const fi = file_ids[item_id];
                const node = ast_nodes[item_id];
                const ast = &ws.files.items(.ast)[fi];
                variant_count += ast.nodes.items(.rhs)[node] - ast.nodes.items(.lhs)[node];
                ctx.enums.appendAssumeCapacity(.{
                    .item_id = item_id,
                    .name = names[item_id],
                    .variant_start = 0,
                    .variant_count = 0,
                    .has_payload = false,
                    .unit_ty = unitEnumType(ast.reprs.get(node) orelse parser.Repr{}),
                    .default_variant_idx = 0,
                    .size = 8,
                    .@"align" = 8,
                    .layout_state = .unpublished,
                });
                const tid = try internRaw(&ctx, gpa, .enum_ty, eid, 0);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, tid);
            },
            else => {},
        }
    }

    // Generic instantiations append and populate their own rows during resolution.
    const declared_structs = ctx.structs.len;
    const declared_enums = ctx.enums.len;
    try ctx.fields.ensureTotalCapacity(gpa, field_count);
    try ctx.enum_variants.ensureTotalCapacity(gpa, variant_count);

    // Pass 2: Resolve type aliases.
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] == .type_alias) {
            const fi = file_ids[item_id];
            const node = ast_nodes[item_id];
            const ast = &ws.files.items(.ast)[fi];
            const target_node = ast.nodes.items(.rhs)[node];
            if (target_node != parser.null_node) {
                var alias_subst = TypeSubst{};
                alias_subst.setItemScope(res, item_id);
                const target_ty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, target_node, &alias_subst);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, target_ty);
            }
        }
    }

    // Pass 3: Resolve struct fields & compute exact layouts.
    for (0..declared_structs) |sid_usize| {
        const sid: StructId = @intCast(sid_usize);
        const item_id = ctx.structs.items(.item_id)[sid];
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const src = ws.files.items(.src)[fi];
        var owner = TypeSubst{ .self_ty = ctx.item_to_type.get(item_id) orelse TY_ERROR, .self_owner_sym = names[item_id] };
        owner.setItemScope(res, item_id);

        const span_s = ast.nodes.items(.lhs)[node];
        const span_e = ast.nodes.items(.rhs)[node];
        const field_nodes = ast.extra_data.items[span_s..span_e];

        var enabled_fields: usize = 0;
        for (field_nodes) |fn_node| {
            if (!ast.cfg_disabled_nodes.contains(fn_node)) enabled_fields += 1;
        }
        const f_start: u32 = @intCast(ctx.fields.len);
        try ctx.fields.resize(gpa, ctx.fields.len + enabled_fields);
        var is_tuple = false;
        var field_idx: usize = f_start;
        for (field_nodes) |fn_node| {
            if (ast.cfg_disabled_nodes.contains(fn_node)) continue;
            const f_lhs = ast.nodes.items(.lhs)[fn_node];
            const f_rhs = ast.nodes.items(.rhs)[fn_node];
            const f_name: SymId = if (f_lhs == parser.null_node) blk: {
                is_tuple = true;
                break :blk .empty;
            } else try ws.interner.intern(gpa, resolve.tokText(src, lexed, f_lhs));
            const f_ty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, f_rhs, &owner);
            ctx.fields.set(field_idx, .{
                .name = f_name,
                .ty = f_ty,
                .offset = 0,
                .size = 0,
                .@"align" = 1,
            });
            field_idx += 1;
        }
        ctx.structs.items(.is_tuple)[sid] = is_tuple;
        ctx.structs.items(.field_start)[sid] = f_start;
        ctx.structs.items(.field_len)[sid] = @intCast(enabled_fields);
        ctx.structs.items(.layout_state)[sid] = .pending;
    }

    // Pass 3b: Resolve enum variant names, discriminants, payload types, and layouts.
    for (0..declared_enums) |eid_usize| {
        const eid: EnumId = @intCast(eid_usize);
        const item_id = ctx.enums.items(.item_id)[eid];
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const src = ws.files.items(.src)[fi];
        var owner = TypeSubst{ .self_ty = ctx.item_to_type.get(item_id) orelse TY_ERROR, .self_owner_sym = names[item_id] };
        owner.setItemScope(res, item_id);

        const span_s = ast.nodes.items(.lhs)[node];
        const span_e = ast.nodes.items(.rhs)[node];
        const var_nodes = ast.extra_data.items[span_s..span_e];

        var enabled_vars: usize = 0;
        for (var_nodes) |vnode| {
            if (!ast.cfg_disabled_nodes.contains(vnode)) enabled_vars += 1;
        }
        // Reserve contiguous rows before resolving payloads can instantiate nested enums.
        const v_start: u32 = @intCast(ctx.enum_variants.len);
        try ctx.enum_variants.resize(gpa, ctx.enum_variants.len + enabled_vars);
        var next_discr: u64 = 0;
        var v_rel_idx: usize = 0;
        for (var_nodes) |vnode| {
            if (ast.cfg_disabled_nodes.contains(vnode)) continue;
            const vtok = ast.nodes.items(.main_tok)[vnode];
            const discr_node = ast.nodes.items(.rhs)[vnode];
            const vname = try ws.interner.intern(gpa, resolve.tokText(src, lexed, vtok));
            if (ast.default_nodes.contains(vnode)) {
                ctx.enums.items(.default_variant_idx)[eid] = @intCast(v_rel_idx);
            }
            if (discr_node != parser.null_node) {
                if (evalConstU64(ws, res, &ctx, fi, discr_node, &owner, 0)) |dv| {
                    next_discr = dv;
                } else {
                    try recordError(&ctx, gpa, ws, fi, vtok, "enum_discriminant", "cannot evaluate enum discriminant");
                }
            }
            const p_start: u32 = @intCast(ctx.enum_payload_tys.items.len);
            const p_nodes = ast.enumVariantPayloads(vnode);
            const f_names_opt = ast.enumVariantFieldNames(vnode);
            var enabled_payloads: usize = 0;
            for (p_nodes) |ptn| {
                if (!ast.cfg_disabled_nodes.contains(ptn)) enabled_payloads += 1;
            }
            try ctx.enum_payload_tys.resize(gpa, p_start + enabled_payloads);
            try ctx.enum_payload_field_names.resize(gpa, p_start + enabled_payloads);
            var out_pidx: usize = 0;
            for (p_nodes, 0..) |ptn, pidx| {
                if (ast.cfg_disabled_nodes.contains(ptn)) continue;
                const pty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, ptn, &owner);
                ctx.enum_payload_tys.items[p_start + out_pidx] = pty;
                const fn_sym: SymId = if (f_names_opt) |fns|
                    if (pidx < fns.len) try ws.interner.intern(gpa, resolve.tokText(src, lexed, fns[pidx])) else .empty
                else
                    .empty;
                ctx.enum_payload_field_names.items[p_start + out_pidx] = fn_sym;
                out_pidx += 1;
            }
            ctx.enum_variants.set(v_start + v_rel_idx, .{
                .name = vname,
                .discr = next_discr,
                .payload_start = p_start,
                .payload_len = @intCast(enabled_payloads),
                .is_struct = f_names_opt != null,
            });
            next_discr +%= 1;
            v_rel_idx += 1;
        }
        ctx.enums.items(.variant_start)[eid] = v_start;
        ctx.enums.items(.variant_count)[eid] = @intCast(enabled_vars);
        ctx.enums.items(.layout_state)[eid] = .pending;
    }

    for (0..declared_enums) |eid_usize| {
        if (ctx.enums.items(.layout_state)[eid_usize] == .done) continue;
        const item_id = ctx.enums.items(.item_id)[eid_usize];
        if (ctx.item_to_type.get(item_id)) |tid| {
            _ = ctx.layoutOf(tid);
        }
    }

    for (0..declared_structs) |sid_usize| {
        if (ctx.structs.items(.layout_state)[sid_usize] == .done) continue;
        const item_id = ctx.structs.items(.item_id)[sid_usize];
        if (ctx.item_to_type.get(item_id)) |tid| {
            _ = ctx.layoutOf(tid);
        }
    }

    // Pass 4: Resolve function & method signatures in Kahn topological order.
    var signature_names: [256]SignatureName = undefined;
    if (functions >= 256) {
        @memset(&signature_names, .{});
        ctx.signature_names = &signature_names;
    }
    var self_sym: SymId = .empty;
    var last_impl: NodeIndex = parser.null_node;
    var last_file: ?FileId = null;
    var impl_bindings = ImplBindings{};
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] != .fn_def and kinds[item_id] != .method_def) continue;
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const tok_tags = lexed.tokens.items(.tag);

        ctx.signature_name = names[item_id];
        defer ctx.signature_name = .empty;

        // Two impls of the same declaration can have different Self types.
        const impl_node = res.items.items(.impl_node)[item_id];
        if (impl_node == parser.null_node or last_impl != impl_node or last_file != fi) {
            impl_bindings = try implSubst(gpa, ws, res, &ctx, item_id);
            last_impl = impl_node;
            last_file = fi;
        }
        // A method's type parameters shadow visible items even inside Option<N>.
        // Keep them out of the impl bindings shared with sibling methods.
        var subst = impl_bindings.subst;
        const declared = try extractFnGenericParams(gpa, ws, fi, node);
        for (declared.syms[0..declared.len], 0..) |sym, i| {
            if (declared.is_const[i]) continue;
            if (subst.len == subst.params.len) return error.TooManyParams;
            subst.add(sym, try ctx.internGenericParam(gpa, sym));
        }
        const self_ty = subst.self_ty;

        const finfo = ast.fnInfo(node);
        const p_start: u32 = @intCast(ctx.fn_params.items.len);

        ctx.collecting_inputs = .{};
        try ctx.fn_params.ensureUnusedCapacity(gpa, finfo.params.len);
        for (finfo.params) |pnode| {
            const p_tok = ast.nodes.items(.main_tok)[pnode];
            const p_lhs = ast.nodes.items(.lhs)[pnode];
            const p_rhs = ast.nodes.items(.rhs)[pnode];

            if (p_lhs == parser.null_node) {
                // `self`, `&self`, `&mut self`, `mut self`, or `...`
                if (p_tok < tok_tags.len and tok_tags[p_tok] == .dot_dot_dot) continue;
                var off = p_tok;
                var is_ref = false;
                var is_mut = false;
                if (off < tok_tags.len and tok_tags[off] == .amp) {
                    is_ref = true;
                    off += 1;
                    if (off < tok_tags.len and tok_tags[off] == .lifetime) off += 1;
                }
                if (off < tok_tags.len and tok_tags[off] == .kw_mut) {
                    is_mut = true;
                    off += 1;
                }
                if (self_sym == .empty) self_sym = try ws.interner.intern(gpa, "self");
                const p_ty: TypeId = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, p_rhs, &subst)
                else if (is_ref)
                    try ctx.internRef(gpa, self_ty, is_mut)
                else
                    self_ty;
                ctx.fn_params.appendAssumeCapacity(.{
                    .name = self_sym,
                    .ty = p_ty,
                    .is_self = true,
                    .self_is_ref = is_ref,
                    .self_is_mut = is_mut,
                });
            } else {
                const pname = try extractPatNameSym(gpa, ws, fi, p_lhs);
                const bound_hint = if (p_rhs != parser.null_node and ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) blk: {
                    const bound = ast.nodes.items(.lhs)[p_rhs];
                    if (bound == parser.null_node or ast.nodes.items(.tag)[bound] != .ty_path) break :blk TY_ERROR;
                    break :blk try resolveTypePathTokens(gpa, ws, res, &ctx, fi, ast.nodes.items(.lhs)[bound], ast.nodes.items(.rhs)[bound], &subst);
                } else TY_ERROR;
                const p_ty = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, p_rhs, &subst)
                else
                    try ctx.freshVar(gpa);
                ctx.fn_params.appendAssumeCapacity(.{
                    .name = pname,
                    .bound_hint = bound_hint,
                    .ty = p_ty,
                    .is_self = false,
                    .self_is_ref = false,
                    .self_is_mut = false,
                });
            }
        }

        const collected_inputs = ctx.collecting_inputs.?;
        ctx.collecting_inputs = null;
        if (collected_inputs.len > collected_inputs.syms.len) return error.TooManyParams;
        const inputs = try ctx.saveInputGenerics(gpa, collected_inputs.slice());
        const ret_ty: TypeId = if (finfo.ret_ty != parser.null_node)
            try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, finfo.ret_ty, &subst)
        else
            TY_VOID;

        ctx.fn_sigs.rows[item_id] = .{
            .item_id = item_id,
            .inputs = inputs,
            .param_start = p_start,
            .param_len = @intCast(ctx.fn_params.items.len - p_start),
            .ret_ty = ret_ty,
            .owner_type_id = self_ty,
            .fixed_alias = impl_bindings.fixed_alias,
        };
    }

    ctx.signature_names = &.{};
    return ctx;
}

const ImplBindings = struct { subst: TypeSubst = .{}, fixed_alias: bool = false };

fn implSubst(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, item: ItemId) error{ OutOfMemory, TooManyParams }!ImplBindings {
    const owner = res.items.items(.owner_type)[item];
    var subst = TypeSubst{ .self_owner_sym = owner };
    subst.setItemScope(res, item);
    const impl_node = res.items.items(.impl_node)[item];
    if (impl_node == parser.null_node) {
        if (owner != .empty) {
            if (res.scopedType(res.items.items(.scope)[item], owner) orelse res.lookupType(owner)) |decl|
                subst.self_ty = ctx.item_to_type.get(decl) orelse TY_ERROR;
        }
        return .{ .subst = subst };
    }

    const fi = res.items.items(.file_id)[item];
    const params = try extractImplGenericParams(gpa, ws, fi, impl_node);
    for (0..params.len) |i| {
        if (params.is_const[i]) continue;
        if (subst.len == subst.params.len) return error.TooManyParams;
        subst.add(params.syms[i], try ctx.internGenericParam(gpa, params.syms[i]));
    }
    const target = ws.files.items(.ast)[fi].implInfo(impl_node).self_ty;
    subst.self_ty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, target, &subst);
    return .{
        .subst = subst,
        .fixed_alias = params.len == 0 and res.alias_methods.contains(item) and subst.self_ty != TY_ERROR,
    };
}

pub fn extractPatNameSym(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, pat_node: NodeIndex) Allocator.Error!SymId {
    return extractPatNameInAst(&ws.files.items(.ast)[file_id], gpa, ws, file_id, pat_node);
}

pub fn extractPatNameInAst(ast: *const parser.Ast, gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, pat_node: NodeIndex) Allocator.Error!SymId {
    if (pat_node == parser.null_node) return .empty;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tag = ast.nodes.items(.tag)[pat_node];
    switch (tag) {
        .pat_ident => {
            const tok = ast.nodes.items(.main_tok)[pat_node];
            return ws.interner.intern(gpa, resolve.tokText(src, lexed, tok));
        },
        .pat_path => {
            const start = ast.nodes.items(.lhs)[pat_node];
            const end = ast.nodes.items(.rhs)[pat_node];
            if (end > start) {
                return ws.interner.intern(gpa, resolve.tokText(src, lexed, end - 1));
            }
            return .empty;
        },
        .pat_ref => return extractPatNameInAst(ast, gpa, ws, file_id, ast.nodes.items(.lhs)[pat_node]),
        else => return .empty,
    }
}
