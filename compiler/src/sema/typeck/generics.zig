const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const ItemId = types_mod.ItemId;
const FileId = types_mod.FileId;
const NodeIndex = types_mod.NodeIndex;
const TypeId = types_mod.TypeId;
const TY_ERROR = types_mod.TY_ERROR;
const StructId = types_mod.StructId;
const EnumId = types_mod.EnumId;
const unitEnumType = types_mod.unitEnumType;
const GenericTypeKey = types_mod.GenericTypeKey;
const TypeSubst = types_mod.TypeSubst;
const FnParamSig = types_mod.FnParamSig;
const FnSig = types_mod.FnSig;
const builtins_mod = @import("builtins.zig");
const internWrappingType = builtins_mod.internWrappingType;
const intern_mod = @import("intern.zig");
const boundType = intern_mod.boundType;
const internChannelEndpoint = intern_mod.internChannelEndpoint;
const internRaw = intern_mod.internRaw;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;
const nodes_mod = @import("nodes.zig");
const resolveTypeNodeWithSubst = nodes_mod.resolveTypeNodeWithSubst;
const resolveTypePathTokens = nodes_mod.resolveTypePathTokens;
const constants_mod = @import("constants.zig");
const evalConstU64 = constants_mod.evalConstU64;
const parseRustInt = constants_mod.parseRustInt;

/// Return a half-open argument span. A final >> also closes the nested type.
pub fn nextGenericArg(tags: []const lexer.TokenTag, cursor: *u32, close: u32) ?[2]u32 {
    const start = cursor.*;
    if (start >= close or close >= tags.len) return null;
    var depth: u32 = 0;
    var i = start;
    while (i < close) : (i += 1) {
        switch (tags[i]) {
            .lt, .l_paren, .l_bracket, .l_brace => depth += 1,
            .gt, .r_paren, .r_bracket, .r_brace => depth -|= 1,
            .shr => depth -|= 2,
            .comma => if (depth == 0) break,
            else => {},
        }
    }
    cursor.* = i + 1;
    return .{ start, if (i == close and tags[i] == .shr) i + 1 else i };
}

pub const GenericParamList = struct {
    pub const max_params = TypeSubst.max_type_params + TypeSubst.max_const_params;

    defaults: [max_params]?struct { start: u32, end: u32 } = @splat(null),
    syms: [max_params]SymId = @splat(.empty),
    is_const: [max_params]bool = @splat(false),
    len: u8 = 0,
};

/// Extracts generic type & const parameter names `<A, N>` / `<const N: usize>` from an `item_fn` AST node.
pub fn extractFnGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, fn_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    const finfo = ast.fnInfo(fn_node);
    return extractGenericParamsAfterTok(gpa, ws, file_id, finfo.name_tok);
}

pub fn extractItemGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, item_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    const kw_tok = ast.nodes.items(.main_tok)[item_node];
    return extractGenericParamsAfterTok(gpa, ws, file_id, kw_tok + 1);
}

pub fn extractImplGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, impl_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    return extractGenericParamsAfterTok(gpa, ws, file_id, ast.nodes.items(.main_tok)[impl_node]);
}

fn extractGenericParamsAfterTok(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, name_tok: u32) Allocator.Error!GenericParamList {
    var out: GenericParamList = .{};
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    var t = name_tok + 1;
    if (t >= tok_tags.len or tok_tags[t] != .lt) return out;
    t += 1;
    var depth: u32 = 1;
    var expect_param = true;
    var next_is_const = false;
    var default_start: ?u32 = null;
    var groups: u32 = 0;
    while (t < tok_tags.len and depth > 0) : (t += 1) {
        const tag = tok_tags[t];
        switch (tag) {
            .l_paren, .l_bracket, .l_brace => groups += 1,
            .r_paren, .r_bracket, .r_brace => groups -|= 1,
            else => {},
        }
        if (groups != 0) continue;
        if (default_start) |begin| {
            // A final >> can close both the default and the parameter list.
            if ((depth == 1 and (tag == .comma or tag == .gt)) or (depth <= 2 and tag == .shr)) {
                out.defaults[out.len - 1] = .{ .start = begin, .end = t };
                default_start = null;
            }
        }
        switch (tok_tags[t]) {
            .lt => depth += 1,
            .gt => depth -= 1,
            .shr => depth = if (depth >= 2) depth - 2 else 0,
            .comma => {
                if (depth == 1) {
                    expect_param = true;
                    next_is_const = false;
                }
            },
            .colon, .eq => {
                if (depth == 1) {
                    if (tag == .eq and out.len != 0 and !expect_param and !out.is_const[out.len - 1]) default_start = t + 1;
                    expect_param = false;
                    next_is_const = false;
                }
            },
            .kw_const => {
                if (depth == 1 and expect_param) next_is_const = true;
            },
            .ident => {
                if (depth == 1 and expect_param and out.len < out.syms.len) {
                    out.syms[out.len] = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                    out.is_const[out.len] = next_is_const;
                    out.len += 1;
                    expect_param = false;
                    next_is_const = false;
                }
            },
            else => {},
        }
    }
    return out;
}

/// Instantiates a generic struct or enum `Foo<T, U, const N: usize>` with concrete type/const
/// arguments parsed from `[args_start..args_end)`. Returns `null` if the item has no generic params.
pub fn instantiateGenericTypeFromTokens(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    item_id: ItemId,
    call_file_id: FileId,
    args_start: u32,
    args_end: u32,
    outer_subst: *const TypeSubst,
) Allocator.Error!?TypeId {
    const kind = res.items.items(.kind)[item_id];
    if (kind != .struct_def and kind != .union_def and kind != .enum_def and kind != .type_alias) return null;
    const def_fi = res.items.items(.file_id)[item_id];
    const def_node = res.items.items(.ast_node)[item_id];
    const gparams = try extractItemGenericParams(gpa, ws, def_fi, def_node);
    // A forward alias may not have a cached item_to_type entry yet. Expand its
    // RHS in the declaring scope using the same depth bound as generic aliases.
    const pending_alias = kind == .type_alias and ctx.item_to_type.get(item_id) == null;
    if (gparams.len == 0 and !pending_alias) return null;

    const call_lexed = &ws.files.items(.lexed)[call_file_id];
    const call_src = ws.files.items(.src)[call_file_id];
    const tok_tags = call_lexed.tokens.items(.tag);

    // Split top-level comma-separated generic args (skipping lifetimes `'a`).
    var arg_starts: [GenericParamList.max_params]u32 = undefined;
    var arg_ends: [GenericParamList.max_params]u32 = undefined;
    var arg_len: usize = 0;
    var seg_s = args_start;
    var d: u32 = 0;
    var k = args_start;
    while (k < args_end and k < tok_tags.len) : (k += 1) {
        switch (tok_tags[k]) {
            .lt, .l_paren, .l_bracket => d += 1,
            .gt, .r_paren, .r_bracket => d -|= 1,
            .shr => d -|= 2,
            .comma => {
                if (d == 0) {
                    if (k > seg_s and tok_tags[seg_s] != .lifetime and arg_len < arg_starts.len) {
                        arg_starts[arg_len] = seg_s;
                        arg_ends[arg_len] = k;
                        arg_len += 1;
                    }
                    seg_s = k + 1;
                }
            },
            else => {},
        }
    }
    if (args_end > seg_s and seg_s < tok_tags.len and tok_tags[seg_s] != .lifetime and arg_len < arg_starts.len) {
        arg_starts[arg_len] = seg_s;
        arg_ends[arg_len] = args_end;
        arg_len += 1;
    }
    if (arg_len == 0 and gparams.defaults[0] == null and !pending_alias) return null;

    var key = GenericTypeKey{ .item_id = item_id };
    var item_subst = TypeSubst{
        .self_owner_sym = res.items.items(.name)[item_id],
    };
    var t_idx: usize = 0;
    var c_idx: usize = 0;
    for (0..@min(gparams.len, arg_len)) |gi| {
        const as = arg_starts[gi];
        const ae = arg_ends[gi];
        if (gparams.is_const[gi]) {
            var cval: u64 = 0;
            const txt = resolve.tokText(call_src, call_lexed, as);
            if (parseRustInt(txt)) |v| {
                cval = v;
            } else if (ws.interner.lookup(txt)) |csym| {
                if (outer_subst.lookupConst(csym)) |cv| {
                    cval = cv;
                } else if (res.lookupConst(csym)) |citem| {
                    const cfi = res.items.items(.file_id)[citem];
                    const cnode = res.items.items(.ast_node)[citem];
                    const init_e = ws.files.items(.ast)[cfi].nodes.items(.rhs)[cnode];
                    cval = evalConstU64(ws, res, ctx, cfi, init_e, outer_subst, 0) orelse 0;
                }
            }
            key.setConstArg(c_idx, cval);
            c_idx += 1;
            item_subst.addConst(gparams.syms[gi], cval);
        } else {
            const ty_arg = try resolveTypePathTokens(gpa, ws, res, ctx, call_file_id, as, ae, outer_subst);
            key.setTypeArg(t_idx, ty_arg);
            t_idx += 1;
            item_subst.add(gparams.syms[gi], ty_arg);
        }
    }

    if (kind == .type_alias or arg_len < gparams.len) {
        if (ctx.alias_depth >= 64) return TY_ERROR;
        ctx.alias_depth += 1;
        defer ctx.alias_depth -= 1;
        item_subst.setItemScope(res, item_id);
        var gi = arg_len;
        while (gi < gparams.len) : (gi += 1) {
            const span = gparams.defaults[gi] orelse continue;
            const default_ty = try resolveTypePathTokens(gpa, ws, res, ctx, def_fi, span.start, span.end, &item_subst);
            if (default_ty == TY_ERROR) return TY_ERROR;
            item_subst.add(gparams.syms[gi], default_ty);
            key.setTypeArg(t_idx, default_ty);
            t_idx += 1;
        }
        if (kind == .type_alias) {
            const target = ws.files.items(.ast)[def_fi].nodes.items(.rhs)[def_node];
            if (target == parser.null_node) return TY_ERROR;
            return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, target, &item_subst);
        }
    }

    return try instantiateGenericType(gpa, ws, res, ctx, key, item_subst);
}

/// Share one nominal type and layout for explicit and inferred generic arguments.
pub fn instantiateGenericType(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    key: GenericTypeKey,
    subst: TypeSubst,
) Allocator.Error!TypeId {
    if (ctx.lookupGeneric(key)) |cached| return cached;
    const item_id = key.item_id;
    const kind = res.items.items(.kind)[item_id];
    if (kind != .struct_def and kind != .union_def and kind != .enum_def) return TY_ERROR;
    const def_fi = res.items.items(.file_id)[item_id];
    const def_node = res.items.items(.ast_node)[item_id];
    var item_subst = subst;
    item_subst.setItemScope(res, item_id);

    const def_ast = &ws.files.items(.ast)[def_fi];
    const def_lexed = &ws.files.items(.lexed)[def_fi];
    const def_src = ws.files.items(.src)[def_fi];

    if (kind == .struct_def or kind == .union_def) {
        const repr = def_ast.reprs.get(def_node) orelse parser.Repr{};
        const sid: StructId = @intCast(ctx.structs.len);
        try ctx.appendStruct(gpa, .{
            .item_id = item_id,
            .name = res.items.items(.name)[item_id],
            .is_tuple = false,
            .is_union = kind == .union_def,
            .is_repr_c = repr.is_c,
            .field_start = 0,
            .field_len = 0,
            .size = 0,
            .@"align" = repr.min_align,
            .layout_state = .unpublished,
            .subst = item_subst,
        });
        const tid = try internRaw(ctx, gpa, .struct_ty, sid, 0);
        try ctx.generic_type_cache.put(gpa, key, tid);
        item_subst.self_ty = tid;
        ctx.structs.items(.subst)[sid] = item_subst;

        const span_s = def_ast.nodes.items(.lhs)[def_node];
        const span_e = def_ast.nodes.items(.rhs)[def_node];
        const field_nodes = def_ast.extra_data.items[span_s..span_e];
        var enabled_fields: usize = 0;
        for (field_nodes) |fn_node| {
            if (!def_ast.cfg_disabled_nodes.contains(fn_node)) enabled_fields += 1;
        }
        const f_start: u32 = @intCast(ctx.fields.len);
        try ctx.fields.resize(gpa, ctx.fields.len + enabled_fields);
        var is_tuple = false;
        var field_idx: usize = f_start;
        for (field_nodes) |fn_node| {
            if (def_ast.cfg_disabled_nodes.contains(fn_node)) continue;
            const f_lhs = def_ast.nodes.items(.lhs)[fn_node];
            const f_rhs = def_ast.nodes.items(.rhs)[fn_node];
            const f_name: SymId = if (f_lhs == parser.null_node) blk: {
                is_tuple = true;
                break :blk .empty;
            } else try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, f_lhs));
            const f_ty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, f_rhs, &item_subst);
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
        _ = ctx.layoutOf(tid);
        return tid;
    } else {
        const eid: EnumId = @intCast(ctx.enums.len);
        const span_s = def_ast.nodes.items(.lhs)[def_node];
        const span_e = def_ast.nodes.items(.rhs)[def_node];
        const var_nodes = def_ast.extra_data.items[span_s..span_e];
        try ctx.enums.append(gpa, .{
            .item_id = item_id,
            .name = res.items.items(.name)[item_id],
            .variant_start = 0,
            .variant_count = 0,
            .has_payload = false,
            .unit_ty = unitEnumType(def_ast.reprs.get(def_node) orelse parser.Repr{}),
            .default_variant_idx = 0,
            .size = 8,
            .@"align" = 8,
            .layout_state = .unpublished,
            .subst = item_subst,
        });
        const tid = try internRaw(ctx, gpa, .enum_ty, eid, 0);
        try ctx.generic_type_cache.put(gpa, key, tid);
        item_subst.self_ty = tid;
        ctx.enums.items(.subst)[eid] = item_subst;

        var enabled_vars: usize = 0;
        for (var_nodes) |vnode| {
            if (!def_ast.cfg_disabled_nodes.contains(vnode)) enabled_vars += 1;
        }
        // Reserve contiguous rows before resolving payloads can instantiate nested enums.
        const v_start: u32 = @intCast(ctx.enum_variants.len);
        try ctx.enum_variants.resize(gpa, ctx.enum_variants.len + enabled_vars);
        var next_discr: u64 = 0;
        var v_rel_idx: usize = 0;
        for (var_nodes) |vnode| {
            if (def_ast.cfg_disabled_nodes.contains(vnode)) continue;
            const vtok = def_ast.nodes.items(.main_tok)[vnode];
            const discr_node = def_ast.nodes.items(.rhs)[vnode];
            const vname = try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, vtok));
            if (def_ast.default_nodes.contains(vnode)) {
                ctx.enums.items(.default_variant_idx)[eid] = @intCast(v_rel_idx);
            }
            if (discr_node != parser.null_node) {
                if (evalConstU64(ws, res, ctx, def_fi, discr_node, &item_subst, 0)) |dv| next_discr = dv;
            }
            const p_start: u32 = @intCast(ctx.enum_payload_tys.items.len);
            const p_nodes = def_ast.enumVariantPayloads(vnode);
            const f_names_opt = def_ast.enumVariantFieldNames(vnode);
            var enabled_payloads: usize = 0;
            for (p_nodes) |ptn| {
                if (!def_ast.cfg_disabled_nodes.contains(ptn)) enabled_payloads += 1;
            }
            try ctx.enum_payload_tys.resize(gpa, p_start + enabled_payloads);
            try ctx.enum_payload_field_names.resize(gpa, p_start + enabled_payloads);
            var out_pidx: usize = 0;
            for (p_nodes, 0..) |ptn, pidx| {
                if (def_ast.cfg_disabled_nodes.contains(ptn)) continue;
                const pty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, ptn, &item_subst);
                ctx.enum_payload_tys.items[p_start + out_pidx] = pty;
                const fn_sym: SymId = if (f_names_opt) |fns|
                    if (pidx < fns.len) try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, fns[pidx])) else .empty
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
        _ = ctx.layoutOf(tid);
        return tid;
    }
}

pub fn nominalSubst(self: *const TypeContext, ty: TypeId) ?*const TypeSubst {
    if (ty >= self.types.len) return null;
    const index = self.types.items(.a)[ty];
    return switch (self.types.items(.tag)[ty]) {
        .struct_ty => &self.structs.items(.subst)[index],
        .enum_ty => &self.enums.items(.subst)[index],
        else => null,
    };
}

pub fn substituteType(self: *TypeContext, gpa: Allocator, ty: TypeId, subst: *const TypeSubst) Allocator.Error!TypeId {
    if (ty >= self.types.len) return ty;
    if (self.boundElem(ty)) |inner| return boundType(self, gpa, try self.substituteType(gpa, inner, subst));
    if (self.channelElem(ty)) |inner|
        return internChannelEndpoint(self, gpa, self.structs.items(.name)[self.types.items(.a)[ty]], try self.substituteType(gpa, inner, subst));
    if (self.wrappingInner(ty)) |inner|
        return internWrappingType(self, gpa, self.structs.items(.name)[self.types.items(.a)[ty]], try self.substituteType(gpa, inner, subst));
    const tag = self.types.items(.tag)[ty];
    const a = self.types.items(.a)[ty];
    const b = self.types.items(.b)[ty];
    return switch (tag) {
        .generic_param => subst.lookup(@fromBackingInt(@intCast(a))) orelse ty,
        .dyn_callable => internRaw(self, gpa, .dyn_callable, try self.substituteType(gpa, a, subst), b),
        .fn_ptr => blk: {
            const ret = try self.substituteType(gpa, self.extra_types.items[a], subst);
            const params = try gpa.alloc(TypeId, b);
            defer gpa.free(params);
            for (params, 0..) |*param, i|
                param.* = try self.substituteType(gpa, self.extra_types.items[a + 1 + i], subst);
            break :blk self.internFnPtr(gpa, ret, params);
        },
        .ref_imm, .ref_mut => if (self.isPathRef(ty)) ty else self.internRef(gpa, try self.substituteType(gpa, a, subst), tag == .ref_mut),
        .ptr_const => self.internPtr(gpa, try self.substituteType(gpa, a, subst), false),
        .ptr_mut => self.internPtr(gpa, try self.substituteType(gpa, a, subst), true),
        .slice => self.internSlice(gpa, try self.substituteType(gpa, a, subst)),
        .array => self.internArray(gpa, try self.substituteType(gpa, a, subst), b),
        .option_ty => self.internOption(gpa, try self.substituteType(gpa, a, subst)),
        .result_ty => self.internResult(gpa, try self.substituteType(gpa, a, subst), try self.substituteType(gpa, b, subst)),
        .range_ty => self.internRangeKind(gpa, try self.substituteType(gpa, a, subst), @fromBackingInt(@intCast(b))),
        .vec_ty => internRaw(self, gpa, .vec_ty, try self.substituteType(gpa, a, subst), b),
        .once_lock_ty => self.internOnce(gpa, try self.substituteType(gpa, a, subst)),
        .lazy_lock_ty => internRaw(self, gpa, .lazy_lock_ty, try self.substituteType(gpa, a, subst), 0),
        .mutex_ty => internRaw(self, gpa, .mutex_ty, try self.substituteType(gpa, a, subst), b),
        .weak_ty => self.internWeak(gpa, try self.substituteType(gpa, a, subst)),
        .atomic_ty => self.internAtomic(gpa, try self.substituteType(gpa, a, subst)),
        .cell_ty => internRaw(self, gpa, .cell_ty, try self.substituteType(gpa, a, subst), b),
        .box_ty => internRaw(self, gpa, .box_ty, try self.substituteType(gpa, a, subst), b),
        .map_ty => self.internMap(gpa, try self.substituteType(gpa, a, subst), try self.substituteType(gpa, b, subst)),
        .set_ty => self.internSet(gpa, try self.substituteType(gpa, a, subst)),
        .cow_ty => internRaw(self, gpa, .cow_ty, try self.substituteType(gpa, a, subst), b),
        .tuple => blk: {
            var stack_elems: [16]TypeId = undefined;
            const elems = if (b <= stack_elems.len) stack_elems[0..b] else try gpa.alloc(TypeId, b);
            defer if (b > stack_elems.len) gpa.free(elems);
            for (elems, 0..) |*elem, i| {
                elem.* = try self.substituteType(gpa, self.extra_types.items[a + i], subst);
            }
            break :blk self.internTuple(gpa, elems);
        },
        else => ty,
    };
}

pub fn fnSigParams(self: *const TypeContext, sig: FnSig) []const FnParamSig {
    return self.fn_params.items[sig.param_start .. sig.param_start + sig.param_len];
}
