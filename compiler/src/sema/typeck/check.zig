const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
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
    res: *resolve.ResolveResult,
) !TypeContext {
    try @import("windows.zig").register(gpa, ws, res);
    return checkWithThreshold(gpa, ws, res, 1024, 64);
}

fn checkWithThreshold(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, threshold: usize, body_threshold: usize) !TypeContext {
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
    for (kinds) |kind| switch (kind) {
        .fn_def, .method_def => functions += 1,
        .struct_def, .union_def => structs += 1,
        .enum_def => enums += 1,
        else => {},
    };
    ctx.fn_sigs.rows = try gpa.alloc(?FnSig, kinds.len);
    @memset(ctx.fn_sigs.rows, null);
    try ctx.fn_params.ensureTotalCapacity(gpa, @as(usize, functions) * 2);
    try ctx.structs.ensureTotalCapacity(gpa, structs);
    try ctx.enums.ensureTotalCapacity(gpa, enums);
    try ctx.item_to_type.init(gpa, kinds.len);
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
                ctx.item_to_type.rows[item_id] = tid;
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
                ctx.item_to_type.rows[item_id] = tid;
            },
            else => {},
        }
    }

    // Generic instantiations append and populate their own rows during resolution.
    const declared_structs = ctx.structs.len;
    const declared_enums = ctx.enums.len;
    try ctx.fields.ensureTotalCapacity(gpa, field_count);
    try ctx.enum_variants.ensureTotalCapacity(gpa, variant_count);

    try @import("contextual.zig").register(gpa, ws, res, &ctx);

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
                ctx.item_to_type.rows[item_id] = target_ty;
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

    // Pass 4 publishes in the same Kahn order as the declaration passes.
    try signatures(gpa, ws, res, &ctx, functions, threshold);
    try @import("contextual.zig").checkUses(gpa, ws, &ctx);
    try checkBodies(gpa, ws, res, &ctx, functions, body_threshold);
    // SSA functions and static getters borrow interned names through
    // optimization. Reserve body spellings and generated getter names before
    // publishing any of those slices, including in serial workspaces.
    var remaining: usize = 0;
    for (ws.files.items(.src)) |src| remaining += src.len;
    for (kinds) |kind| if (kind == .static_def or kind == .const_def) {
        remaining += "__blaze_static_4294967295".len;
    };
    try ws.interner.bytes.ensureUnusedCapacity(gpa, remaining);
    return ctx;
}

const SignatureState = struct {
    self_sym: SymId = .empty,
    last_impl: NodeIndex = parser.null_node,
    last_file: ?FileId = null,
    impl_bindings: ImplBindings = .{},

    fn resolveOne(state: *SignatureState, gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, item_id: ItemId) !void {
        const names = res.items.items(.name);
        const file_ids = res.items.items(.file_id);
        const ast_nodes = res.items.items(.ast_node);
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const tok_tags = lexed.tokens.items(.tag);

        ctx.signature_name = names[item_id];
        defer ctx.signature_name = .empty;

        // Two impls of the same declaration can have different Self types.
        const impl_node = res.items.items(.impl_node)[item_id];
        if (impl_node == parser.null_node or state.last_impl != impl_node or state.last_file != fi) {
            state.impl_bindings = try implSubst(gpa, ws, res, ctx, item_id);
            state.last_impl = impl_node;
            state.last_file = fi;
        }
        // A method's type parameters shadow visible items even inside Option<N>.
        // Keep them out of the impl bindings shared with sibling methods.
        var subst = state.impl_bindings.subst;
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
                if (state.self_sym == .empty) state.self_sym = try ws.interner.intern(gpa, "self");
                const p_ty: TypeId = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, p_rhs, &subst)
                else if (is_ref)
                    try ctx.internRef(gpa, self_ty, is_mut)
                else
                    self_ty;
                ctx.fn_params.appendAssumeCapacity(.{
                    .name = state.self_sym,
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
                    break :blk try resolveTypePathTokens(gpa, ws, res, ctx, fi, ast.nodes.items(.lhs)[bound], ast.nodes.items(.rhs)[bound], &subst);
                } else TY_ERROR;
                const p_ty = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, p_rhs, &subst)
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
            try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, finfo.ret_ty, &subst)
        else
            TY_VOID;

        ctx.fn_sigs.rows[item_id] = .{
            .item_id = item_id,
            .inputs = inputs,
            .param_start = p_start,
            .param_len = @intCast(ctx.fn_params.items.len - p_start),
            .ret_ty = ret_ty,
            .owner_type_id = self_ty,
            .fixed_alias = state.impl_bindings.fixed_alias,
        };
    }
};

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

const pool_api = @import("../../fast/work_pool.zig");

fn signatures(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, count: usize, threshold: usize) !void {
    const kinds = res.items.items(.kind);
    if (count < threshold) {
        var state = SignatureState{};
        var names: [512]SignatureName = undefined;
        if (count >= 256) {
            @memset(&names, .{});
            ctx.signature_names = &names;
        }
        defer ctx.signature_names = &.{};
        for (res.topo_order.items) |item| {
            if (kinds[item] == .fn_def or kinds[item] == .method_def) try state.resolveOne(gpa, ws, res, ctx, item);
        }
        return;
    }
    const lease = try pool_api.acquireSharedPool();
    defer lease.release();
    const entries = try gpa.alloc(Entry, count);
    defer gpa.free(entries);
    var n: usize = 0;
    for (res.topo_order.items) |item| {
        if (kinds[item] != .fn_def and kinds[item] != .method_def) continue;
        entries[n].item = item;
        n += 1;
    }
    const lanes = try gpa.alloc(Lane, lease.pool.threadCount());
    defer gpa.free(lanes);
    for (lanes, 0..) |*lane, i| lane.* = .{ .entries = entries[n * i / lanes.len .. n * (i + 1) / lanes.len] };
    defer for (lanes) |*lane| lane.arena.deinit();
    const batch = Batch{ .ws = ws, .res = res, .ctx = ctx, .lanes = lanes };
    lease.pool.parallelFor(lanes.len, &batch, Batch.run);
    const prefix = ctx.types.len;
    var owner = SignatureState{};
    for (lanes) |*lane| {
        if (lane.failure) |err| return err;
        try lane.publish(gpa, ws, res, ctx, prefix, &owner);
    }
}

const Entry = struct { item: ItemId, symbols: u32, types: u32, replay: bool };
const Batch = struct {
    ws: *const workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *const TypeContext,
    lanes: []Lane,

    fn run(self: *const Batch, i: usize, _: *pool_api.WorkerCtx) void {
        const lane = &self.lanes[i];
        lane.check(self) catch |err| {
            lane.failure = err;
        };
    }
};

const Lane = struct {
    arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.smp_allocator),
    entries: []Entry,
    local: TypeContext = undefined,
    strings: @import("../../cas.zig").StringInterner = undefined,
    symbols: []SymId = undefined,
    types: []TypeId = undefined,
    failure: ?error{ OutOfMemory, TooManyParams } = null,

    fn check(l: *Lane, b: *const Batch) !void {
        const a = l.arena.allocator();
        var ws = b.ws.*;
        ws.interner = b.ws.interner.overlay();
        l.local = try b.ctx.lowerSnapshot(a, null);
        // The only shared writes are disjoint signature rows indexed by ItemId.
        l.local.fn_params = .empty;
        try l.local.fn_params.ensureTotalCapacity(a, l.entries.len * 2);
        var names: [512]SignatureName = @splat(.{});
        l.local.signature_names = &names;
        defer l.local.signature_names = &.{};
        var state = SignatureState{};
        for (l.entries) |*entry| {
            const errors = l.local.error_count;
            const first = l.local.types.len;
            try state.resolveOne(a, &ws, b.res, &l.local, entry.item);
            entry.symbols = @intCast(ws.interner.count());
            entry.types = @intCast(l.local.types.len);
            entry.replay = errors != l.local.error_count;
            // Anonymous builtins, inference variables and dynamic trait metadata
            // have owner-side state beyond a structural interning key.
            for (first..entry.types) |id| {
                const row = l.local.types.get(id);
                switch (row.tag) {
                    .struct_ty => if (l.local.structs.items(.item_id)[row.a] == types_mod.NONE) {
                        entry.replay = true;
                    },
                    .enum_ty => if (l.local.enums.items(.item_id)[row.a] == types_mod.NONE) {
                        entry.replay = true;
                    },
                    .dyn_trait, .dyn_callable, .type_var, .closure_ty => entry.replay = true,
                    else => {},
                }
            }
        }
        l.strings = ws.interner;
        l.symbols = try a.alloc(SymId, l.strings.spans.len);
        l.types = try a.alloc(TypeId, l.local.types.len - b.ctx.types.len);
    }

    fn sym(l: *const Lane, id: SymId) SymId {
        return if (id.index() < l.strings.first_local) id else l.symbols[id.index() - l.strings.first_local];
    }
    fn ty(l: *const Lane, id: TypeId) TypeId {
        const prefix = l.local.types.len - l.types.len;
        return if (id < prefix) id else l.types[id - prefix];
    }

    // Type rows are append-only and children precede their structural parents.
    // NONE propagates owner-only dependencies without exporting private IDs.
    fn import(l: *Lane, gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, id: usize) !TypeId {
        const row = l.local.types.get(id);
        var a = row.a;
        var b = row.b;
        switch (row.tag) {
            .via, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice, .array, .option_ty, .vec_ty, .range_ty, .box_ty, .set_ty, .cow_ty, .cell_ty, .mutex_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty, .atomic_ty => a = l.ty(a),
            .result_ty, .map_ty => {
                a = l.ty(a);
                b = l.ty(b);
            },
            .generic_param, .string_ty => a = l.sym(@fromBackingInt(a)).index(),
            .tuple, .fn_ptr => {
                const n = b + @as(u32, @intFromBool(row.tag == .fn_ptr));
                const children = l.local.extra_types.items[a..][0..n];
                for (children) |child| if (l.ty(child) == types_mod.NONE) return types_mod.NONE;
                a = @intCast(ctx.extra_types.items.len);
                try ctx.extra_types.ensureUnusedCapacity(gpa, n);
                for (children) |child| ctx.extra_types.appendAssumeCapacity(l.ty(child));
            },
            .prim, .metadata_ty, .read_dir_ty, .dir_entry_ty => {},
            .struct_ty, .enum_ty => {
                const item = if (row.tag == .struct_ty) l.local.structs.items(.item_id)[a] else l.local.enums.items(.item_id)[a];
                if (item == types_mod.NONE) return types_mod.NONE;
                var subst = l.local.nominalSubst(@intCast(id)).?.*;
                var key = types_mod.GenericTypeKey{ .item_id = item };
                for (subst.args[0..subst.len], 0..) |arg, i| {
                    const mapped = l.ty(arg);
                    if (mapped == types_mod.NONE) return types_mod.NONE;
                    key.setTypeArg(i, mapped);
                    subst.args[i] = mapped;
                    subst.params[i] = l.sym(subst.params[i]);
                }
                for (subst.const_args[0..subst.const_len], 0..) |arg, i| key.setConstArg(i, arg);
                for (subst.const_params[0..subst.const_len]) |*param| param.* = l.sym(param.*);
                subst.self_ty = TY_ERROR;
                // This also registers recursive fields before the next row.
                return generics_mod.instantiateGenericType(gpa, ws, res, ctx, key, subst);
            },
            .dyn_trait, .dyn_callable, .closure_ty, .type_var => return types_mod.NONE,
        }
        if (a == types_mod.NONE or b == types_mod.NONE) return types_mod.NONE;
        return internRaw(ctx, gpa, row.tag, a, b);
    }

    fn publish(l: *Lane, gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, prefix: usize, owner: *SignatureState) !void {
        var s = l.strings.first_local;
        var t = prefix;
        for (l.entries) |entry| {
            while (s < entry.symbols) : (s += 1) l.symbols[s - l.strings.first_local] = try ws.interner.intern(gpa, l.strings.get(@fromBackingInt(s)));
            // Register owner-only definitions and diagnostics before importing any
            // later structural rows, preserving their original TypeId order.
            if (entry.replay) try owner.resolveOne(gpa, ws, res, ctx, entry.item);
            var replay = false;
            while (t < entry.types) : (t += 1) {
                const mapped = try l.import(gpa, ws, res, ctx, t);
                l.types[t - prefix] = mapped;
                if (mapped == types_mod.NONE) replay = true;
            }
            if (entry.replay) continue;
            const sig = &ctx.fn_sigs.rows[entry.item].?;
            const params = l.local.fnSigParams(sig.*);
            sig.ret_ty = l.ty(sig.ret_ty);
            sig.owner_type_id = l.ty(sig.owner_type_id);
            if (sig.ret_ty == types_mod.NONE or sig.owner_type_id == types_mod.NONE) replay = true;
            for (params) |p| if (l.ty(p.ty) == types_mod.NONE or l.ty(p.bound_hint) == types_mod.NONE) {
                replay = true;
                break;
            };
            if (replay) {
                try owner.resolveOne(gpa, ws, res, ctx, entry.item);
                continue;
            }
            if (sig.inputs.len != 0) {
                var inputs: [TypeSubst.max_type_params]SymId = undefined;
                for (sig.inputs, 0..) |input, i| inputs[i] = l.sym(input);
                sig.inputs = try ctx.saveInputGenerics(gpa, inputs[0..sig.inputs.len]);
            }
            sig.param_start = @intCast(ctx.fn_params.items.len);
            try ctx.fn_params.ensureUnusedCapacity(gpa, params.len);
            for (params) |p| {
                var param = p;
                param.name = l.sym(p.name);
                param.ty = l.ty(p.ty);
                param.bound_hint = l.ty(p.bound_hint);
                ctx.fn_params.appendAssumeCapacity(param);
            }
        }
    }
};

test "parallel signatures preserve serial type and symbol order" {
    const a = std.testing.allocator;
    var src: std.Io.Writer.Allocating = .init(a);
    defer src.deinit();
    try src.writer.writeAll("struct Wrap<T> { value: T } trait Readable {}\n");
    for (0..1024) |i| {
        try src.writer.print("fn f{d}<T>(arg{d}: Wrap<T>, other: impl Readable) -> (&T, Option<T>) {{}}\n", .{ i, i });
    }
    var left = try workspace.Workspace.loadFromSource(a, "example", src.written());
    defer left.deinit(a);
    var right = try workspace.Workspace.loadFromSource(a, "example", src.written());
    defer right.deinit(a);
    var lr = try resolve.resolveWorkspace(a, &left);
    defer lr.deinit(a);
    var rr = try resolve.resolveWorkspace(a, &right);
    defer rr.deinit(a);
    var serial = try checkWithThreshold(a, &left, &lr, std.math.maxInt(usize), std.math.maxInt(usize));
    defer serial.deinit(a);
    var parallel = try checkWorkspace(a, &right, &rr);
    defer parallel.deinit(a);
    try std.testing.expectEqual(0, right.totalParseErrors());
    try std.testing.expectEqual(0, parallel.error_count);
    try std.testing.expectEqualDeep(serial.fn_params.items, parallel.fn_params.items);
    try std.testing.expectEqualDeep(serial.fn_sigs.rows, parallel.fn_sigs.rows);
    try std.testing.expectEqualSlices(u8, left.interner.bytes.items, right.interner.bytes.items);
    try std.testing.expectEqual(serial.types.len, parallel.types.len);
    for (0..serial.types.len) |i| try std.testing.expectEqualDeep(serial.types.get(i), parallel.types.get(i));
}

const borrowck = @import("../borrowck.zig");
const lang = @import("../../lang/mod.zig");
const BodyLane = struct {
    arena: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    issues: std.ArrayList(borrowck.Issue) = .empty,
    failure: ?Allocator.Error = null,
};
const Bodies = struct {
    ws: *const workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *const TypeContext,
    lanes: []BodyLane,
    language: []?lang.Error,
    ids: []const u32,

    const batch_size = 32;
    fn run(b: *const Bodies, i: usize, worker: *pool_api.WorkerCtx) void {
        b.analyze(i, &b.lanes[worker.worker_id]);
    }
    fn analyze(b: *const Bodies, i: usize, lane: *BodyLane) void {
        if (i < b.language.len) {
            const src = b.ws.files.items(.src)[i];
            const lex = &b.ws.files.items(.lexed)[i];
            b.language[i] = null;
            lang.checkBlazeLangConstructs(std.heap.smp_allocator, src, lex) catch |err| {
                b.language[i] = err;
            };
            return;
        }
        const first = (i - b.language.len) * batch_size;
        const ids = b.ids[first..@min(first + batch_size, b.ids.len)];
        borrowck.check(b.ws, b.res, b.ctx, ids, &lane.arena, &lane.issues) catch |err| {
            lane.failure = err;
        };
    }
};

fn checkBodies(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, functions: usize, threshold: usize) !void {
    const ids = try gpa.alloc(u32, functions);
    defer gpa.free(ids);
    var count: usize = 0;
    for (ctx.fn_sigs.rows, 0..) |row, id| if (row != null) {
        ids[count] = @intCast(id);
        count += 1;
    };
    const language = try gpa.alloc(?lang.Error, ws.files.len);
    defer gpa.free(language);
    var lease = if (count >= threshold) try pool_api.acquireSharedPool() else null;
    defer if (lease) |l| l.release();
    const lanes = try gpa.alloc(BodyLane, if (lease) |l| l.pool.threadCount() else 1);
    defer gpa.free(lanes);
    @memset(lanes, .{});
    defer for (lanes) |*lane| {
        lane.arena.deinit();
        lane.issues.deinit(std.heap.smp_allocator);
    };
    const batch = Bodies{ .ws = ws, .res = res, .ctx = ctx, .lanes = lanes, .language = language, .ids = ids[0..count] };
    const jobs = language.len + (count + Bodies.batch_size - 1) / Bodies.batch_size;
    if (lease) |l| {
        // LPT claims exactly one job per atomic increment.
        l.pool.parallelForLpt(jobs, &batch, Bodies.run);
        l.release();
        lease = null;
    } else {
        for (0..jobs) |i| batch.analyze(i, &lanes[0]);
    }

    for (language, 0..) |maybe_err, i| if (maybe_err) |err| switch (err) {
        error.OutOfMemory => return err,
        else => try recordError(ctx, gpa, ws, @intCast(i), 0, @errorName(err), switch (err) {
            error.MissingCapability => "required capability is missing at call",
            error.LinearNotConsumed => "linear value must be consumed before leaving scope",
            else => @errorName(err),
        }),
    };
    var issues: std.ArrayList(borrowck.Issue) = .empty;
    defer issues.deinit(gpa);
    for (lanes) |lane| {
        if (lane.failure) |err| return err;
        try issues.appendSlice(gpa, lane.issues.items);
    }
    // Each item belongs to one worker. Stable ties preserve its emission order.
    std.mem.sort(borrowck.Issue, issues.items, {}, borrowck.Issue.lessThan);
    defer ctx.signature_name = .empty;
    for (issues.items) |issue| {
        ctx.signature_name = res.items.items(.name)[issue.item];
        try recordError(ctx, gpa, ws, issue.file, issue.token, issue.kind, issue.message);
    }
}

test "borrowck serial and pooled diagnostics match across partial batches" {
    const a = std.testing.allocator;
    var src: std.Io.Writer.Allocating = .init(a);
    defer src.deinit();
    for (0..593) |i| {
        try src.writer.print("fn bad{d}(x:String) {{ drop(x); drop(x); }}\n", .{i});
    }
    var ws = try workspace.Workspace.loadFromSource(a, "negative", src.written());
    defer ws.deinit(a);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var serial = try checkWithThreshold(a, &ws, &res, 1024, std.math.maxInt(usize));
    defer serial.deinit(a);
    var pooled = try checkWorkspace(a, &ws, &res);
    defer pooled.deinit(a);
    try std.testing.expectEqual(593, serial.error_count);
    try std.testing.expectEqualDeep(serial.diagnostics.items, pooled.diagnostics.items);
}
