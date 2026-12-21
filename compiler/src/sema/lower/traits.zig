const root = @import("../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const ssa = root.ssa;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const IrType = root.IrType;
const NONE = root.NONE;
const MonoKey = root.MonoKey;
const ClosureAbi = root.ClosureAbi;
const ClosureCallKey = root.ClosureCallKey;
const MonoFnSpec = root.MonoFnSpec;
const substWithUses = root.substWithUses;
const max_params = root.max_params;
const VtableKey = root.VtableKey;
const StructuralOp = root.StructuralOp;
const LoweredModule = root.LoweredModule;
const Val = root.Val;
const pairKind = root.pairKind;
const appendRuntimeHelper = root.appendRuntimeHelper;
const computeFnAbiFromSpec = root.computeFnAbiFromSpec;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const standard_streams = FnLowerer.standard_streams;
const PathSegs = FnLowerer.PathSegs;
const resolveLowerType = root.resolveLowerType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

pub fn lookupIndexImpl(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    indexed_ty: TypeId,
    idx_ty: TypeId,
    mutable: bool,
) Allocator.Error!?ItemId {
    const trait_name = ws.interner.lookup(if (mutable) "IndexMut" else "Index") orelse return null;
    const method_name = ws.interner.lookup(if (mutable) "index_mut" else "index") orelse return null;
    const Owner = struct { head: ?usize = null, ty: TypeId = typeck.TY_ERROR };
    var owners: [3]Owner = @splat(.{});
    const tag = tctx.types.items(.tag)[indexed_ty];
    switch (tag) {
        .struct_ty, .enum_ty => owners[0] = .{ .head = res.first_impl.get(FnLowerer.receiverItem(tctx, indexed_ty)), .ty = indexed_ty },
        .vec_ty, .array, .slice, .prim => {
            const elem = if (tag == .vec_ty or tag == .array) tctx.types.items(.a)[indexed_ty] else tctx.sliceElemType(indexed_ty) orelse return null;
            if (tag == .vec_ty) {
                if (ws.interner.lookup("Vec")) |sym| owners[0] = .{ .head = res.first_builtin_impl.get(sym), .ty = indexed_ty };
            }
            const slice = try tctx.internSlice(gpa, elem);
            if (elem == typeck.TY_U8) {
                if (ws.interner.lookup("[u8]")) |sym| owners[1] = .{ .head = res.first_builtin_impl.get(sym), .ty = slice };
            }
            if (ws.interner.lookup("slice")) |sym| owners[2] = .{ .head = res.first_builtin_impl.get(sym), .ty = slice };
        },
        else => return null,
    }
    for (owners) |owner| {
        var cursor = owner.head;
        while (cursor) |index| {
            const row = res.trait_impls.items[index];
            cursor = row.next_for_owner;
            if (row.trait_name != trait_name) continue;
            const ast = &ws.files.items(.ast)[row.file_id];
            const info = ast.implInfo(row.impl_node);
            const method = for (info.members) |member| {
                const item = res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
                if (res.items.items(.name)[item] == method_name) break item;
            } else continue;
            const subst = try implReceiverSubst(gpa, ws, res, tctx, method, owner.ty);
            const target = try typeck.resolveTypeNodeWithSubst(gpa, ws, res, tctx, row.file_id, info.self_ty, &subst);
            if (target != owner.ty) continue;

            // Trait paths store their generic arguments as a token span.
            const tags = ws.files.items(.lexed)[row.file_id].tokens.items(.tag);
            var open = ast.nodes.items(.lhs)[info.trait_ty];
            const end = ast.nodes.items(.rhs)[info.trait_ty];
            while (open < end and tags[open] != .lt) open += 1;
            if (open + 2 >= end) continue;
            const close = if (tags[end - 1] == .shr) end else end - 1;
            const arg_end = if (tags[close - 1] == .comma) close - 1 else close;
            const arg = try typeck.resolveTypePathTokens(gpa, ws, res, tctx, row.file_id, open + 1, arg_end, &subst);
            if (arg != typeck.TY_ERROR and arg == idx_ty) return method;
        }
    }
    return null;
}

pub fn fixedAliasSelf(tctx: *const typeck.TypeContext, item: ItemId) ?TypeId {
    const sig = tctx.fn_sigs.get(item) orelse return null;
    return if (sig.fixed_alias) sig.owner_type_id else null;
}

// Impl slots follow declaration order, including gaps for const parameters.
// Only explicit call arguments use the four-slot MonoKey.
fn inferImplTypes(tc: *const typeck.TypeContext, params: typeck.GenericParamList, slots: *[8]TypeId, formal: TypeId, actual: TypeId) void {
    if (formal >= tc.types.len or actual >= tc.types.len or actual == typeck.TY_ERROR) return;
    const tags = tc.types.items(.tag);
    const left = tc.types.items(.a);
    const right = tc.types.items(.b);
    const ft = tags[formal];
    const at = tags[actual];
    if (ft == .generic_param) {
        const sym: SymId = @fromBackingInt(@intCast(left[formal]));
        for (params.syms[0..params.len], 0..) |name, index| {
            if (name != sym or params.is_const[index]) continue;
            if (index < slots.len and slots[index] == typeck.TY_ERROR) slots[index] = actual;
            break;
        }
        return;
    }
    // The canonical &[u8] has no reference or slice nodes to descend.
    if (actual == typeck.TY_SLICE_U8 and ft == .ref_imm and tags[left[formal]] == .slice) {
        inferImplTypes(tc, params, slots, left[left[formal]], typeck.TY_U8);
        return;
    }
    if (ft != at and !(ft == .ref_imm and at == .ref_mut)) return;
    if (tc.channelElem(formal)) |inner| {
        if (tc.structNameSym(formal) != tc.structNameSym(actual)) return;
        return inferImplTypes(tc, params, slots, inner, tc.channelElem(actual) orelse return);
    }
    if (tc.wrappingInner(formal)) |inner| {
        const concrete = tc.wrappingInner(actual) orelse return;
        return inferImplTypes(tc, params, slots, inner, concrete);
    }
    switch (ft) {
        .ptr_const, .ptr_mut, .ref_imm, .ref_mut, .slice, .atomic_ty, .option_ty, .set_ty, .cow_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty => inferImplTypes(tc, params, slots, left[formal], left[actual]),
        .array, .box_ty, .vec_ty, .mutex_ty, .cell_ty, .range_ty => {
            if (right[formal] == right[actual])
                inferImplTypes(tc, params, slots, left[formal], left[actual]);
        },
        .result_ty, .map_ty => {
            inferImplTypes(tc, params, slots, left[formal], left[actual]);
            inferImplTypes(tc, params, slots, right[formal], right[actual]);
        },
        .tuple => {
            if (right[formal] != right[actual]) return;
            const elems = tc.extra_types.items;
            for (0..right[formal]) |i|
                inferImplTypes(tc, params, slots, elems[left[formal] + i], elems[left[actual] + i]);
        },
        .struct_ty, .enum_ty => {
            if (tc.boundElem(formal)) |elem| {
                inferImplTypes(tc, params, slots, elem, tc.boundElem(actual) orelse return);
                return;
            }
            if (FnLowerer.receiverItem(tc, formal) != FnLowerer.receiverItem(tc, actual)) return;
            const pattern = tc.nominalSubst(formal) orelse return;
            const instance = tc.nominalSubst(actual) orelse return;
            for (pattern.args[0..pattern.len], 0..) |inner, i| {
                const concrete = instance.lookup(pattern.params[i]) orelse continue;
                inferImplTypes(tc, params, slots, inner, concrete);
            }
        },
        else => {},
    }
}

/// Match the declared Self pattern (including [T] and Vec<T>) against the
/// same concrete owner during trait selection and monomorphization.
pub fn implReceiverSubst(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    item_id: ItemId,
    receiver_ty: TypeId,
) !typeck.TypeSubst {
    const concrete_self = fixedAliasSelf(tctx, item_id) orelse receiver_ty;
    const fi = res.items.items(.file_id)[item_id];
    const ast = &ws.files.items(.ast)[fi];
    // Pointer impls own their generic bindings independently of the pointee.
    const pointer_self = isRawPointer(tctx, concrete_self);
    var subst = if (pointer_self) typeck.TypeSubst{} else if (tctx.nominalSubst(tctx.derefAll(concrete_self))) |bindings| bindings.* else typeck.TypeSubst{};
    subst.setItemScope(res, item_id);
    // Match the impl's parameter names, which can differ from the nominal slots.
    const impl_node = res.items.items(.impl_node)[item_id];
    var impl_self = concrete_self;
    if (res.items.items(.is_blanket)[item_id]) {
        // Only T loses a reference in impl<T> Trait for &T. Self stays &T.
        const param = if (res.items.items(.is_ref_blanket)[item_id]) tctx.derefType(concrete_self) else concrete_self;
        subst = typeck.blanketSubst(res, tctx, item_id, param);
    } else if (impl_node != parser.null_node) {
        if (concrete_self < tctx.types.len and tctx.types.items(.tag)[concrete_self] == .array and ast.nodes.items(.tag)[ast.implInfo(impl_node).self_ty] == .ty_array) {
            const params = try typeck.extractImplGenericParams(gpa, ws, fi, impl_node);
            const array = ast.nodes.get(ast.implInfo(impl_node).self_ty);
            const src = ws.files.items(.src)[fi];
            const lex = &ws.files.items(.lexed)[fi];
            for (params.syms[0..params.len], 0..) |sym, i| {
                const part = ast.nodes.get(if (params.is_const[i]) array.rhs else array.lhs);
                if (if (params.is_const[i]) part.tag != .expr_path else part.tag != .ty_path) continue;
                if (part.rhs != part.lhs + 1) continue;
                if (!std.mem.eql(u8, resolve.tokText(src, lex, part.lhs), ws.interner.get(sym))) continue;
                if (params.is_const[i]) subst.addConst(sym, tctx.types.items(.b)[concrete_self]) else subst.add(sym, tctx.types.items(.a)[concrete_self]);
            }
        }
        if (tctx.fn_sigs.get(item_id)) |sig| {
            const pattern = sig.owner_type_id;
            const base = if (isRawPointer(tctx, pattern)) pattern else tctx.derefAll(pattern);
            const generics = try typeck.extractImplGenericParams(gpa, ws, fi, impl_node);
            var slots: [8]TypeId = @splat(typeck.TY_ERROR);
            inferImplTypes(tctx, generics, &slots, base, concrete_self);
            // Renamed impl parameters can consume all eight bindings. Retire
            // nominal aliases first if they would crowd out the impl's names.
            var needed: usize = subst.len;
            for (generics.syms[0..generics.len], 0..) |sym, index| {
                if (index < slots.len and slots[index] != typeck.TY_ERROR and subst.lookup(sym) == null) needed += 1;
            }
            if (needed > subst.params.len) {
                var kept: u8 = 0;
                for (subst.params[0..subst.len], 0..) |name, i| {
                    if (std.mem.indexOfScalar(SymId, generics.syms[0..generics.len], name) == null) continue;
                    subst.params[kept] = name;
                    subst.args[kept] = subst.args[i];
                    kept += 1;
                }
                subst.len = kept;
            }
            for (generics.syms[0..generics.len], 0..) |sym, index| {
                if (index >= slots.len or slots[index] == typeck.TY_ERROR) continue;
                for (subst.params[0..subst.len], 0..) |name, i| {
                    if (name == sym) {
                        subst.args[i] = slots[index];
                        break;
                    }
                } else subst.add(sym, slots[index]);
            }
            if (pattern != base)
                impl_self = try typeck.resolveTypeNodeWithSubst(gpa, ws, res, tctx, fi, ast.implInfo(impl_node).self_ty, &subst);
        }
    }
    subst.self_ty = impl_self;
    subst.self_owner_sym = if (pointer_self) res.items.items(.owner_type)[item_id] else tctx.structNameSym(concrete_self) orelse .empty;
    return subst;
}

/// Trait declarations share signature resolution with concrete bodies.
pub fn resolveFnSpec(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    item_id: ItemId,
    concrete_self: TypeId,
    type_args_in: [4]TypeId,
    const_args_in: [4]u64,
    require_body: bool,
) !MonoFnSpec {
    const fi = res.items.items(.file_id)[item_id];
    const node = res.items.items(.ast_node)[item_id];
    const ast = &ws.files.items(.ast)[fi];
    const lexed = &ws.files.items(.lexed)[fi];
    const tok_tags = lexed.tokens.items(.tag);
    const finfo = ast.fnInfo(node);
    if (require_body and finfo.body == parser.null_node) return error.UnknownFunction;

    // Build substitution environment for `Self`, `Self::Assoc`, generic types `<A, N>`, and const generics `<const N: usize>`.
    var subst = try implReceiverSubst(gpa, ws, res, tctx, item_id, concrete_self);
    const impl_self = subst.self_ty;
    const declared = try typeck.extractFnGenericParams(gpa, ws, fi, node);
    const gparams = if (tctx.fn_sigs.get(item_id)) |sig| try sig.withInputs(declared) else declared;
    var t_idx: usize = 0;
    var c_idx: usize = 0;
    for (0..gparams.len) |gi| {
        if (gparams.is_const[gi]) {
            const cval = if (c_idx < const_args_in.len) const_args_in[c_idx] else 0;
            subst.addConst(gparams.syms[gi], cval);
            c_idx += 1;
        } else {
            defer t_idx += 1;
            const sym = gparams.syms[gi];
            if (t_idx >= type_args_in.len and subst.lookup(sym) != null) continue;
            const missing = t_idx >= type_args_in.len or type_args_in[t_idx] == typeck.TY_ERROR;
            if (require_body and gi >= declared.len and missing) return error.UnsupportedConstruct;
            if (subst.len >= subst.params.len) return error.TooManyParams;
            subst.add(sym, if (missing) typeck.TY_VOID else type_args_in[t_idx]);
        }
    }

    // From::from has no method generics. Its source may bind impl parameters
    // absent from Self, which must also distinguish monomorphizations.
    const implementation = res.items.items(.impl_node)[item_id];
    if (implementation != parser.null_node and gparams.len == 0 and
        std.mem.eql(u8, ws.interner.get(res.items.items(.name)[item_id]), "from"))
    {
        const generics = try typeck.extractImplGenericParams(gpa, ws, fi, implementation);
        for (generics.syms[0..generics.len]) |sym| {
            const slot = FnLowerer.genericIndex(generics, sym) orelse continue;
            if (slot < type_args_in.len and type_args_in[slot] != typeck.TY_ERROR and subst.lookup(sym) == null)
                subst.add(sym, type_args_in[slot]);
        }
    }

    var spec = MonoFnSpec{
        .kind = .fn_item,
        .item_id = item_id,
        .file_id = fi,
        .self_ty = impl_self,
        .subst = subst,
    };

    for (finfo.params) |pnode| {
        const p_tok = ast.nodes.items(.main_tok)[pnode];
        const p_lhs = ast.nodes.items(.lhs)[pnode];
        const p_rhs = ast.nodes.items(.rhs)[pnode];
        if (p_lhs == parser.null_node) {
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
            const self_sym = try ws.interner.intern(gpa, "self");
            const p_ty: TypeId = if (p_rhs != parser.null_node)
                try resolveLowerType(gpa, ws, res, tctx, fi, p_rhs, &subst)
            else if (is_ref)
                try tctx.internRef(gpa, impl_self, is_mut)
            else
                impl_self;
            if (spec.param_len >= spec.params.len) return error.TooManyParams;
            spec.params[spec.param_len] = .{
                .name = self_sym,
                .ty = p_ty,
                .is_self = true,
                .self_is_ref = is_ref or impl_self != concrete_self,
            };
            spec.param_len += 1;
        } else {
            const pname = try typeck.extractPatNameSym(gpa, ws, fi, p_lhs);
            const p_ty = if (p_rhs != parser.null_node)
                try resolveLowerType(gpa, ws, res, tctx, fi, p_rhs, &subst)
            else
                typeck.TY_U64;
            if (spec.param_len >= spec.params.len) return error.TooManyParams;
            spec.params[spec.param_len] = .{
                .name = pname,
                .ty = p_ty,
                .is_self = false,
                .self_is_ref = false,
                .pat_node = p_lhs,
            };
            spec.param_len += 1;
        }
    }

    // Self::IntoIter belongs to this impl, even when the nominal owner has
    // multiple associated types with that name.
    var ret = finfo.ret_ty;
    if (ret != parser.null_node and ast.nodes.items(.tag)[ret] == .ty_path and
        res.items.items(.trait_name)[item_id] != .empty and
        std.mem.eql(u8, ws.interner.get(res.items.items(.trait_name)[item_id]), "IntoIterator"))
    {
        const start = ast.nodes.items(.lhs)[ret];
        if (ast.nodes.items(.rhs)[ret] == start + 3 and tok_tags[start] == .kw_Self and
            std.mem.eql(u8, resolve.tokText(ws.files.items(.src)[fi], lexed, start + 2), "IntoIter"))
        {
            if (res.scopedType(res.items.items(.scope)[item_id], subst.self_owner_sym)) |owner| {
                var cursor = res.first_impl.get(owner);
                while (cursor) |index| {
                    const row = res.trait_impls.items[index];
                    cursor = row.next_for_owner;
                    if (row.file_id != fi or row.trait_name != res.items.items(.trait_name)[item_id]) continue;
                    const members = ast.implInfo(row.impl_node).members;
                    if (std.mem.indexOfScalar(NodeIndex, members, node) == null) continue;
                    for (members) |member| {
                        if (ast.nodes.items(.tag)[member] == .item_type_alias and
                            std.mem.eql(u8, resolve.tokText(ws.files.items(.src)[fi], lexed, ast.nodes.items(.lhs)[member]), "IntoIter"))
                            ret = ast.nodes.items(.rhs)[member];
                    }
                    break;
                }
            }
        }
    }
    // IndexMut inherits Output from Index<Idx>. Resolve the projection in
    // that impl's scope, including its own names for receiver parameters.
    if (ret != parser.null_node and ast.nodes.items(.tag)[ret] == .ty_ref and spec.param_len == 2 and
        res.items.items(.trait_name)[item_id] != .empty and
        std.mem.eql(u8, ws.interner.get(res.items.items(.trait_name)[item_id]), "IndexMut"))
    {
        const inner = ast.nodes.items(.lhs)[ret];
        const start = ast.nodes.items(.lhs)[inner];
        if (ast.nodes.items(.tag)[inner] == .ty_path and ast.nodes.items(.rhs)[inner] == start + 3 and
            tok_tags[start] == .kw_Self and tok_tags[start + 1] == .colon_colon and
            std.mem.eql(u8, resolve.tokText(ws.files.items(.src)[fi], lexed, start + 2), "Output"))
        {
            if (try lookupIndexImpl(gpa, ws, res, tctx, concrete_self, spec.params[1].ty, false)) |index_item|
                subst = try implReceiverSubst(gpa, ws, res, tctx, index_item, concrete_self);
        }
    }
    spec.ret_ty = if (ret != parser.null_node)
        try resolveLowerType(gpa, ws, res, tctx, fi, ret, &subst)
    else
        typeck.TY_VOID;

    return spec;
}

pub fn ensureMonoFn(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
) !FnId {
    return ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, @splat(0));
}

pub fn isRawPointer(tctx: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty >= tctx.types.len) return false;
    const tag = tctx.types.items(.tag)[ty];
    return tag == .ptr_const or tag == .ptr_mut;
}

pub fn ensureMonoFnWithConsts(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
    const_args_in: [4]u64,
) !FnId {
    const pointer_impl = isRawPointer(tctx, self_ty_in) and
        (res.items.items(.impl_node)[item_id] == parser.null_node or
            (if (tctx.fn_sigs.get(item_id)) |sig| isRawPointer(tctx, sig.owner_type_id) else false));
    const concrete_self = fixedAliasSelf(tctx, item_id) orelse if (res.items.items(.is_ref_blanket)[item_id] or pointer_impl) self_ty_in else if (self_ty_in != typeck.TY_ERROR) blk: {
        // A default method or a Box/Arc impl borrows the descriptor as Self.
        const tags = tctx.types.items(.tag);
        var base = self_ty_in;
        while (base < tags.len and (tags[base] == .ref_imm or tags[base] == .ref_mut))
            base = tctx.derefType(base);
        if (base < tags.len and tags[base] == .box_ty) {
            if (res.items.items(.impl_node)[item_id] == parser.null_node) break :blk base;
            if (tctx.fn_sigs.get(item_id)) |sig| {
                if (sig.owner_type_id < tags.len and tags[sig.owner_type_id] == .box_ty) break :blk base;
            }
        }
        break :blk tctx.derefAll(self_ty_in);
    } else blk: {
        const owner_sym = res.items.items(.owner_type)[item_id];
        if (owner_sym != .empty) {
            if (res.scopedType(res.items.items(.scope)[item_id], owner_sym) orelse res.lookupType(owner_sym)) |ti| {
                if (tctx.item_to_type.get(ti)) |st| break :blk st;
            }
        }
        break :blk typeck.TY_ERROR;
    };

    const key = MonoKey{
        .item_id = item_id,
        .self_ty = concrete_self,
        .type_args = type_args_in,
        .const_args = const_args_in,
    };
    if (out.mono_map.get(key)) |existing| return existing;

    const spec = try resolveFnSpec(gpa, ws, res, tctx, item_id, concrete_self, type_args_in, const_args_in, true);
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    const abi = try computeFnAbiFromSpec(tctx, item_id, fn_id, &spec);

    // Reserve placeholder slot in `module.functions` so indices match `fn_id`.
    try out.module.functions.append(gpa, .{ .name = ws.interner.get(res.items.items(.name)[item_id]) });
    try out.fn_abis.append(gpa, abi);
    try out.fn_specs.append(gpa, spec);
    try out.mono_map.put(gpa, key, fn_id);
    if (!out.fn_by_item.contains(item_id)) {
        try out.fn_by_item.put(gpa, item_id, fn_id);
    }
    if (res.items.items(.kind)[item_id] == .fn_def) {
        const nm = res.items.items(.name)[item_id];
        if (!out.fn_by_name.contains(nm)) {
            try out.fn_by_name.put(gpa, nm, fn_id);
        }
    }
    try out.work_queue.append(gpa, fn_id);
    return fn_id;
}

pub fn ensureClosureFn(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    closure_id: u32,
    arg_tys: []const TypeId,
    ret_ty: TypeId,
    convention: ClosureAbi,
) !FnId {
    var key = ClosureCallKey{
        .abi = convention,
        .closure_id = closure_id,
        .ret_ty = ret_ty,
    };
    for (0..@min(arg_tys.len, 4)) |i| key.arg_tys[i] = arg_tys[i];
    if (out.closure_fn_map.get(key)) |existing| return existing;

    const crec = &out.closures.items[closure_id];
    const ast = crec.macro_ast orelse &ws.files.items(.ast)[crec.file_id];
    const cinfo = ast.closureInfo(crec.node);

    var spec = MonoFnSpec{
        .kind = .closure,
        .item_id = NONE,
        .file_id = crec.file_id,
        .self_ty = crec.self_ty,
        .subst = crec.subst,
        .closure_id = closure_id,
        .ret_ty = ret_ty,
    };

    if (convention == .environment) {
        const env_ptr_ty = try tctx.internRef(gpa, crec.env_struct_ty, true);
        spec.params[0] = .{
            .name = try ws.interner.intern(gpa, "__env"),
            .ty = env_ptr_ty,
            .is_self = true,
            .self_is_ref = true,
        };
        spec.param_len = 1;
    } else if (crec.captures.items.len != 0) return error.UnsupportedConstruct;

    for (0..cinfo.param_count) |pi| {
        const pat = cinfo.param_pairs[pi * 2];
        const pty_node = cinfo.param_pairs[pi * 2 + 1];
        const pname = try typeck.extractPatNameInAst(crec.macro_ast orelse &ws.files.items(.ast)[crec.file_id], gpa, ws, crec.file_id, pat);
        const annot_ty: TypeId = if (pty_node != parser.null_node)
            try resolveLowerTypeInAst(crec.macro_ast orelse &ws.files.items(.ast)[crec.file_id], gpa, ws, res, tctx, crec.file_id, pty_node, &substWithUses(crec.subst, &crec.use_aliases))
        else
            typeck.TY_ERROR;
        const pty = if (annot_ty != typeck.TY_ERROR)
            annot_ty
        else if (pi < arg_tys.len and arg_tys[pi] != typeck.TY_VOID and arg_tys[pi] != typeck.TY_ERROR)
            arg_tys[pi]
        else
            typeck.TY_U64;
        if (spec.param_len >= spec.params.len) return error.TooManyParams;
        spec.params[spec.param_len] = .{
            .name = pname,
            .ty = pty,
            .is_self = false,
            .self_is_ref = false,
            .pat_node = pat,
        };
        spec.param_len += 1;
    }

    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    const abi = try computeFnAbiFromSpec(tctx, NONE, fn_id, &spec);

    try out.module.functions.append(gpa, .{ .name = "__blaze_closure" });
    try out.fn_abis.append(gpa, abi);
    try out.fn_specs.append(gpa, spec);
    try out.closure_fn_map.put(gpa, key, fn_id);
    try out.work_queue.append(gpa, fn_id);
    return fn_id;
}

pub fn lowerAssociatedConst(self: *FnLowerer, segs: PathSegs, owner: SymId, name: SymId) anyerror!?Val {
    const ty = try self.associatedOwner(segs, owner);
    const concrete = self.concreteOwner(ty, owner);
    const owner_item_raw = receiverItem(self.tctx, ty);
    const owner_item: ?ItemId = if (owner_item_raw != NONE) owner_item_raw else null;
    if (self.res.lookupAssocConstWithTraits(self.ws, owner_item, concrete, name)) |item|
        return try self.lowerItemAccess(item, false, ty);
    if (ty == typeck.TY_ERROR) return null;
    const item = self.res.lookupBlanket(name, null) orelse return null;
    if (self.res.items.items(.kind)[item] != .const_def) return null;
    return try self.lowerItemAccess(item, false, ty);
}

pub fn lowerConstItem(self: *FnLowerer, item_id: ItemId) anyerror!Val {
    return self.lowerItemAccess(item_id, false, typeck.TY_ERROR);
}

/// Structural derived `PartialEq` comparison over scalars, slices, Vec, structs, Option, Result, and payload enums.
pub fn emitGenericEq(self: *FnLowerer, lv_in: Val, rv_in: Val) anyerror!ValueId {
    var lv = lv_in;
    var rv = rv_in;
    // Dereference thin references `&T == &T` (e.g. `Option<&u8>` comparing `Some(&0xc3)`!)
    while (lv.kind == .scalar and lv.ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[lv.ty] == .ref_imm or self.tctx.types.items(.tag)[lv.ty] == .ref_mut or self.tctx.types.items(.tag)[lv.ty] == .box_ty) and
        !self.tctx.isFatSlice(lv.ty) and !self.tctx.isFatDyn(lv.ty))
    {
        const inner = self.tctx.derefType(lv.ty);
        if (self.tctx.isAggregate(inner)) {
            lv = .{ .kind = .agg_ptr, .ty = inner, .val = lv.val };
            break;
        }
        lv = try self.emitLoadTyped(lv.val, 0, inner);
    }
    while (rv.kind == .scalar and rv.ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[rv.ty] == .ref_imm or self.tctx.types.items(.tag)[rv.ty] == .ref_mut or self.tctx.types.items(.tag)[rv.ty] == .box_ty) and
        !self.tctx.isFatSlice(rv.ty) and !self.tctx.isFatDyn(rv.ty))
    {
        const inner = self.tctx.derefType(rv.ty);
        if (self.tctx.isAggregate(inner)) {
            rv = .{ .kind = .agg_ptr, .ty = inner, .val = rv.val };
            break;
        }
        rv = try self.emitLoadTyped(rv.val, 0, inner);
    }
    if (lv.kind == .agg_ptr and rv.kind == .agg_ptr and lv.ty == rv.ty)
        return self.b.call(try self.structuralHelper(.eq, lv.ty), .u64, &.{ lv.val, rv.val });
    return self.emitEqBody(lv, rv);
}

pub fn emitEqBody(self: *FnLowerer, lv: Val, rv: Val) anyerror!ValueId {
    const net = @import("stdlib.zig");
    if (lv.kind == .scalar and rv.kind == .scalar and net.netOwner(self, lv.ty) == .SocketAddr and net.netOwner(self, rv.ty) == .SocketAddr)
        return net.socketEqual(self, lv, rv);
    if (lv.kind == .scalar and rv.kind == .scalar and net.netOwner(self, lv.ty) == .IpAddr and net.netOwner(self, rv.ty) == .IpAddr) {
        const builder = &self.b;
        const mask = try builder.constU64((1 << 63) - 1);
        const both = try builder.cmp(.cmp_ult, mask, try builder.bitAnd(lv.val, rv.val));
        const compare = try builder.createBlock();
        const done = try builder.createBlock();
        const result = self.allocVarId();
        try builder.writeVar(result, builder.current_block, try builder.cmp(.cmp_eq, lv.val, rv.val));
        try builder.branch(both, compare, done);
        builder.switchToBlock(compare);
        try builder.sealBlock(compare);
        const len = try builder.constU64(16);
        const eq = try builder.call(try net.ensureBytesEqFn(self.gpa, self.out), .u64, &.{ try builder.bitAnd(lv.val, mask), len, try builder.bitAnd(rv.val, mask), len });
        try builder.writeVar(result, compare, eq);
        try builder.jump(done);
        builder.switchToBlock(done);
        try builder.sealBlock(done);
        return builder.readVar(result, done);
    }
    if (lv.kind == .int128 or rv.kind == .int128) return (try self.wideBinary(.eq_eq, lv, rv)).val;
    const ty = self.tctx.derefAll(lv.ty);
    if (ty >= self.tctx.types.len) return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
    const tag = self.tctx.types.items(.tag)[ty];
    if (lv.ty == rv.ty and (tag == .struct_ty or tag == .enum_ty)) dispatch: {
        const owner = self.tctx.structNameSym(ty) orelse break :dispatch;
        const trait_sym = self.ws.interner.lookup("PartialEq") orelse break :dispatch;
        const method = self.ws.interner.lookup("eq") orelse break :dispatch;
        const item = self.lookupTraitMethod(ty, owner, trait_sym, method) orelse break :dispatch;
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, ty, @splat(typeck.TY_ERROR), @splat(0), true);
        if (spec.param_len != 2 or !spec.params[0].self_is_ref or spec.ret_ty != typeck.TY_BOOL or
            self.tctx.derefType(spec.params[1].ty) != ty) break :dispatch;
        const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        const rhs = try self.referenceValue(rv, false);
        return (try self.emitPreEvaluatedCall(id, lv, &.{rhs})).val;
    }
    if (lv.kind == .slice or rv.kind == .slice or tag == .vec_ty or tag == .string_ty or tag == .array or tag == .cow_ty) {
        return self.sequenceEq(try self.coerceToByteSlice(lv), try self.coerceToByteSlice(rv));
    }
    if (self.tctx.isFloat(ty)) return self.b.cmp(.fcmp_eq, lv.val, rv.val);
    switch (tag) {
        .map_ty, .set_ty => {
            const layout = try self.collectionLayout(ty);
            const key_ty = self.tctx.types.items(.a)[ty];
            const b = &self.b;
            const data_a = try b.load64(lv.val, 0);
            const len_a = try b.load64(lv.val, 8);
            const data_b = try b.load64(rv.val, 0);
            const len_b = try b.load64(rv.val, 8);
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            const outer = try b.createBlock();
            const start = try b.createBlock();
            const inner = try b.createBlock();
            const check = try b.createBlock();
            const advance = try b.createBlock();
            const matched = try b.createBlock();
            const fail = try b.createBlock();
            const done = try b.createBlock();
            const left = self.allocVarId();
            const right = self.allocVarId();
            const equal = self.allocVarId();
            try b.writeVar(left, b.current_block, zero);
            try b.branch(try b.cmp(.cmp_eq, len_a, len_b), outer, fail);

            b.switchToBlock(outer);
            const i = try b.readVar(left, outer);
            try b.writeVar(equal, outer, one);
            try b.branch(try b.cmp(.cmp_ult, i, len_a), start, done);

            // Dense records are unsorted. Restart the search for each key.
            b.switchToBlock(start);
            try b.sealBlock(start);
            const a = try b.gep(data_a, i, layout.stride);
            const key_a = try self.emitLoadTyped(a, 0, key_ty);
            try b.writeVar(right, start, zero);
            try b.jump(inner);

            b.switchToBlock(inner);
            const j = try b.readVar(right, inner);
            try b.branch(try b.cmp(.cmp_ult, j, len_b), check, fail);

            b.switchToBlock(check);
            try b.sealBlock(check);
            const entry_b = try b.gep(data_b, j, layout.stride);
            const key_b = try self.emitLoadTyped(entry_b, 0, key_ty);
            try b.branch(try self.emitGenericEq(key_a, key_b), matched, advance);

            b.switchToBlock(advance);
            try b.sealBlock(advance);
            try b.writeVar(right, advance, try b.add(j, one));
            try b.jump(inner);
            try b.sealBlock(inner);

            b.switchToBlock(matched);
            try b.sealBlock(matched);
            try b.writeVar(left, matched, try b.add(i, one));
            if (tag == .map_ty) {
                // Keys are unique, so a mismatched value ends the search.
                const value_ty = self.tctx.types.items(.b)[ty];
                const va = try self.emitLoadTyped(a, layout.value_offset, value_ty);
                const vb = try self.emitLoadTyped(entry_b, layout.value_offset, value_ty);
                try b.branch(try self.emitGenericEq(va, vb), outer, fail);
            } else try b.jump(outer);
            try b.sealBlock(outer);

            b.switchToBlock(fail);
            try b.sealBlock(fail);
            try b.writeVar(equal, fail, zero);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return b.readVar(equal, done);
        },
        .result_ty => {
            const ok_ty = self.tctx.types.items(.a)[ty];
            const err_ty = self.tctx.types.items(.b)[ty];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
            const z = try self.b.constU64(0);
            const is_ok = try self.b.cmp(.cmp_eq, lt, z);

            const check_blk = try self.b.createBlock();
            const ok_blk = try self.b.createBlock();
            const err_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            const res_var = self.allocVarId();
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(same_tag, check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            try self.b.branch(is_ok, ok_blk, err_blk);

            self.b.switchToBlock(ok_blk);
            try self.b.sealBlock(ok_blk);
            const ok_eq = if (ok_ty == typeck.TY_VOID)
                try self.b.constU64(1)
            else
                try self.emitGenericEq(try self.emitLoadTyped(lp, 8, ok_ty), try self.emitLoadTyped(rp, 8, ok_ty));
            try self.b.writeVar(res_var, self.b.current_block, ok_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(err_blk);
            try self.b.sealBlock(err_blk);
            const err_eq = if (err_ty == typeck.TY_VOID)
                try self.b.constU64(1)
            else
                try self.emitGenericEq(try self.emitLoadTyped(lp, 8, err_ty), try self.emitLoadTyped(rp, 8, err_ty));
            try self.b.writeVar(res_var, self.b.current_block, err_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        .tuple, .range_ty => {
            const len = if (tag == .tuple) self.tctx.types.items(.b)[ty] else 2;
            var equal = try self.b.constU64(1);
            for (0..len) |i| {
                if (tag == .range_ty) {
                    const shape = self.tctx.rangeKind(ty);
                    if (if (i == 0) !shape.hasStart() else !shape.hasEnd()) continue;
                }
                const field: typeck.FieldLoc = if (tag == .tuple)
                    self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct
                else
                    .{ .index = @intCast(i), .ty = self.tctx.types.items(.a)[ty], .offset = @intCast(i * self.tctx.rangeStride(ty)) };
                const left = try self.emitLoadTyped(lv.val, field.offset, field.ty);
                const right = try self.emitLoadTyped(rv.val, field.offset, field.ty);
                equal = try self.b.bitAnd(equal, try self.emitGenericEq(left, right));
            }
            return equal;
        },
        .option_ty => {
            const inner_ty = self.tctx.types.items(.a)[ty];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
            const z = try self.b.constU64(0);
            const is_some = try self.b.cmp(.cmp_ne, lt, z);
            const both_some = try self.b.bitAnd(same_tag, is_some);

            const check_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            const res_var = self.allocVarId();
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(both_some, check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const l_in = try self.emitLoadTyped(lp, 8, inner_ty);
            const r_in = try self.emitLoadTyped(rp, 8, inner_ty);
            const in_eq = try self.emitGenericEq(l_in, r_in);
            try self.b.writeVar(res_var, self.b.current_block, in_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        .struct_ty => {
            _ = self.tctx.layoutOf(ty);
            const sid = self.tctx.types.items(.a)[ty];
            const f_start = self.tctx.structs.items(.field_start)[sid];
            const f_len = self.tctx.structs.items(.field_len)[sid];
            if (f_len == 0) return self.b.constU64(1);
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            var acc = try self.b.constU64(1);
            for (0..f_len) |idx| {
                const fi = f_start + idx;
                const foff = self.tctx.fields.items(.offset)[fi];
                const fty = self.tctx.fields.items(.ty)[fi];
                const lf = try self.emitLoadTyped(lp, foff, fty);
                const rf = try self.emitLoadTyped(rp, foff, fty);
                const feq = try self.emitGenericEq(lf, rf);
                acc = try self.b.bitAnd(acc, feq);
            }
            return acc;
        },
        .enum_ty => {
            if (!self.tctx.enumHasPayload(ty)) {
                return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
            }
            const eid = self.tctx.types.items(.a)[ty];
            const v_start = self.tctx.enums.items(.variant_start)[eid];
            const v_count = self.tctx.enums.items(.variant_count)[eid];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);

            const res_var = self.allocVarId();
            const done_blk = try self.b.createBlock();
            const payload_blk = try self.b.createBlock();
            // Tag equality is final for mismatches and unit variants. Only read active fields.
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(same_tag, payload_blk, done_blk);

            self.b.switchToBlock(payload_blk);
            try self.b.sealBlock(payload_blk);

            for (v_start..v_start + v_count) |vi| {
                const pl = self.tctx.enum_variants.items(.payload_len)[vi];
                if (pl == 0) continue;
                const discr = self.tctx.enum_variants.items(.discr)[vi];
                const ps = self.tctx.enum_variants.items(.payload_start)[vi];
                const is_v = try self.b.cmp(.cmp_eq, lt, try self.b.constU64(discr));
                const match_blk = try self.b.createBlock();
                const next_blk = try self.b.createBlock();
                try self.b.branch(is_v, match_blk, next_blk);

                self.b.switchToBlock(match_blk);
                try self.b.sealBlock(match_blk);
                var acc = try self.b.constU64(1);
                var off: u32 = 8;
                for (self.tctx.enum_payload_tys.items[ps .. ps + pl]) |pt| {
                    const fl = self.tctx.layoutOf(pt);
                    const al = @max(fl.@"align", 1);
                    off = (off +| (al - 1)) & ~(al - 1);
                    const lf = try self.emitLoadTyped(lp, off, pt);
                    const rf = try self.emitLoadTyped(rp, off, pt);
                    acc = try self.b.bitAnd(acc, try self.emitGenericEq(lf, rf));
                    off +|= fl.size;
                }
                try self.b.writeVar(res_var, self.b.current_block, acc);
                try self.b.jump(done_blk);

                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
            }
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        else => return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv)),
    }
}

// Publish before lowering fields so recursive Vec and Box edges emit calls.
pub fn structuralHelper(self: *FnLowerer, op: StructuralOp, ty: TypeId) anyerror!FnId {
    if (self.out.structural_fns.get(.{ .op = op, .ty = ty })) |id| return id;
    const name: []const u8 = switch (op) {
        .drop => "__blaze_drop",
        .clone => "__blaze_clone",
        .eq => "__blaze_eq",
        .debug => "__blaze_debug",
    };
    const params: []const IrType = if (op == .drop) &.{.ptr} else &.{ .ptr, .ptr };
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, @intCast(params.len), if (op == .eq) .u64 else .void);
    try self.out.structural_fns.put(self.gpa, .{ .op = op, .ty = ty }, id);
    var child = try self.helperBody(id, ty, name, params);
    defer child.deinit();
    const b = &child.b;
    const first = try b.param(0);
    const source = if (op == .drop) first else try b.param(1);
    b.switchToBlock(child.body_entry);
    const value = Val{ .kind = .agg_ptr, .ty = ty, .val = source };
    switch (op) {
        .drop => try child.visitFields(null, source, ty),
        .clone => try child.visitFields(first, source, ty),
        .eq => {
            const equal = try child.emitEqBody(.{ .kind = .agg_ptr, .ty = ty, .val = first }, value);
            return child.finishHelperBody(id, equal);
        },
        .debug => {
            const dest = Val{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = first };
            try child.emitDebugBody(dest, value, ty);
        },
    }
    return child.finishHelperBody(id, null);
}

pub fn helperBody(self: *FnLowerer, id: FnId, ty: TypeId, name: []const u8, params: []const IrType) !FnLowerer {
    var child = FnLowerer{
        .gpa = self.gpa,
        .ws = self.ws,
        .res = self.res,
        .tctx = self.tctx,
        .out = self.out,
        .opts = self.opts,
        .file_id = self.file_id,
        .scope = self.scope,
        .item_id = self.item_id,
        .self_ty = ty,
        .subst = .{},
        .abi = self.out.fn_abis.items[id],
        .b = try ssa.SsaBuilder.init(self.gpa, name, params, self.out.fn_abis.items[id].ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    errdefer child.deinit();
    const b = &child.b;
    child.alloca_blk = try b.createBlock();
    child.body_entry = try b.createBlock();
    b.switchToBlock(child.alloca_blk);
    try b.sealBlock(child.alloca_blk);
    return child;
}

pub fn finishHelperBody(self: *FnLowerer, id: FnId, result: ?ValueId) !FnId {
    const b = &self.b;
    try b.ret(result);
    b.switchToBlock(self.alloca_blk);
    try b.jump(self.body_entry);
    try b.sealBlock(self.body_entry);
    self.out.module.functions.items[id] = try b.finish();
    return id;
}

pub fn emitDeepClone(self: *FnLowerer, value: Val, ty: TypeId) anyerror!Val {
    if (self.tctx.isManuallyDrop(ty)) {
        const inner = self.tctx.types.items(.a)[ty];
        return self.cellValue(try self.emitDeepClone(try self.emitLoadTyped(value.val, 0, inner), inner), ty);
    }
    if (value.kind == .agg_ptr) {
        if (self.iterators.get(value.val)) |spec|
            return self.iteratorHandle(try self.cloneIterator(spec));
    }
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .cow_ty) {
        const b = &self.b;
        const result = try self.emitEntryAlloca(32, 8);
        const borrowed = try b.createBlock();
        const owned = try b.createBlock();
        const done = try b.createBlock();
        const cow_tag = try b.load64(value.val, 0);
        try b.branch(try b.cmp(.cmp_eq, cow_tag, try b.constU64(0)), borrowed, owned);
        b.switchToBlock(borrowed);
        try b.sealBlock(borrowed);
        try self.emitCopyBytes(result, value.val, 32);
        try b.jump(done);
        b.switchToBlock(owned);
        try b.sealBlock(owned);
        const owned_ty = try self.cowOwnedType(ty);
        const offset = try b.constU64(8);
        const src_buf = Val{ .kind = .agg_ptr, .ty = owned_ty, .val = try b.gep(value.val, offset, 1) };
        const cloned = try self.copyBuffer(owned_ty, src_buf);
        try b.store64(result, try b.constU64(1), 0);
        try self.emitCopyBytes(try b.gep(result, offset, 1), cloned.val, 24);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = ty, .val = result };
    }
    if (tag == .mutex_ty and self.tctx.types.items(.b)[ty] == 2) {
        const inner = self.tctx.types.items(.a)[ty];
        const state = try self.b.load64(value.val, 0);
        const one = try self.b.constU64(1);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, state, try self.b.constU64(std.math.maxInt(u64) - 1)));
        try self.b.store64(value.val, try self.b.add(state, one), 0);
        const payload = try self.emitDeepClone(try self.emitLoadTyped(value.val, 8, inner), inner);
        try self.b.store64(value.val, state, 0);
        return self.newLock(payload, ty);
    }
    if (tag == .box_ty) {
        if (self.tctx.types.items(.b)[ty] != 0) {
            // boxSlice and erased pairs do not promise a refcount header.
            if (!root.isPairType(self.tctx, ty))
                _ = try self.b.atomicRmwAdd(.u64, try self.b.sub(value.val, try self.b.constU64(16)), try self.b.constU64(1));
            return value;
        }
        if (self.tctx.isFatSlice(ty)) return self.boxSlice(value, "Box", self.tctx.derefType(ty));
        const inner = self.tctx.types.items(.a)[ty];
        const size = @max(self.tctx.layoutOf(inner).size, 8);
        const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
        try self.visitField(ptr, value.val, 0, inner);
        return .{ .kind = .scalar, .ty = ty, .val = ptr };
    }
    if (tag == .struct_ty or tag == .enum_ty) {
        if (self.tctx.structNameSym(ty)) |owner| {
            if (self.ws.interner.lookup("clone")) |sym| {
                if (self.lookupReceiverMethod(ty, owner, sym)) |method|
                    return self.emitGenericItemCall(method, ty, value, &.{}, null, ty);
            }
        }
    }
    if (tag == .weak_ty) {
        try weakRef(self, value.val, true);
        return value;
    }
    if (!self.tctx.isAggregate(ty)) return value;
    if (tag == .map_ty or tag == .set_ty) {
        // Collections store contiguous keys or (key, value) entries. Clone
        // those entries before publishing a mutable copy of shared storage.
        const key = self.tctx.types.items(.a)[ty];
        const entry = if (tag == .map_ty)
            try self.tctx.internTuple(self.gpa, &.{ key, self.tctx.types.items(.b)[ty] })
        else
            key;
        const entries = try self.tctx.internVec(self.gpa, entry);
        var cloned = try self.copyBuffer(entries, .{ .kind = .agg_ptr, .ty = entries, .val = value.val });
        cloned.ty = ty;
        return cloned;
    }
    if (tag == .vec_ty and self.tctx.types.items(.b)[ty] == 1) {
        const elem = self.bufferElem(ty);
        return self.vecIntoIter(try self.copyBuffer(try self.tctx.internVec(self.gpa, elem), value), elem);
    }
    if (tag == .vec_ty and self.isDeque(ty)) {
        const dest = try self.newDeque(self.bufferElem(ty));
        for (try self.dequeSlices(value)) |run| try self.extendVec(dest, run);
        return dest;
    }
    if (tag == .vec_ty or tag == .string_ty) return self.copyBuffer(ty, value);
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (tag == .struct_ty or tag == .enum_ty) {
        _ = try self.b.call(try self.structuralHelper(.clone, ty), .void, &.{ slot, value.val });
    } else {
        try self.visitFields(slot, value.val, ty);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn isMemDrop(self: *FnLowerer, segs: PathSegs) !bool {
    const root_node = self.tokSlice(segs.toks[0]);
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, root_node);
        if (self.lookupLocal(sym) != null or self.lookupBlockUse(sym) != null) return false;
        if (self.res.lookupInScope(self.scope, sym)) |item|
            return self.res.items.items(.kind)[item] != .fn_def;
        return true;
    }
    if (segs.len == 2) return std.mem.eql(u8, root_node, "mem") and try self.resolveFreeFnItem(segs) == null;
    return segs.len == 3 and (std.mem.eql(u8, root_node, "core") or std.mem.eql(u8, root_node, "std")) and
        std.mem.eql(u8, self.tokSlice(segs.toks[1]), "mem");
}

pub fn mayNeedDrop(self: *FnLowerer, ty: TypeId) bool {
    var visited: [64]TypeId = undefined;
    var len: usize = 0;
    return mayNeedDropDepth(self, ty, &visited, &len, false);
}

pub fn ownsWriter(self: *FnLowerer, ty: TypeId) bool {
    var visited: [64]TypeId = undefined;
    var len: usize = 0;
    return mayNeedDropDepth(self, ty, &visited, &len, true);
}

fn mayNeedDropDepth(self: *FnLowerer, ty: TypeId, visited: *[64]TypeId, visited_len: *usize, comptime writers: bool) bool {
    const tc = self.tctx;
    if (ty >= tc.types.len or std.mem.indexOfScalar(TypeId, visited[0..visited_len.*], ty) != null) return false;
    if (self.bufWriterInner(ty) != null) return true;
    const tag = tc.types.items(.tag)[ty];
    if (writers) switch (tag) {
        .option_ty, .mutex_ty, .cell_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
        else => return false,
    };
    const inner = tc.types.items(.a)[ty];
    const extra = tc.types.items(.b)[ty];
    switch (tag) {
        .string_ty, .vec_ty, .map_ty, .set_ty, .cow_ty => return true,
        .box_ty => return extra == 0 or !root.isPairType(tc, ty),
        .weak_ty => return true,
        .cell_ty => if (tc.isMaybeUninit(ty) or tc.isManuallyDrop(ty)) return false,
        .array, .option_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
        else => return false,
    }
    // Track the active path only. At the depth limit conservatively retain drop glue.
    if (visited_len.* == visited.len) return !writers;
    visited[visited_len.*] = ty;
    visited_len.* += 1;
    defer visited_len.* -= 1;
    if (tag == .tuple) {
        for (tc.extra_types.items[inner..][0..extra]) |elem|
            if (mayNeedDropDepth(self, elem, visited, visited_len, writers)) return true;
        return false;
    }
    if (tag != .struct_ty and tag != .enum_ty)
        return mayNeedDropDepth(self, inner, visited, visited_len, writers) or
            (tag == .result_ty and mayNeedDropDepth(self, extra, visited, visited_len, writers));

    if (!writers) {
        inline for (standard_streams) |stream| {
            if (tc.hostType(stream.guard) == ty) return false;
        }
        inline for ([_]resolve.HostType{ .Command, .Stdio, .File, .OwnedFd, .ChildStdin, .ChildStdout, .ChildStderr }) |host| {
            if (tc.hostType(host) == ty) return true;
        }
        if (tc.structNameSym(ty)) |owner| {
            const name = self.ws.interner.get(owner);
            if (std.mem.eql(u8, name, "$mpsc::Sender") or std.mem.eql(u8, name, "$mpsc::Receiver")) return true;
            if (self.ws.interner.lookup("Drop")) |ts| {
                if (self.ws.interner.lookup("drop")) |ms| {
                    if (self.lookupTraitMethod(ty, owner, ts, ms) != null) return true;
                }
            }
        }
    }
    if (tag == .struct_ty) {
        const start = tc.structs.items(.field_start)[inner];
        for (tc.fields.items(.ty)[start..][0..tc.structs.items(.field_len)[inner]]) |field_ty|
            if (mayNeedDropDepth(self, field_ty, visited, visited_len, writers)) return true;
        return false;
    }
    if (!tc.enumHasPayload(ty)) return false;
    const first = tc.enums.items(.variant_start)[inner];
    for (0..tc.enums.items(.variant_count)[inner]) |i| {
        const start = tc.enum_variants.items(.payload_start)[first + i];
        const len = tc.enum_variants.items(.payload_len)[first + i];
        for (tc.enum_payload_tys.items[start..][0..len]) |payload|
            if (mayNeedDropDepth(self, payload, visited, visited_len, writers)) return true;
    }
    return false;
}

fn weakRef(self: *FnLowerer, ptr: ValueId, comptime retain: bool) !void {
    const b = &self.b;
    const live = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, ptr, try b.constU64(0)), live, done);
    b.switchToBlock(live);
    try b.sealBlock(live);
    const weak = try b.sub(ptr, try b.constU64(8));
    const one = try b.constU64(1);
    if (retain) {
        _ = try b.atomicRmwAdd(.u64, weak, one);
    } else {
        const free = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.atomicRmwSub(.u64, weak, one), one), free, done);
        b.switchToBlock(free);
        try b.sealBlock(free);
        _ = try b.call(try self.helper(.box_free), .void, &.{try b.sub(ptr, try b.constU64(16))});
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dropValue(self: *FnLowerer, value: Val) anyerror!void {
    if (self.iterators.get(value.val)) |spec| {
        if (self.ownsDeque(spec)) return self.dropDequeIterator(spec);
    }
    const ty = value.ty;
    const tag = self.tctx.types.items(.tag)[ty];
    const inner = self.tctx.types.items(.a)[ty];
    const extra = self.tctx.types.items(.b)[ty];
    const b = &self.b;
    if (self.bufWriterInner(ty)) |writer_ty| {
        const ptr = try b.load64(value.val, 0);
        const release = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, ptr, try b.constU64(0)), done, release);
        b.switchToBlock(release);
        try b.sealBlock(release);
        _ = try self.bufferedWrite(value, writer_ty, null);
        _ = try b.call(try self.helper(.box_free), .void, &.{ptr});
        try self.visitField(null, value.val, 24, writer_ty);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .weak_ty) return weakRef(self, value.val, false);
    if (tag == .box_ty and extra == 1) {
        if (root.isPairType(self.tctx, ty)) return;
        const last = try b.createBlock();
        const done = try b.createBlock();
        const strong = try b.sub(value.val, try b.constU64(16));
        const one = try b.constU64(1);
        try b.branch(try b.cmp(.cmp_eq, try b.atomicRmwSub(.u64, strong, one), one), last, done);
        b.switchToBlock(last);
        try b.sealBlock(last);
        try self.visitField(null, value.val, 0, inner);
        try weakRef(self, value.val, false);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .box_ty and extra == 0) {
        if (value.kind == .slice) {
            const elem = self.tctx.sliceElemType(ty) orelse return error.UnsupportedConstruct;
            return self.dropSequence(value.val, value.len, value.len, elem);
        }
        // An erased box stores its vtable separately from the allocation.
        if (value.kind == .dyn_obj)
            try dropDynObject(self, value)
        else
            try self.visitField(null, value.val, 0, inner);
        _ = try b.call(try self.helper(.box_free), .void, &.{value.val});
        return;
    }
    if (tag == .map_ty or tag == .set_ty) {
        const elem = if (tag == .map_ty) try self.tctx.internTuple(self.gpa, &.{ inner, extra }) else inner;
        return self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), try b.load64(value.val, 16), elem);
    }
    if (tag == .vec_ty and extra == 1) {
        try self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), null, inner);
        return freeSequenceStorage(self, try b.load64(value.val, 24), try b.load64(value.val, 16), self.tctx.layoutOf(inner).size);
    }
    if (tag == .cow_ty) {
        const owned = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(try b.load64(value.val, 0), owned, done);
        b.switchToBlock(owned);
        try b.sealBlock(owned);
        const elem = if (inner == typeck.TY_STR) typeck.TY_U8 else inner;
        try self.dropSequence(try b.load64(value.val, 8), try b.load64(value.val, 16), try b.load64(value.val, 24), elem);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .vec_ty and self.isDeque(ty)) {
        const runs = try self.dequeSlices(value);
        try self.dropSequence(runs[0].val, runs[0].len, null, inner);
        return self.dropSequence(runs[1].val, runs[1].len, try b.load64(value.val, 16), inner);
    }
    if (tag == .string_ty or (tag == .vec_ty and extra == 0))
        return self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), try b.load64(value.val, 16), self.bufferElem(ty));
    if (tag == .cell_ty and !self.tctx.isMaybeUninit(ty) and !self.tctx.isManuallyDrop(ty)) return self.visitField(null, value.val, 0, inner);
    if (tag == .array) return self.dropSequence(value.val, try b.constU64(extra), null, inner);
    if (tag == .tuple or tag == .option_ty or tag == .result_ty)
        return self.visitFields(null, value.val, ty);
    if (tag != .struct_ty and tag != .enum_ty) return;
    // Standard stream guards borrow their descriptors. Never close them.
    inline for (standard_streams) |stream| {
        if (self.tctx.hostType(stream.guard) == ty) return;
    }
    // Closing a pipe before wait allows the peer to observe EOF or EPIPE.
    if (self.tctx.hostType(.Command) == ty) return self.dropCommand(value.val);
    if (self.tctx.hostType(.Stdio) == ty or self.tctx.hostType(.File) == ty) return runtime_helpers.closeOwned(b, value.val, 0);
    inline for ([_]resolve.HostType{ .OwnedFd, .ChildStdin, .ChildStdout, .ChildStderr }) |owned| {
        if (self.tctx.hostType(owned) == ty) {
            _ = try self.b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try self.b.load32(value.val, 0)});
            return;
        }
    }
    if (self.tctx.structNameSym(ty)) |sym| {
        const name = self.ws.interner.get(sym);
        if (std.mem.eql(u8, name, "$mpsc::Receiver") or std.mem.eql(u8, name, "$mpsc::Sender")) {
            const ChannelState = @import("stdlib.zig").ChannelState;
            const queue = if (value.kind == .scalar) value.val else try b.load64(value.val, 0);
            const state = try b.load64(queue, ChannelState.offset);
            const next = if (std.mem.eql(u8, name, "$mpsc::Receiver"))
                try b.bitOr(state, try b.constU64(ChannelState.receiver_closed))
            else
                try b.sub(state, try b.constU64(ChannelState.sender_step));
            try b.store64(queue, next, ChannelState.offset);
            if (value.kind != .scalar) try b.store64(value.val, try b.constU64(0), 0);
            return;
        }
    }
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    if (self.ws.interner.lookup("Drop")) |trait_sym| {
        const method = try self.ws.interner.intern(self.gpa, "drop");
        if (self.lookupTraitMethod(ty, owner, trait_sym, method)) |item|
            _ = try self.emitGenericItemCall(item, ty, value, &.{}, null, typeck.TY_VOID);
    }
    // Drop sees the intact value. Its mutations determine which fields remain live.
    if (value.kind == .agg_ptr)
        _ = try b.call(try self.structuralHelper(.drop, ty), .void, &.{value.val});
}

fn visitSequence(self: *FnLowerer, dest: ?ValueId, ptr: ValueId, len: ValueId, elem: TypeId, stride: u32) anyerror!void {
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const target = if (dest) |out| try b.gep(out, i, stride) else null;
    try self.visitField(target, try b.gep(ptr, i, stride), 0, elem);
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dropSequence(self: *FnLowerer, ptr: ValueId, len: ValueId, capacity: ?ValueId, elem: TypeId) anyerror!void {
    const stride = self.tctx.layoutOf(elem).size;
    if (self.mayNeedDrop(elem)) try visitSequence(self, null, ptr, len, elem, stride);
    if (capacity) |cap| try freeSequenceStorage(self, ptr, cap, stride);
}

fn freeSequenceStorage(self: *FnLowerer, ptr: ValueId, cap: ValueId, stride: u32) anyerror!void {
    const b = &self.b;
    const bytes = try b.mul(cap, try b.constU64(@max(1, stride)));
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(bytes, release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    _ = try b.call(try self.helper(.box_free), .void, &.{ptr});
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

// A destination requests a deep clone. Without one, consume each live field.
pub fn visitField(self: *FnLowerer, dest: ?ValueId, source: ValueId, offset: u32, ty: TypeId) anyerror!void {
    if (ty == typeck.TY_VOID or (dest == null and !self.mayNeedDrop(ty))) return;
    const child = try self.emitLoadTyped(source, offset, ty);
    if (dest) |out| try self.emitStoreTyped(out, offset, ty, try self.emitDeepClone(child, ty)) else try self.dropValue(child);
}

pub fn visitFields(self: *FnLowerer, dest: ?ValueId, source: ValueId, ty: TypeId) anyerror!void {
    return walkFields(self, if (dest) |out| .{ .clone = out } else .drop, source, ty);
}

pub fn dropWriters(self: *FnLowerer, value: Val) anyerror!void {
    if (self.bufWriterInner(value.ty) != null) return self.dropValue(value);
    const tag = self.tctx.types.items(.tag)[value.ty];
    if (tag == .mutex_ty or tag == .cell_ty) return @as(FieldAction, .writers).field(self, value.val, if (tag == .mutex_ty) 8 else 0, self.tctx.types.items(.a)[value.ty]);
    try walkFields(self, .writers, value.val, value.ty);
}

const FieldAction = union(enum) {
    writers,
    clone: ValueId,
    drop,
    hash: struct { hasher: Val, helpers: *HashHelpers },

    fn field(action: FieldAction, self: *FnLowerer, source: ValueId, offset: u32, ty: TypeId) anyerror!void {
        if (ty == typeck.TY_VOID) return;
        switch (action) {
            .clone => |out| try self.visitField(out, source, offset, ty),
            .drop => try self.visitField(null, source, offset, ty),
            .writers => if (ownsWriter(self, ty)) try dropWriters(self, try self.emitLoadTyped(source, offset, ty)),
            .hash => |h| try hashValue(self, try self.emitLoadTyped(source, offset, ty), h.hasher, ty, h.helpers),
        }
    }
};

fn walkFields(self: *FnLowerer, action: FieldAction, source: ValueId, ty: TypeId) anyerror!void {
    const tag = self.tctx.types.items(.tag)[ty];
    const data = self.tctx.types.items(.a)[ty];
    const extra = self.tctx.types.items(.b)[ty];
    if (tag == .option_ty or tag == .result_ty or tag == .enum_ty) {
        const discr = try self.b.load64(source, 0);
        switch (action) {
            .clone => |out| try self.b.store64(out, discr, 0),
            .drop, .writers => {},
            .hash => |h| try hashScalar(self, h.hasher, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = discr }),
        }
        const count: u32 = switch (tag) {
            .option_ty => 1,
            .result_ty => 2,
            else => self.tctx.enums.items(.variant_count)[data],
        };
        const done = try self.b.createBlock();
        for (0..count) |i| {
            const vi = if (tag == .enum_ty) self.tctx.enums.items(.variant_start)[data] + i else 0;
            const len = if (tag == .enum_ty) self.tctx.enum_variants.items(.payload_len)[vi] else 1;
            if (len == 0) continue;
            const expected: u64 = switch (tag) {
                .option_ty => 1,
                .result_ty => i,
                else => self.tctx.enum_variants.items(.discr)[vi],
            };
            const active = try self.b.createBlock();
            const next = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_eq, discr, try self.b.constU64(expected)), active, next);
            self.b.switchToBlock(active);
            try self.b.sealBlock(active);
            var offset: u32 = 8;
            for (0..len) |j| {
                const pt = if (tag == .enum_ty)
                    self.tctx.enum_payload_tys.items[self.tctx.enum_variants.items(.payload_start)[vi] + j]
                else if (i == 0) data else extra;
                const layout = self.tctx.layoutOf(pt);
                offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
                try action.field(self, source, offset, pt);
                offset += layout.size;
            }
            try self.b.jump(done);
            self.b.switchToBlock(next);
            try self.b.sealBlock(next);
        }
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    } else if (tag == .struct_ty or tag == .tuple) {
        const count = if (tag == .tuple) extra else self.tctx.structs.items(.field_len)[data];
        for (0..count) |i| {
            const field = self.tupleField(ty, @intCast(i)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            try action.field(self, source, field.offset, field.ty);
        }
    } else if (action == .clone) {
        const out = action.clone;
        if (tag == .array and !canCopyArrayElement(self, data)) {
            const layout = self.tctx.layoutOf(data);
            const stride = std.mem.alignForward(u32, layout.size, @max(1, layout.@"align"));
            if (extra > 8) return visitSequence(self, out, source, try self.b.constU64(extra), data, stride);
            for (0..extra) |i| try self.visitField(out, source, @as(u32, @intCast(i)) * stride, data);
            return;
        }
        try self.emitCopyBytes(out, source, self.tctx.layoutOf(ty).size);
    }
}

fn canCopyArrayElement(self: *FnLowerer, ty: TypeId) bool {
    const tc = self.tctx;
    if (tc.isInt(ty) or tc.isFloat(ty) or ty == typeck.TY_BOOL or ty == typeck.TY_CHAR or ty == typeck.TY_VOID) return true;
    if (tc.types.items(.tag)[ty] != .enum_ty or tc.enumHasPayload(ty)) return false;
    const owner = tc.structNameSym(ty) orelse return true;
    const sym = self.ws.interner.lookup("clone") orelse return true;
    return self.lookupReceiverMethod(ty, owner, sym) == null;
}

pub const TargetTrait = enum { Into, AsRef, AsMut, RangeBounds };

// RangeFull has no element field. Recover T from the receiver's declared
// R: RangeBounds<T> before constructing either Bound<&T>, even for '..'.
pub fn rangeBoundsTarget(self: *FnLowerer, receiver_node: NodeIndex, receiver_ty: TypeId) !TypeId {
    return self.traitBoundTarget(receiver_node, receiver_ty, .RangeBounds);
}

pub fn traitBoundTarget(self: *FnLowerer, receiver: NodeIndex, recv_ty: TypeId, trait: TargetTrait) !TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    var node = receiver;
    while (node != parser.null_node and tags[node] == .expr_paren) node = lhs[node];
    const name = try self.localPathSym(node);
    const item_kind = if (self.item_id != NONE) self.res.items.items(.kind)[self.item_id] else .fn_def;
    if ((name == .empty and trait == .Into) or self.macro_ast != null or self.item_id == NONE or
        (item_kind != .fn_def and item_kind != .method_def) or
        self.res.items.items(.file_id)[self.item_id] != self.file_id) return typeck.TY_ERROR;
    const function = self.res.items.items(.ast_node)[self.item_id];
    const info = a.fnInfo(function);
    if (info.body == parser.null_node) return typeck.TY_ERROR;
    const implementation = self.res.items.items(.impl_node)[self.item_id];
    const local = try typeck.extractFnGenericParams(self.gpa, self.ws, self.file_id, function);
    const outer: typeck.GenericParamList = if (implementation == parser.null_node) .{} else try typeck.extractImplGenericParams(self.gpa, self.ws, self.file_id, implementation);
    if (local.len == 0 and outer.len == 0) return typeck.TY_ERROR;

    // Prefer the declared parameter when two generics instantiate to the same type.
    var declared: SymId = .empty;
    for (info.params) |p| {
        if (name == .empty or lhs[p] == parser.null_node or try typeck.extractPatNameSym(self.gpa, self.ws, self.file_id, lhs[p]) != name) continue;
        var ty = rhs[p];
        while (ty != parser.null_node and tags[ty] == .ty_ref) ty = lhs[ty];
        if (ty == parser.null_node or tags[ty] != .ty_path or rhs[ty] != lhs[ty] + 1) return typeck.TY_ERROR;
        declared = self.ws.interner.lookup(self.tokSlice(lhs[ty])) orelse return typeck.TY_ERROR;
        break;
    }
    if (trait == .Into and declared == .empty) return typeck.TY_ERROR;

    const main = a.nodes.items(.main_tok);
    var target = typeck.TY_ERROR;
    for ([_]typeck.GenericParamList{ local, outer }, 0..) |params, scope_idx| {
        for (params.syms[0..params.len], 0..) |sym, idx| {
            if (params.is_const[idx] or (declared != .empty and declared != sym)) continue;
            // Associated Item bindings can leave the loop variable's parameter
            // unsubstituted. Accept only an unambiguous target across candidates.
            if (trait != .Into) {
                if (self.subst.lookup(sym)) |concrete| {
                    const base = self.tctx.derefAll(concrete);
                    const tag = self.tctx.types.items(.tag)[base];
                    if (base != typeck.TY_ERROR and base != typeck.TY_VOID and tag != .generic_param and tag != .type_var and base != self.tctx.derefAll(recv_ty)) continue;
                }
            }
            const generic = self.ws.interner.get(sym);
            try self.scanTraitBounds(trait, generic, info.name_tok + 1, main[info.body], &target);
            if (scope_idx == 1) try self.scanTraitBounds(trait, generic, main[implementation] + 1, main[function], &target);
        }
    }
    return target;
}

// Only inspect top-level predicates in the generic list and where clause.
pub const Bounds = struct {
    start: u32,
    end: u32,
    i: u32,
    depth: u32 = 0,
    in_where: bool = false,
    matching: bool = false,
    bound_start: u32 = 0,

    pub fn advance(b: *Bounds, tag: lexer.TokenTag) void {
        switch (tag) {
            .lt, .l_paren, .l_bracket, .l_brace => b.depth += 1,
            .gt, .r_paren, .r_bracket, .r_brace => b.depth -|= 1,
            .shr => b.depth -|= 2,
            else => {},
        }
    }

    pub fn next(b: *Bounds, lower: *FnLowerer, generic: []const u8) ?u32 {
        const tags = lower.lexed().tokens.items(.tag);
        while (b.i < b.end) {
            const i = b.i;
            b.i += 1;
            if (b.depth == 0 and tags[i] == .l_brace) return null;
            if (b.depth == 0 and tags[i] == .kw_where) b.in_where = true;
            const level: u32 = if (b.in_where) 0 else 1;
            if (b.depth == level and (b.in_where or tags[b.start] == .lt)) {
                if (tags[i] == .comma) b.matching = false;
                if (i + 1 < b.end and tags[i + 1] == .colon and i > b.start and
                    (tags[i - 1] == .lt or tags[i - 1] == .comma or tags[i - 1] == .kw_where))
                {
                    b.matching = std.mem.eql(u8, lower.tokSlice(i), generic);
                    b.bound_start = i + 2;
                }
                if (b.matching and tags[i] == .plus) b.bound_start = i + 1;
            }
            const found = b.matching and i == b.bound_start;
            b.advance(tags[i]);
            if (!b.in_where and b.depth == 0) b.matching = false;
            if (found) return i;
        }
        return null;
    }
};

pub fn scanTraitBounds(self: *FnLowerer, trait: TargetTrait, generic: []const u8, start: u32, end: u32, target: *TypeId) !void {
    const tags = self.lexed().tokens.items(.tag);
    const module: []const u8 = if (trait == .RangeBounds) "ops" else "convert";
    var bounds = Bounds{ .start = start, .end = end, .i = start };
    while (bounds.next(self, generic)) |bound| {
        var path = bound;
        if (std.mem.eql(u8, self.tokSlice(path), "::")) path += 1;
        if (path + 5 < end and (std.mem.eql(u8, self.tokSlice(path), "core") or std.mem.eql(u8, self.tokSlice(path), "std")) and
            std.mem.eql(u8, self.tokSlice(path + 1), "::") and std.mem.eql(u8, self.tokSlice(path + 2), module) and
            std.mem.eql(u8, self.tokSlice(path + 3), "::")) path += 4;
        if (path + 1 >= end or !std.mem.eql(u8, self.tokSlice(path), @tagName(trait)) or tags[path + 1] != .lt) continue;
        const first = path + 2;
        const level = bounds.depth;
        // Skip the qualified prefix so the first advance opens '<'.
        bounds.i = path + 1;
        while (bounds.i < end) {
            const i = bounds.i;
            const depth = bounds.depth;
            bounds.advance(tags[i]);
            bounds.i += 1;
            if (bounds.depth > level) continue;
            // Include a shared >> only when it also closes the target.
            if (i == first) return error.UnsupportedConstruct;
            const stop = if (depth > level + 1) i + 1 else if (tags[i - 1] == .comma) i - 1 else i;
            const inner = try self.resolveTypeSpan(first, stop);
            const ty = if (trait == .Into or trait == .RangeBounds or inner == typeck.TY_ERROR) inner else if (inner == typeck.TY_STR and std.mem.eql(u8, self.tokSlice(stop - 1), "Path"))
                try self.tctx.internPathRef(self.gpa, trait == .AsMut)
            else
                try self.tctx.internRef(self.gpa, inner, trait == .AsMut);
            if (target.* != typeck.TY_ERROR and target.* != ty) return error.UnsupportedConstruct;
            target.* = ty;
            break;
        }
    }
}

pub fn readSpec(self: *FnLowerer) !MonoFnSpec {
    var spec = MonoFnSpec{
        .kind = .runtime_helper,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_U8,
        .param_len = 2,
        .ret_ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)),
    };
    spec.params[0] = .{ .name = .empty, .ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true), .is_self = true, .self_is_ref = true };
    spec.params[1] = .{ .name = .empty, .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U8), true), .is_self = false, .self_is_ref = false };
    return spec;
}

pub fn readOwner(self: *FnLowerer, ty: TypeId) !SymId {
    if (self.tctx.structNameSym(ty)) |sym| return sym;
    const item = receiverItem(self.tctx, ty);
    if (item == NONE) return error.UnsupportedConstruct;
    return self.res.items.items(.name)[item];
}

pub fn readImpl(self: *FnLowerer, ty: TypeId, owner: SymId, spec: *const MonoFnSpec) anyerror!FnId {
    const method = self.ws.interner.lookup("read") orelse return error.UnknownFunction;
    const item = self.lookupReceiverMethod(ty, owner, method) orelse return error.UnknownFunction;
    const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const actual = self.out.fn_specs.items[id];
    if (actual.param_len != 2 or !actual.params[0].self_is_ref or actual.params[1].ty != spec.params[1].ty or
        actual.ret_ty != spec.ret_ty) return error.UnsupportedConstruct;
    return id;
}

fn dynIteratorFn(self: *FnLowerer, ty: TypeId, item: TypeId) anyerror!FnId {
    const name = "__blaze_dyn_iter_next";
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
    var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr });
    defer child.deinit();
    const b = &child.b;
    const dest = try b.param(0);
    const source = Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = try b.param(1) };
    b.switchToBlock(child.body_entry);
    const option = try self.tctx.internOption(self.gpa, item);
    const result = switch (self.tctx.types.items(.tag)[ty]) {
        .vec_ty => (try child.iteratorMethod(source, "next", &.{}, option)) orelse return error.UnsupportedConstruct,
        .range_ty => blk: {
            if (self.tctx.rangeKind(ty) != .exclusive) return error.UnsupportedConstruct;
            var range = (try child.iteratorSource(source, false)) orelse return error.UnsupportedConstruct;
            range.borrow = false;
            const next = try child.consumeIterator(range, .next, option);
            const step = try b.load64(next.val, 0);
            if (item == typeck.TY_U128 or item == typeck.TY_I128) {
                const lo = try child.emitLoadTyped(source.val, 0, item);
                const advanced = try child.wideBinary(.plus, lo, .{ .kind = .int128, .ty = item, .val = step, .len = try b.constU64(0) });
                try child.emitStoreTyped(source.val, 0, item, advanced);
            } else {
                // Scalar range endpoints occupy a word even for narrow integers.
                try b.store64(source.val, try b.add(range.source.val, step), 0);
            }
            break :blk next;
        },
        else => try child.pollIterator((try child.iteratorSource(source, false)) orelse return error.UnsupportedConstruct),
    };
    if (result.ty != option) return error.UnsupportedConstruct;
    try child.emitStoreTyped(dest, 0, option, result);
    return child.finishHelperBody(id, null);
}

pub fn dynReadFn(self: *FnLowerer, ty: TypeId) anyerror!FnId {
    const fd = self.readableFd(ty);
    const spec = try self.readSpec();
    if (!fd and ty != typeck.TY_SLICE_U8 and self.tctx.io_repeat != ty) {
        const owner = try self.readOwner(ty);
        const sym = self.ws.interner.get(owner);
        if (!std.mem.eql(u8, sym, "$std::io::BufReader") and !std.mem.eql(u8, sym, "$std::io::Take")) {
            return self.readImpl(ty, owner, &spec);
        }
    }
    const name: []const u8 = if (fd) "__blaze_dyn_read_fd" else "__blaze_dyn_read_buffer";
    const abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, abi.ssa_param_count, abi.ssa_ret_type);
    var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr, .ptr, .u64 });
    defer child.deinit();
    const b = &child.b;
    const dest = try b.param(0);
    const source = try b.param(1);
    const buffer = Val{ .kind = .slice, .ty = spec.params[1].ty, .val = try b.param(2), .len = try b.param(3) };
    b.switchToBlock(child.body_entry);
    const result = try child.readFromPlace(source, ty, buffer);
    try child.emitStoreTyped(dest, 0, spec.ret_ty, result);
    return child.finishHelperBody(id, null);
}

pub fn virtualMethods(self: *FnLowerer, ty: TypeId) ![]const ItemId {
    const inner = self.tctx.derefAll(ty);
    const encoded = self.tctx.types.items(.b)[inner];
    if (encoded == 0 or self.tctx.dynTraitSym(inner) == self.ws.interner.lookup("Iterator"))
        return error.UnsupportedConstruct;
    const slots = self.res.virtual_methods.get(encoded - 1) orelse return &.{};
    return slots.items;
}

pub fn dynImpl(self: *FnLowerer, concrete: TypeId, trait: ItemId) ?resolve.TraitImplRow {
    const owner = receiverItem(self.tctx, concrete);
    var next = self.res.first_impl.get(owner);
    while (next) |index| {
        const row = self.res.trait_impls.items[index];
        if (row.trait_item == trait) return row;
        next = row.next_for_owner;
    }
    next = self.res.first_blanket_impl.get(trait);
    while (next) |index| {
        const row = self.res.trait_impls.items[index];
        next = row.next_for_owner;
        const bound = row.blanket_bound orelse continue;
        if (bound == .empty or self.res.hasItemTraitImpl(owner, bound)) return row;
    }
    return null;
}

pub const DynOverrides = std.AutoHashMapUnmanaged(struct { trait: ItemId, name: SymId }, ItemId);

pub fn collectDynOverrides(self: *FnLowerer, concrete: TypeId, trait: ItemId, overrides: *DynOverrides) !void {
    const implementation = self.dynImpl(concrete, trait) orelse {
        // The flattened slot walk checks every contributing ancestor.
        const parents = self.res.trait_supertraits.get(trait) orelse return error.UnsupportedConstruct;
        for (parents.items) |parent| {
            const slots = self.res.virtual_methods.get(parent) orelse continue;
            if (slots.items.len != 0) return;
        }
        return error.UnsupportedConstruct;
    };
    const file = implementation.file_id;
    const tree = &self.ws.files.items(.ast)[file];
    for (tree.implInfo(implementation.impl_node).members) |member| {
        if (tree.nodes.items(.tag)[member] != .item_fn) continue;
        const id = self.res.item_by_node.get(.{ .file = file, .node = member }) orelse continue;
        try overrides.put(self.gpa, .{ .trait = trait, .name = self.res.items.items(.name)[id] }, id);
    }
}

const vtable_magic: u32 = 0x425A5654;
const vtable_tail_bytes = 16;

fn dynDropInPlaceFn(self: *FnLowerer, concrete: TypeId) anyerror!FnId {
    const name = "__blaze_dyn_drop_in_place";
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 1, .void);
    var child = try self.helperBody(id, concrete, name, &.{.ptr});
    defer child.deinit();
    const raw = try child.b.param(0);
    child.b.switchToBlock(child.body_entry);
    if (self.mayNeedDrop(concrete)) {
        const val = if (self.tctx.isAggregate(concrete))
            Val{ .kind = .agg_ptr, .ty = concrete, .val = raw }
        else
            try child.emitLoadTyped(raw, 0, concrete);
        try child.dropValue(val);
    }
    return child.finishHelperBody(id, null);
}

// Keep slot zero at the table address. The str_ptr extent includes the
// destructor relocation so reachability follows it along with the methods.
fn addVtableWithMeta(self: *FnLowerer, callees: []const FnId, concrete: TypeId) !struct { offset: u32, byte_len: u32 } {
    const drop = try dynDropInPlaceFn(self, concrete);
    const module = &self.out.module;
    const start = try module.addVtable(self.gpa, callees);
    if (module.rodata.items.len > NONE - vtable_tail_bytes) return error.RodataTooLarge;
    _ = try module.addVtable(self.gpa, &.{drop});
    const layout = self.tctx.layoutOf(concrete);
    var tail: [12]u8 = undefined;
    std.mem.writeInt(u32, tail[0..4], vtable_magic, .little);
    std.mem.writeInt(u32, tail[4..8], layout.size, .little);
    std.mem.writeInt(u32, tail[8..12], layout.@"align", .little);
    try module.rodata.appendSlice(self.gpa, &tail);
    return .{ .offset = start, .byte_len = @intCast(module.rodata.items.len - start) };
}

fn relativeTarget(self: *FnLowerer, entry: ValueId) !ValueId {
    const b = &self.b;
    const shift = try b.constU64(32);
    const delta = try b.asr(try b.shl(try b.load32(entry, 0), shift), shift);
    return b.gep(entry, delta, 1);
}

fn dropDynObject(self: *FnLowerer, value: Val) anyerror!void {
    const trait_ty = self.tctx.derefAll(value.ty);
    const sym = self.tctx.dynTraitSym(value.ty) orelse return error.UnsupportedConstruct;
    const name = self.ws.interner.get(sym);
    const read = std.mem.eql(u8, name, "std::io::Read") or
        (std.mem.eql(u8, name, "Read") and self.res.traitMethods(sym).len == 0);
    const iterator = self.tctx.dynIteratorItem(self.ws, value.ty) != null;
    const count: u32 = if (read or iterator) 1 else @intCast((try self.virtualMethods(value.ty)).len);
    const b = &self.b;
    const done = try b.createBlock();
    if (!iterator and (read or count == 0 or self.opts.collect_errors > 1)) {
        const check = try b.createBlock();
        const invoke = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ne, value.len, try b.constU64(0)), check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const entry = try b.gep(value.len, try b.constU64(count), 4);
        try b.branch(try b.cmp(.cmp_eq, try b.load32(entry, 4), try b.constU64(vtable_magic)), invoke, done);
        b.switchToBlock(invoke);
        try b.sealBlock(invoke);
        _ = try b.callIndirect(try relativeTarget(self, entry), .void, &.{value.val});
        try b.jump(done);
    } else {
        // Neither lazy tables nor iter.zig's single-slot tables guarantee a
        // trailer. Snapshot before lowering destructors can grow the cache.
        const Candidate = struct { offset: u32, len: u32, ty: TypeId };
        var tables: std.ArrayList(Candidate) = .empty;
        defer tables.deinit(self.gpa);
        var lazy: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer lazy.deinit(self.gpa);
        if (!iterator) {
            const trait_item = self.tctx.types.items(.b)[trait_ty] - 1;
            for (self.out.lazy_vtables.items) |vt| {
                if (vt.trait_item != trait_item) continue;
                try lazy.put(self.gpa, vt.rodata_start, {});
                try tables.append(self.gpa, .{ .offset = vt.rodata_start, .len = vt.items_len * 4, .ty = vt.concrete_ty });
            }
        }
        var it = self.out.vtable_cache.iterator();
        while (it.next()) |entry| {
            const offset = entry.value_ptr.*;
            if (entry.key_ptr.trait_ty != trait_ty or lazy.contains(offset)) continue;
            try tables.append(self.gpa, .{ .offset = offset, .len = count * 4 + vtable_tail_bytes, .ty = entry.key_ptr.concrete_ty });
        }
        for (tables.items) |table| {
            if (!self.mayNeedDrop(table.ty)) continue;
            const invoke = try b.createBlock();
            const next = try b.createBlock();
            const address = try b.strPtr(table.offset, table.len);
            try b.branch(try b.cmp(.cmp_eq, value.len, address), invoke, next);
            b.switchToBlock(invoke);
            try b.sealBlock(invoke);
            _ = try b.call(try dynDropInPlaceFn(self, table.ty), .void, &.{value.val});
            try b.jump(done);
            b.switchToBlock(next);
            try b.sealBlock(next);
        }
        try b.jump(done);
    }
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn coerceToDynTrait(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
    const trait_sym = self.tctx.dynTraitSym(target_ty) orelse return error.UnsupportedConstruct;
    if (v.kind == .dyn_obj) {
        if (self.tctx.derefAll(v.ty) != self.tctx.derefAll(target_ty)) return error.UnsupportedConstruct;
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = v.len };
    }
    const concrete = self.tctx.derefType(v.ty);
    // A place containing an erased object points at both words. A concrete
    // Box<T> already carries the heap address expected by T’s methods.
    if (self.tctx.isFatDyn(v.ty) or self.tctx.isFatDyn(concrete)) {
        const pair_ty = if (self.tctx.isFatDyn(v.ty)) v.ty else concrete;
        if (self.tctx.derefAll(pair_ty) != self.tctx.derefAll(target_ty)) return error.UnsupportedConstruct;
        return self.emitLoadTyped(v.val, 0, target_ty);
    }
    if (self.tctx.types.items(.tag)[target_ty] == .box_ty and
        (v.kind != .scalar or self.tctx.types.items(.tag)[v.ty] != .box_ty or self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[target_ty]))
        return error.UnsupportedConstruct;
    if (v.kind != .agg_ptr and (v.kind != .scalar or concrete == v.ty)) return error.UnsupportedConstruct;
    const trait_name = self.ws.interner.get(trait_sym);
    const is_read = std.mem.eql(u8, trait_name, "std::io::Read") or (std.mem.eql(u8, trait_name, "Read") and self.res.traitMethods(trait_sym).len == 0);
    if (is_read and concrete != typeck.TY_SLICE_U8 and self.tctx.types.items(.tag)[concrete] == .ref_mut)
        return self.coerceToDynTrait(try self.emitLoadTyped(v.val, 0, concrete), target_ty);
    const key = VtableKey{ .concrete_ty = concrete, .trait_ty = self.tctx.derefAll(target_ty) };
    const iterator_item = self.tctx.dynIteratorItem(self.ws, target_ty);
    const special = is_read or iterator_item != null;
    const methods: []const ItemId = if (special) &.{} else try self.virtualMethods(target_ty);
    if (self.out.vtable_cache.get(key)) |offset| {
        const count: usize = if (special) 1 else methods.len;
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(offset, @intCast(count * 4 + vtable_tail_bytes)) };
    }
    const table = blk: {
        if (special) {
            const callee = if (iterator_item) |item| try dynIteratorFn(self, concrete, item) else try self.dynReadFn(concrete);
            break :blk try addVtableWithMeta(self, &.{callee}, concrete);
        }
        if (methods.len == 0) break :blk try addVtableWithMeta(self, &.{}, concrete);
        const trait_item = self.tctx.types.items(.b)[key.trait_ty] - 1;
        var overrides: DynOverrides = .empty;
        defer overrides.deinit(self.gpa);
        var checked: std.AutoHashMapUnmanaged(ItemId, void) = .empty;
        defer checked.deinit(self.gpa);
        try checked.put(self.gpa, trait_item, {});
        try self.collectDynOverrides(concrete, trait_item, &overrides);
        const callees = try self.gpa.alloc(FnId, methods.len);
        defer self.gpa.free(callees);
        for (methods, callees) |declaration, *callee| {
            const method = self.res.items.items(.name)[declaration];
            const slot_trait = self.res.virtual_method_trait.get(declaration) orelse trait_item;
            if (!(try checked.getOrPut(self.gpa, slot_trait)).found_existing)
                try self.collectDynOverrides(concrete, slot_trait, &overrides);
            const item = overrides.get(.{ .trait = slot_trait, .name = method }) orelse default: {
                const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[declaration]];
                if (tree.fnInfo(self.res.items.items(.ast_node)[declaration]).body == parser.null_node)
                    return error.UnsupportedConstruct;
                break :default declaration;
            };
            callee.* = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, concrete, @splat(typeck.TY_ERROR));
        }
        break :blk try addVtableWithMeta(self, callees, concrete);
    };
    try self.out.vtable_cache.put(self.gpa, key, table.offset);
    return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(table.offset, table.byte_len) };
}

pub fn emitDynCall(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    return self.emitDynCallPrepared(recv, name, args, null);
}

pub fn emitDynCallPrepared(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, prepared: ?Val) anyerror!Val {
    const trait_sym = self.tctx.dynTraitSym(recv.ty) orelse return error.UnsupportedConstruct;
    const trait_name = self.ws.interner.get(trait_sym);
    const is_read = std.mem.eql(u8, trait_name, "std::io::Read") or (std.mem.eql(u8, trait_name, "Read") and self.res.traitMethods(trait_sym).len == 0);
    var slot: u64 = 0;
    const spec = if (is_read) blk: {
        if (!std.mem.eql(u8, name, "read")) return error.UnknownFunction;
        break :blk try self.readSpec();
    } else blk: {
        const method = self.ws.interner.lookup(name) orelse return error.UnknownFunction;
        const item = for (try self.virtualMethods(recv.ty), 0..) |declaration, index| {
            if (self.res.items.items(.name)[declaration] != method) continue;
            slot = index;
            break declaration;
        } else return error.UnknownFunction;
        break :blk try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, typeck.TY_U8, @splat(typeck.TY_ERROR), @splat(0), false);
    };
    const argc = if (prepared != null) 1 else args.len;
    if (spec.param_len != argc + 1 or !spec.params[0].self_is_ref) return error.UnsupportedConstruct;
    const abi = try computeFnAbiFromSpec(self.tctx, spec.item_id, NONE, &spec);
    var eval_args: [max_params]Val = undefined;
    if (prepared) |value| {
        if (value.ty != spec.params[1].ty) return error.UnsupportedConstruct;
        eval_args[0] = value;
    } else if (is_read) {
        eval_args[0] = try self.readDestination(args[0], false);
    } else {
        for (args, 0..) |node, i| eval_args[i] = try self.lowerExprWithHint(node, spec.params[i + 1].ty);
    }
    // Each signed PIC relocation is relative to its own slot.
    const entry = try self.b.gep(recv.len, try self.b.constU64(slot), 4);
    const addr = try relativeTarget(self, entry);
    const data = Val{ .kind = .scalar, .ty = spec.params[0].ty, .val = recv.val };
    return self.emitAbiCall(spec, abi, addr, data, eval_args[0..argc]);
}

pub fn emitDefaultValue(self: *FnLowerer, ty: TypeId) anyerror!Val {
    if (ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = ty };
    if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len) return error.UnsupportedConstruct;
    if (self.tctx.wrappingInner(ty)) |inner|
        return self.wrappingValue(ty, try self.emitDefaultValue(inner));
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .generic_param and std.mem.eql(u8, self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))), "RandomState"))
        return @import("methods.zig").hashState(self, true, null);
    errdefer {
        const name = if (self.tctx.structNameSym(ty)) |sym| self.ws.interner.get(sym) else @tagName(tag);
        self.noteError("MissingDefault", name, parser.null_node, "cannot construct a default value");
    }
    if (tag == .struct_ty or tag == .enum_ty) {
        const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
        if (self.ws.interner.lookup("default")) |sym| {
            if (self.lookupReceiverMethod(ty, owner, sym)) |method|
                return self.emitGenericItemCall(method, ty, null, &.{}, null, ty);
        }
        const id = self.tctx.types.items(.a)[ty];
        const item = if (tag == .struct_ty) self.tctx.structs.items(.item_id)[id] else self.tctx.enums.items(.item_id)[id];
        if (item >= self.res.items.len) return error.UnsupportedConstruct;
        const syntax = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
        const node = self.res.items.items(.ast_node)[item];
        const derives = syntax.derive_flags.get(node) orelse return error.UnsupportedConstruct;
        if (!derives.default) return error.UnsupportedConstruct;
        if (tag == .enum_ty) {
            const variants = syntax.extra_data.items[syntax.nodes.items(.lhs)[node]..syntax.nodes.items(.rhs)[node]];
            const idx = self.tctx.enums.items(.default_variant_idx)[id];
            if (idx >= variants.len or !syntax.default_nodes.contains(variants[idx])) return error.UnsupportedConstruct;
        }
    }
    switch (self.tctx.types.items(.tag)[ty]) {
        .prim => {
            const zero = try self.b.constU64(0);
            if (self.tctx.isInt128(ty)) return .{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = zero, .len = zero };
            return .{ .kind = .scalar, .ty = ty, .val = zero };
        },
        .array => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const elem = self.tctx.types.items(.a)[ty];
            const count = self.tctx.types.items(.b)[ty];
            if (count > 32) return error.UnsupportedConstruct;
            const stride = self.tctx.layoutOf(elem).size;
            var i: u32 = 0;
            while (i < count) : (i += 1)
                try self.emitStoreTyped(slot, i * stride, elem, try self.emitDefaultValue(elem));
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .tuple => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            for (0..self.tctx.types.items(.b)[ty]) |i| {
                const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.emitStoreTyped(slot, field.offset, field.ty, try self.emitDefaultValue(field.ty));
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .once_lock_ty => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .option_ty => return self.emitOptionNone(ty),
        .mutex_ty => {
            return self.newLock(try self.emitDefaultValue(self.tctx.types.items(.a)[ty]), ty);
        },
        .box_ty => {
            if (self.tctx.isFatSlice(ty)) {
                const zero = try self.b.constU64(0);
                return .{ .kind = .slice, .ty = ty, .val = zero, .len = zero };
            }
            const inner = self.tctx.types.items(.a)[ty];
            const def_val = try self.emitDefaultValue(inner);
            const size = @max(self.tctx.layoutOf(inner).size, 8);
            const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
            try self.emitStoreTyped(ptr, 0, inner, def_val);
            return .{ .kind = .scalar, .ty = ty, .val = ptr };
        },
        .cell_ty, .atomic_ty => {
            const inner = self.tctx.types.items(.a)[ty];
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(slot, 0, inner, try self.emitDefaultValue(inner));
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .vec_ty => return self.newBuffer(ty),
        .string_ty, .map_ty, .set_ty => return self.newBuffer(ty),
        .enum_ty => {
            const eid = self.tctx.types.items(.a)[ty];
            const v_start = self.tctx.enums.items(.variant_start)[eid];
            const v_count = self.tctx.enums.items(.variant_count)[eid];
            const def_idx = self.tctx.enums.items(.default_variant_idx)[eid];
            if (def_idx >= v_count) return error.UnsupportedConstruct;
            const vi = v_start + def_idx;
            if (self.tctx.enum_variants.items(.payload_len)[vi] != 0) return error.UnsupportedConstruct;
            const discr = self.tctx.enum_variants.items(.discr)[vi];
            const vloc = typeck.EnumVariantLoc{ .index = def_idx, .discr = discr, .payload_tys = &.{} };
            return self.emitEnumVariant(ty, vloc, &.{});
        },
        .struct_ty => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            const sid = self.tctx.types.items(.a)[ty];
            const f_start = self.tctx.structs.items(.field_start)[sid];
            const f_len = self.tctx.structs.items(.field_len)[sid];
            for (0..f_len) |idx| {
                const fi = f_start + idx;
                const foff = self.tctx.fields.items(.offset)[fi];
                const fty = self.tctx.fields.items(.ty)[fi];
                // Preserve the nested field path when the only expression
                // available to reportLocation is the outer default call.
                errdefer if (self.opts.print_error and !self.opts.json_errors) {
                    const field = self.tctx.fields.items(.name)[fi];
                    std.debug.print("  -> default for {s}.{s} (field {d}, type {d})\n", .{
                        self.ws.interner.get(self.tctx.structs.items(.name)[sid]),
                        if (field == .empty) "" else self.ws.interner.get(field),
                        idx,
                        fty,
                    });
                };
                const fv = try self.emitDefaultValue(fty);
                try self.emitStoreTyped(slot, foff, fty, fv);
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .ref_imm, .ref_mut => {
            const inner = self.tctx.derefType(ty);
            if (inner == typeck.TY_STR or (inner < self.tctx.types.len and self.tctx.types.items(.tag)[inner] == .slice))
                return self.literalBytes("", ty);
            return error.UnsupportedConstruct;
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn formatDerivedDebug(self: *FnLowerer, dest: Val, value: Val, ty: TypeId) anyerror!void {
    if (self.formatMethod(ty, "Debug")) |id| {
        return self.callFormatter(dest, value, id);
    } else |err| {
        if (err != error.UnknownFunction) return err;
    }

    if (value.kind == .agg_ptr) {
        _ = try self.b.call(try self.structuralHelper(.debug, ty), .void, &.{ dest.val, value.val });
        return;
    }
    return self.emitDebugBody(dest, value, ty);
}

pub fn emitDebugBody(self: *FnLowerer, dest: Val, value: Val, ty: TypeId) anyerror!void {
    const ctx = self.tctx;
    if (ty == typeck.TY_VOID) return self.formatLiteral(dest, "()");
    if (ty == typeck.TY_STR) return self.debugString(dest, value);
    if (ty == typeck.TY_CHAR) {
        try self.formatLiteral(dest, "'");
        var prefix = try self.literalBytes("\\", typeck.TY_SLICE_U8);
        prefix.len = try self.b.constU64(0);
        var cp = value.val;
        inline for ("\x00\n\r\t\\'", "0nrt\\'") |raw, escaped| {
            const matches = try self.b.cmp(.cmp_eq, value.val, try self.b.constU64(raw));
            prefix.len = try self.b.select(.u64, matches, try self.b.constU64(1), prefix.len);
            cp = try self.b.select(.u64, matches, try self.b.constU64(escaped), cp);
        }
        try self.extendVec(dest, prefix);
        try self.pushChar(dest, cp);
        return self.formatLiteral(dest, "'");
    }
    if (ty == typeck.TY_SLICE_U8) return self.debugSequence(dest, value, .list);
    if (ctx.isInt(ty)) return self.formatInteger(dest, value, "?");
    if (ctx.isFloat(ty)) return self.formatFixed(dest, value.val, "");
    if (ty == typeck.TY_DURATION or ty == typeck.TY_INSTANT) return self.formatInteger(dest, value, "?");
    const tag = ctx.types.items(.tag)[ty];
    const data = ctx.types.items(.a)[ty];
    const extra = ctx.types.items(.b)[ty];
    switch (tag) {
        .string_ty, .cow_ty => return self.debugString(dest, value),
        .array, .slice, .vec_ty => return self.debugSequence(dest, value, .list),
        .dyn_trait, .dyn_callable => return self.formatLiteral(dest, "<dyn>"),
        .cell_ty, .atomic_ty, .mutex_ty => {
            const child = try self.emitLoadTyped(value.val, if (tag == .mutex_ty) 8 else 0, data);
            return self.formatValue(dest, child, "?");
        },
        .struct_ty, .tuple => {
            const tuple = tag == .tuple;
            const count = if (tuple) extra else ctx.structs.items(.field_len)[data];
            if (!tuple) {
                if (ctx.hostType(.Command) == ty) {
                    const argv = ctx.lookupStructFieldByIndex(ty, 0) orelse return error.UnsupportedConstruct;
                    return self.debugSequence(dest, try self.emitLoadTyped(value.val, argv.offset, argv.ty), .command);
                }
                try self.formatLiteral(dest, self.ws.interner.get(ctx.structs.items(.name)[data]));
                if (count == 0) return;
            }
            const start = if (tuple) 0 else ctx.structs.items(.field_start)[data];
            const named = !tuple and !ctx.structs.items(.is_tuple)[data] and
                ctx.fields.items(.name)[start] != .empty and
                !std.mem.eql(u8, self.ws.interner.get(ctx.fields.items(.name)[start]), "0");
            try self.formatLiteral(dest, if (named) " { " else "(");
            for (0..count) |i| {
                const field = self.tupleField(ty, @intCast(i)) orelse ctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.debugField(dest, i, if (named) ctx.fields.items(.name)[start + i] else .empty, value.val, field.offset, field.ty);
            }
            if (tuple and count == 1) try self.formatLiteral(dest, ",");
            return self.formatLiteral(dest, if (named) " }" else ")");
        },
        .enum_ty, .option_ty, .result_ty, .once_lock_ty, .lazy_lock_ty => {
            const b = &self.b;
            const discr = if (value.kind == .scalar) value.val else try b.load64(value.val, 0);
            const count = if (tag == .enum_ty) ctx.enums.items(.variant_count)[data] else 2;
            const done = try b.createBlock();
            for (0..count) |i| {
                const vi = if (tag == .enum_ty) ctx.enums.items(.variant_start)[data] + i else 0;
                const expected = if (tag == .enum_ty) ctx.enum_variants.items(.discr)[vi] else i;
                const active = try b.createBlock();
                const next = try b.createBlock();
                const matches = try b.cmp(.cmp_eq, discr, try b.constU64(expected));
                try b.branch(matches, active, next);
                b.switchToBlock(active);
                try b.sealBlock(active);
                if (tag == .enum_ty) {
                    const variant = ctx.enum_variants.get(vi);
                    try self.formatLiteral(dest, self.ws.interner.get(variant.name));
                    if (variant.payload_len != 0) {
                        try self.formatLiteral(dest, if (variant.is_struct) " { " else "(");
                        var offset: u32 = 8;
                        for (0..variant.payload_len) |j| {
                            const index = variant.payload_start + j;
                            const pt = ctx.enum_payload_tys.items[index];
                            const layout = ctx.layoutOf(pt);
                            offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
                            try self.debugField(dest, j, if (variant.is_struct) ctx.enum_payload_field_names.items[index] else .empty, value.val, offset, pt);
                            offset += layout.size;
                        }
                        try self.formatLiteral(dest, if (variant.is_struct) " }" else ")");
                    }
                } else if (tag != .result_ty and i == 0) {
                    try self.formatLiteral(dest, if (tag == .option_ty) "None" else "<uninit>");
                } else {
                    const prefix: []const u8 = switch (tag) {
                        .option_ty => "Some(",
                        .result_ty => if (i == 0) "Ok(" else "Err(",
                        .once_lock_ty => "OnceLock(",
                        .lazy_lock_ty => "LazyLock(",
                        else => unreachable,
                    };
                    try self.formatLiteral(dest, prefix);
                    try self.debugField(dest, 0, .empty, value.val, 8, if (tag == .result_ty and i == 1) extra else data);
                    try self.formatLiteral(dest, ")");
                }
                try b.jump(done);
                b.switchToBlock(next);
                try b.sealBlock(next);
            }
            if (tag == .once_lock_ty or tag == .lazy_lock_ty)
                try self.formatLiteral(dest, "<initializing>")
            else
                try self.emitBoundsCheck(try b.constU64(0));
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn debugField(self: *FnLowerer, dest: Val, index: usize, name: SymId, base: ValueId, offset: u32, ty: TypeId) anyerror!void {
    if (index != 0) try self.formatLiteral(dest, ", ");
    if (name != .empty) {
        try self.formatLiteral(dest, self.ws.interner.get(name));
        try self.formatLiteral(dest, ": ");
    }
    try self.formatValue(dest, try self.emitLoadTyped(base, offset, ty), "?");
}

// The resolver records the impl but arrays have no nominal owner for its members.
pub fn registerArrays(gpa: Allocator, ws: *workspace.Workspace, res: *resolve.ResolveResult) !void {
    var cloned = false;
    errdefer if (cloned) res.items.deinit(gpa);
    for (res.trait_impls.items) |row| {
        if (row.self_type != .empty) continue;
        const fi = row.file_id;
        const ast = &ws.files.items(.ast)[fi];
        const info = ast.implInfo(row.impl_node);
        if (info.self_ty == parser.null_node or ast.nodes.items(.tag)[info.self_ty] != .ty_array) continue;
        for (info.members) |member| {
            if (ast.nodes.items(.tag)[member] != .item_fn) continue;
            const name = resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], ast.fnInfo(member).name_tok);
            if (!cloned) {
                res.items = try res.items.clone(gpa);
                cloned = true;
            }
            try res.items.append(gpa, .{ .kind = .method_def, .name = try ws.interner.intern(gpa, name), .scope = row.scope, .owner_type = .empty, .trait_name = row.trait_name, .file_id = fi, .ast_node = member, .impl_node = row.impl_node, .resolved = true });
        }
    }
}

pub fn arrayMethod(self: *FnLowerer, ty: TypeId, trait: ?SymId, name: SymId) !?ItemId {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .array) return null;
    var selected: ?ItemId = null;
    for (self.out.array_methods_start..self.res.items.len) |i| {
        const row = self.res.items.get(i);
        if (row.name != name or (trait != null and trait.? != row.trait_name)) continue;
        const id: ItemId = @intCast(i);
        if (trait == null and !self.takesReceiver(id)) continue;
        const subst = try implReceiverSubst(self.gpa, self.ws, self.res, self.tctx, id, ty);
        const ast = &self.ws.files.items(.ast)[row.file_id];
        const pattern = ast.implInfo(row.impl_node).self_ty;
        if (try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, pattern, &subst) != ty) continue;
        if (selected != null) return error.UnsupportedConstruct;
        selected = id;
    }
    return selected;
}

// Both arguments are already lowered. Hash::hash has one method type
// parameter H, while Hasher::write has none.
fn hashCall(self: *FnLowerer, item: ItemId, ty: TypeId, receiver: Val, arg: Val) anyerror!void {
    const fi = self.res.items.items(.file_id)[item];
    const node = self.res.items.items(.ast_node)[item];
    const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
    const params = if (self.tctx.fn_sigs.get(item)) |sig| try sig.withInputs(declared) else declared;
    var types: [4]TypeId = @splat(typeck.TY_ERROR);
    if (params.len != 0) types[0] = self.tctx.derefAll(arg.ty);
    const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, types);
    _ = try self.emitPreEvaluatedCall(id, receiver, &.{arg});
}

fn hashWriteBytes(self: *FnLowerer, hasher: Val, ptr: ValueId, len: ValueId) anyerror!void {
    const ty = self.tctx.derefAll(hasher.ty);
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    const receiver = try self.loadThroughRefs(hasher);
    if (!std.mem.eql(u8, self.ws.interner.get(owner), "$hash::DefaultHasher")) {
        const write = self.ws.interner.lookup("write") orelse return error.UnsupportedConstruct;
        const item = self.lookupReceiverMethod(ty, owner, write) orelse return error.UnsupportedConstruct;
        const bytes = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len };
        return hashCall(self, item, ty, receiver, bytes);
    }

    const b = &self.b;
    const slot = receiver.val;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try b.load8(try b.gep(ptr, i, 1), 0);
    const x = try b.bitXor(try b.load64(slot, 0), byte);
    try b.store64(slot, try b.mul(x, try b.constU64(0x100000001b3)), 0);
    try b.writeVar(cursor, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

fn hashScalar(self: *FnLowerer, hasher: Val, value: Val) !void {
    const layout = self.tctx.layoutOf(value.ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
    try self.emitStoreTyped(slot, 0, value.ty, value);
    try hashWriteBytes(self, hasher, slot, try self.b.constU64(layout.size));
}

// A derivation specializes helpers for a single hasher type. Publish each
// aggregate before walking fields so recursive Box and Vec edges terminate.
const HashHelpers = std.AutoHashMapUnmanaged(TypeId, FnId);

pub fn emitDerivedHash(self: *FnLowerer, value_in: Val, hasher_in: Val, ty_in: TypeId) anyerror!void {
    var helpers: HashHelpers = .empty;
    defer helpers.deinit(self.gpa);
    try hashValue(self, value_in, hasher_in, ty_in, &helpers);
}

fn hashValue(self: *FnLowerer, value_in: Val, hasher: Val, ty_in: TypeId, helpers: *HashHelpers) anyerror!void {
    const tc = self.tctx;
    const b = &self.b;
    var value = value_in;
    var ty = ty_in;
    while (ty < tc.types.len) {
        const kind = tc.types.items(.tag)[ty];
        if (kind != .ref_imm and kind != .ref_mut and kind != .box_ty) break;
        if (tc.isFatDyn(ty)) return error.UnsupportedConstruct;
        const inner = tc.derefType(ty);
        if (!tc.isFatSlice(ty)) value = try self.emitLoadTyped(value.val, 0, inner);
        ty = inner;
    }
    if (ty == typeck.TY_VOID) return;
    if (ty >= tc.types.len) return error.UnsupportedConstruct;
    const tag = tc.types.items(.tag)[ty];
    const data = tc.types.items(.a)[ty];
    const extra = tc.types.items(.b)[ty];
    if (tc.isInt(ty) or ty == typeck.TY_BOOL or ty == typeck.TY_CHAR or ty == typeck.TY_DURATION or ty == typeck.TY_INSTANT)
        return hashScalar(self, hasher, value);
    if (ty == typeck.TY_STR or tag == .string_ty or (tag == .cow_ty and data == typeck.TY_STR)) {
        const bytes = try self.coerceToByteSlice(value);
        try hashWriteBytes(self, hasher, bytes.val, bytes.len);
        return hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try b.constU64(0xff) });
    }
    if (ty == typeck.TY_SLICE_U8 or tag == .slice or tag == .vec_ty or tag == .cow_ty) {
        const elem = if (ty == typeck.TY_SLICE_U8) typeck.TY_U8 else data;
        if (tag == .vec_ty and self.isDeque(ty)) {
            const runs = try self.dequeSlices(value);
            try hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.load64(value.val, 8) });
            for (runs) |run| try hashElements(self, hasher, run.val, run.len, elem, helpers);
            return;
        }
        const slice = try self.coerceToByteSlice(value);
        try hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = slice.len });
        return hashElements(self, hasher, slice.val, slice.len, elem, helpers);
    }
    if (tag == .array) return hashElements(self, hasher, value.val, try b.constU64(extra), data, helpers);
    if (tag == .struct_ty or tag == .enum_ty) {
        const owner = tc.structNameSym(ty) orelse return error.UnsupportedConstruct;
        if (self.ws.interner.lookup("Hash")) |trait_sym| {
            if (self.ws.interner.lookup("hash")) |method| {
                if (self.lookupTraitMethod(ty, owner, trait_sym, method)) |item| {
                    return hashCall(self, item, ty, value, hasher);
                }
            }
        }
        const item = if (tag == .struct_ty) tc.structs.items(.item_id)[data] else tc.enums.items(.item_id)[data];
        if (item >= self.res.items.len) return error.UnsupportedConstruct;
        const syntax = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
        const node = self.res.items.items(.ast_node)[item];
        const derives = syntax.derive_flags.get(node) orelse return error.UnsupportedConstruct;
        if (!derives.hash) return error.UnsupportedConstruct;
        if (tag == .enum_ty and !tc.enumHasPayload(ty))
            return hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.toScalar(value) });

        const id = helpers.get(ty) orelse blk: {
            const name = "__blaze_hash";
            const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
            try helpers.put(self.gpa, ty, id);
            var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr });
            defer child.deinit();
            const source = try child.b.param(0);
            var target = hasher;
            target.val = try child.b.param(1);
            child.b.switchToBlock(child.body_entry);
            try walkFields(&child, .{ .hash = .{ .hasher = target, .helpers = helpers } }, source, ty);
            break :blk try child.finishHelperBody(id, null);
        };
        _ = try b.call(id, .void, &.{ value.val, hasher.val });
        return;
    }
    if (tag == .tuple or tag == .result_ty or tag == .option_ty)
        return walkFields(self, .{ .hash = .{ .hasher = hasher, .helpers = helpers } }, value.val, ty);
    return error.UnsupportedConstruct;
}

fn hashElements(self: *FnLowerer, hasher: Val, ptr: ValueId, len: ValueId, elem: TypeId, helpers: *HashHelpers) anyerror!void {
    if (elem == typeck.TY_U8) return hashWriteBytes(self, hasher, ptr, len);
    if (elem == typeck.TY_VOID) return;
    const layout = self.tctx.layoutOf(elem);
    const stride = std.mem.alignForward(u32, layout.size, @max(1, layout.@"align"));
    const b = &self.b;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const value = try self.emitLoadTyped(try b.gep(ptr, i, stride), 0, elem);
    try hashValue(self, value, hasher, elem, helpers);
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
}
