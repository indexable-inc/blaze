const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const FnId = root.FnId;
const NONE = root.NONE;
const MonoKey = root.MonoKey;
const ClosureAbi = root.ClosureAbi;
const ClosureCallKey = root.ClosureCallKey;
const MonoFnSpec = root.MonoFnSpec;
const substWithUses = root.substWithUses;
const LoweredModule = root.LoweredModule;
const Val = root.Val;
const computeFnAbiFromSpec = root.computeFnAbiFromSpec;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const PathSegs = FnLowerer.PathSegs;
const resolveLowerType = root.resolveLowerType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const lookupIndexImpl = @import("selection.zig").lookupIndexImpl;
const fixedAliasSelf = @import("selection.zig").fixedAliasSelf;
const implReceiverSubst = @import("selection.zig").implReceiverSubst;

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
    if (require_body and finfo.body == parser.null_node and (ws.library_file != fi or !ws.deferred_bodies.contains(node))) return error.UnknownFunction;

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
        for (generics.syms[0..generics.len], 0..) |sym, i| {
            if (generics.is_const[i]) {
                if (subst.lookupConst(sym) != null) continue;
                if (c_idx >= const_args_in.len) return error.TooManyParams;
                subst.addConst(sym, const_args_in[c_idx]);
                c_idx += 1;
                continue;
            }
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
                .generic = generic: {
                    var type_node = p_rhs;
                    while (type_node != parser.null_node and ast.nodes.items(.tag)[type_node] == .ty_ref) type_node = ast.nodes.items(.lhs)[type_node];
                    if (type_node == parser.null_node or ast.nodes.items(.tag)[type_node] != .ty_path) break :generic .empty;
                    const start = ast.nodes.items(.lhs)[type_node];
                    if (ast.nodes.items(.rhs)[type_node] != start + 1) break :generic .empty;
                    const sym = ws.interner.lookup(resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], start)) orelse break :generic .empty;
                    break :generic if (subst.lookup(sym) != null) sym else .empty;
                },
                .ty = p_ty,
                .is_self = false,
                .self_is_ref = false,
                .pat_node = p_lhs,
            };
            spec.param_len += 1;
        }
    }

    // Resolve Self::Assoc in the selected impl, including local impls
    // and traits which use the same associated name for different types.
    var ret = finfo.ret_ty;
    if (implementation != parser.null_node and ret != parser.null_node and ast.nodes.items(.tag)[ret] == .ty_path) {
        const start = ast.nodes.items(.lhs)[ret];
        if (ast.nodes.items(.rhs)[ret] == start + 3 and tok_tags[start] == .kw_Self and tok_tags[start + 1] == .colon_colon) {
            const name = resolve.tokText(ws.files.items(.src)[fi], lexed, start + 2);
            if (@import("../../typeck/projection.zig").associatedTypeRhs(ws, fi, implementation, name)) |rhs| {
                if (rhs == parser.null_node) return error.UnsupportedConstruct;
                ret = rhs;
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
    const concrete_self = fixedAliasSelf(tctx, item_id) orelse if (res.items.items(.flags)[item_id].is_ref_blanket or pointer_impl) self_ty_in else if (self_ty_in != typeck.TY_ERROR) blk: {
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

    const known = if (out.wave_parent) |parent| parent.mono_map.get(key) else null;
    var resolved: MonoFnSpec = undefined;
    const spec = if (known) |id| &out.wave_parent.?.fn_specs.items[id] else blk: {
        resolved = try resolveFnSpec(gpa, ws, res, tctx, item_id, concrete_self, type_args_in, const_args_in, true);
        break :blk &resolved;
    };
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    const abi = if (known) |id| blk: {
        var inherited = out.wave_parent.?.fn_abis.items[id];
        inherited.fn_id = fn_id;
        break :blk inherited;
    } else try computeFnAbiFromSpec(tctx, item_id, fn_id, spec);

    // Reserve placeholder slot in `module.functions` so indices match `fn_id`.
    try out.module.functions.append(gpa, .{ .name = ws.interner.get(res.items.items(.name)[item_id]) });
    try out.fn_abis.append(gpa, abi);
    spec.copyTo(try out.fn_specs.addOne(gpa));
    try out.mono_map.put(gpa, key, fn_id);
    if (out.wave_parent != null) return fn_id;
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
    if (out.wave_parent != null and arg_tys.len > 4) return error.RequiresOwner;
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
        .closure_abi = convention,
        .item_id = NONE,
        .file_id = crec.file_id,
        .self_ty = crec.self_ty,
        .subst = crec.subst,
        .closure_id = closure_id,
        .ret_ty = ret_ty,
    };

    if (convention != .function_pointer) {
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
    spec.copyTo(try out.fn_specs.addOne(gpa));
    try out.closure_fn_map.put(gpa, key, fn_id);
    try out.work_queue.append(gpa, fn_id);
    return fn_id;
}

/// Project only type-rooted paths. Module and alias lookup belongs to associatedOwner.
pub fn projectedOwner(self: *FnLowerer, segs: PathSegs, owner: SymId) !TypeId {
    if (segs.len >= 3 and segs.start == segs.toks[0]) {
        const root_name = self.tokSlice(segs.start);
        const base = if (std.mem.eql(u8, root_name, "Self")) self.self_ty else self.localSubst().lookup(try self.ws.interner.intern(self.gpa, root_name)) orelse typeck.TY_ERROR;
        if (base != typeck.TY_ERROR) {
            var ty = base;
            for (segs.toks[1 .. segs.len - 1]) |tok| {
                const name = self.tokSlice(tok);
                const local = if (tok == segs.toks[1] and std.mem.eql(u8, root_name, "Self"))
                    try @import("selection.zig").projectSelf(self, ty, name)
                else
                    null;
                ty = local orelse try @import("../../typeck/projection.zig").projectAssociatedType(self.gpa, self.ws, self.res, self.tctx, ty, .empty, name);
                if (ty == typeck.TY_ERROR) break;
            }
            if (ty != typeck.TY_ERROR) return ty;
        }
    }
    return self.associatedOwner(segs, owner);
}

fn defaultConstant(self: *FnLowerer, trait: SymId, name: SymId, fuel: *usize) !?ItemId {
    if (fuel.* == 0) return error.UnsupportedConstruct;
    fuel.* -= 1;
    if (self.res.lookupAssocConst(trait, name)) |item| {
        const ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
        if (ast.nodes.items(.rhs)[self.res.items.items(.ast_node)[item]] != parser.null_node) return item;
    }
    const decl = self.res.lookupType(trait) orelse return null;
    const parents = self.res.trait_supertraits.get(decl) orelse return null;
    for (parents.items) |parent| {
        if (try defaultConstant(self, self.res.items.items(.name)[parent], name, fuel)) |item| return item;
    }
    return null;
}

pub fn lowerAssociatedConst(self: *FnLowerer, segs: PathSegs, owner: SymId, name: SymId) anyerror!?Val {
    const ty = try projectedOwner(self, segs, owner);
    const concrete = self.concreteOwner(ty, owner);
    const owner_item_raw = receiverItem(self.tctx, ty);
    const owner_item: ?ItemId = if (owner_item_raw != NONE) owner_item_raw else null;
    if (self.res.lookupAssocConstWithTraits(self.ws, owner_item, concrete, name)) |item|
        return try self.lowerItemAccess(item, .value, ty);
    if (ty == typeck.TY_ERROR) return null;
    if (self.res.lookupBlanket(name, null)) |item| {
        if (self.res.items.items(.kind)[item] == .const_def) return try self.lowerItemAccess(item, .value, ty);
    }
    var selected: ?ItemId = null;
    for (self.res.trait_index.blankets.items) |id| {
        const row = self.res.trait_impls.items[id];
        if (row.is_ref_blanket) continue;
        const bound = row.blanket_bound orelse continue;
        var fuel: usize = 64;
        const item = try defaultConstant(self, row.trait_name, name, &fuel) orelse continue;
        if (bound != .empty and !self.matchesBlanketBound(ty, concrete, bound, false)) continue;
        if (selected != null and selected != item) return error.UnresolvedPath;
        selected = item;
    }
    return if (selected) |item| try self.lowerItemAccess(item, .value, ty) else null;
}

pub fn lowerConstItem(self: *FnLowerer, item_id: ItemId) anyerror!Val {
    return self.lowerItemAccess(item_id, .value, typeck.TY_ERROR);
}
