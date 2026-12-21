const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const MonoKey = root.MonoKey;
const FnLowerer = root.FnLowerer;
const isRawPointer = @import("mono.zig").isRawPointer;

const ti = @import("../../trait_index.zig");
pub threadlocal var hits: struct { concrete: usize = 0, blanket: usize = 0, cached: usize = 0 } = .{};

pub fn indexed(res: *const resolve.ResolveResult, domain: ti.Domain, trait: SymId, owner: u32, method: SymId) ?ItemId {
    const id = res.trait_index.get(domain, trait, owner, method) orelse return null;
    hits.concrete += 1;
    return id;
}

pub fn overloads(res: *const resolve.ResolveResult, domain: ti.Domain, trait: SymId, owner: u32, method: SymId) []const ti.FlatMethodEntry {
    return res.trait_index.overloads(domain, trait, owner, method);
}

/// Type IDs are local to this lowering module. Only cache successful
/// selections, since recovering from an unresolved type can change a miss.
pub fn exactMethod(self: *FnLowerer, ty: TypeId, trait: SymId, name: SymId) !?ItemId {
    const key = ti.MethodGoal{ .receiver = ty, .trait = trait, .method = name };
    if (self.out.selected_methods.get(key)) |method| return method;
    const base = self.tctx.derefAll(ty);
    const owner = FnLowerer.receiverItem(self.tctx, base);
    const head = if (owner != NONE) self.res.nominalOwner(owner) else (self.ws.interner.lookup(self.tctx.builtinOwner(base) orelse return null) orelse return null).index();
    var selected: ?ItemId = null;
    for (overloads(self.res, if (owner == NONE) .builtin else .nominal, trait, head, name)) |entry| {
        const method = entry.item;
        const file = self.res.items.items(.file_id)[method];
        const node = self.res.items.items(.impl_node)[method];
        if (node == parser.null_node) continue;
        const info = self.ws.files.items(.ast)[file].implInfo(node);
        const bindings = try implReceiverSubst(self.gpa, self.ws, self.res, self.tctx, method, base);
        const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, file, info.self_ty, &bindings);
        if (target != ty) continue;
        if (selected != null and selected.? != method) return error.AmbiguousMethod;
        selected = method;
    }
    if (selected) |method| try self.out.selected_methods.put(self.gpa, key, method);
    return selected;
}

/// An impl with no override has no method entry of its own. Consult only
/// this declaration's impls, preserving the concrete Self for default bodies.
pub fn associatedFunction(self: *FnLowerer, ty: TypeId, name: SymId, call: FnLowerer.PathCall) !?FnLowerer.PathMethod {
    const item = FnLowerer.receiverItem(self.tctx, ty);
    if (item == NONE) return null;
    const owner = self.concreteOwner(ty, .empty);
    var cursor = self.res.first_impl.get(item);
    var selected: ?ItemId = null;
    while (cursor) |index| {
        const row = self.res.trait_impls.items[index];
        cursor = row.next_for_owner;
        const method = self.traitMethodOrDefault(ty, owner, row.trait_name, name) orelse continue;
        if (self.takesReceiver(method) or !self.matchesPathCall(method, ty, call)) continue;
        _ = try matchImplHead(self, row, ty) orelse continue;
        if (selected != null and selected != method) return error.AmbiguousMethod;
        selected = method;
    }
    return if (selected) |method| .{ .item = method, .ty = ty } else null;
}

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
    const Owner = struct { key: ?u32 = null, domain: ti.Domain = .builtin, ty: TypeId = typeck.TY_ERROR };
    var owners: [3]Owner = @splat(.{});
    const tag = tctx.types.items(.tag)[indexed_ty];
    switch (tag) {
        .struct_ty, .enum_ty => owners[0] = .{ .domain = .nominal, .key = res.nominalOwner(FnLowerer.receiverItem(tctx, indexed_ty)), .ty = indexed_ty },
        .vec_ty, .array, .slice, .prim => {
            const elem = if (tag == .vec_ty or tag == .array) tctx.types.items(.a)[indexed_ty] else tctx.sliceElemType(indexed_ty) orelse return null;
            if (tag == .vec_ty) {
                if (ws.interner.lookup("Vec")) |sym| owners[0] = .{ .key = sym.index(), .ty = indexed_ty };
            }
            const slice = try tctx.internSlice(gpa, elem);
            if (elem == typeck.TY_U8) {
                if (ws.interner.lookup("[u8]")) |sym| owners[1] = .{ .key = sym.index(), .ty = slice };
            }
            if (ws.interner.lookup("slice")) |sym| owners[2] = .{ .key = sym.index(), .ty = slice };
        },
        else => return null,
    }
    for (owners) |owner| {
        const key = owner.key orelse continue;
        if (owner.domain == .nominal and res.indexed_impls != res.trait_impls.items.len) {
            var next = res.first_impl.get(key);
            while (next) |i| {
                if (i < res.indexed_impls) break;
                const row = res.trait_impls.items[i];
                next = row.next_for_owner;
                if (row.trait_name != trait_name) continue;
                const tree = &ws.files.items(.ast)[row.file_id];
                for (tree.implInfo(row.impl_node).members) |member| {
                    const id = res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
                    if (res.items.items(.name)[id] == method_name and try matchesIndex(gpa, ws, res, tctx, id, owner.ty, idx_ty)) return id;
                }
            }
        }
        const first = indexed(res, owner.domain, trait_name, key, method_name) orelse continue;
        if (try matchesIndex(gpa, ws, res, tctx, first, owner.ty, idx_ty)) return first;
        var alternatives = overloads(res, owner.domain, trait_name, key, method_name);
        while (alternatives.len != 0) {
            const id = alternatives[alternatives.len - 1].item;
            alternatives = alternatives[0 .. alternatives.len - 1];
            if (id != first and try matchesIndex(gpa, ws, res, tctx, id, owner.ty, idx_ty)) return id;
        }
    }
    return null;
}

fn matchesIndex(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, method: ItemId, receiver: TypeId, idx_ty: TypeId) !bool {
    const file = res.items.items(.file_id)[method];
    const ast = &ws.files.items(.ast)[file];
    const info = ast.implInfo(res.items.items(.impl_node)[method]);
    const subst = try implReceiverSubst(gpa, ws, res, tctx, method, receiver);
    const target = try typeck.resolveTypeNodeWithSubst(gpa, ws, res, tctx, file, info.self_ty, &subst);
    if (target != receiver) return false;

    // Trait paths store their generic arguments as a token span.
    const tags = ws.files.items(.lexed)[file].tokens.items(.tag);
    var open = ast.nodes.items(.lhs)[info.trait_ty];
    const end = ast.nodes.items(.rhs)[info.trait_ty];
    while (open < end and tags[open] != .lt) open += 1;
    if (open + 2 >= end) return false;
    const close = if (tags[end - 1] == .shr) end else end - 1;
    const arg_end = if (tags[close - 1] == .comma) close - 1 else close;
    const arg = try typeck.resolveTypePathTokens(gpa, ws, res, tctx, file, open + 1, arg_end, &subst);
    return arg != typeck.TY_ERROR and arg == idx_ty;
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

/// A default method has no impl node of its own. Match its declaring
/// trait's impl head before projecting the alias, since the declaration's
/// parameter names need not match those in the impl.
pub fn projectSelf(self: *FnLowerer, ty: TypeId, name: []const u8) !?TypeId {
    if (self.item_id == NONE) return null;
    const trait = self.res.items.items(.trait_name)[self.item_id];
    const owner = FnLowerer.receiverItem(self.tctx, ty);
    if (trait == .empty or owner == NONE) return null;
    for (overloads(self.res, .nominal, trait, self.res.nominalOwner(owner), .empty)) |entry| {
        const row = self.res.trait_impls.items[entry.item];
        const fi = row.file_id;
        const rhs = @import("../../typeck/projection.zig").associatedTypeRhs(self.ws, fi, row.impl_node, name) orelse continue;
        if (rhs == parser.null_node) continue;
        const subst = try matchImplHead(self, row, ty) orelse continue;
        return try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, rhs, &subst);
    }
    return null;
}

fn matchImplHead(self: *FnLowerer, row: resolve.TraitImplRow, ty: TypeId) !?typeck.TypeSubst {
    const fi = row.file_id;
    const impl = self.ws.files.items(.ast)[fi].implInfo(row.impl_node);
    if (impl.is_negative) return null;
    const params = try typeck.extractImplGenericParams(self.gpa, self.ws, fi, row.impl_node);
    var subst = typeck.TypeSubst{ .scope = row.scope, .self_ty = ty };
    if (params.len > 8) return error.TooManyParams;
    for (params.syms[0..params.len], 0..) |sym, i| {
        if (params.is_const[i]) return null;
        subst.add(sym, try self.tctx.internGenericParam(self.gpa, sym));
    }
    if (params.len != 0) {
        const pattern = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, impl.self_ty, &subst);
        var slots: [8]TypeId = @splat(typeck.TY_ERROR);
        inferImplTypes(self.tctx, params, &slots, pattern, ty);
        @memcpy(subst.args[0..params.len], slots[0..params.len]);
    }
    const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, impl.self_ty, &subst);
    return if (target == ty) subst else null;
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
    if (res.items.items(.flags)[item_id].is_blanket) {
        // Only T loses a reference in impl<T> Trait for &T. Self stays &T.
        const param = if (res.items.items(.flags)[item_id].is_ref_blanket) tctx.derefType(concrete_self) else concrete_self;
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
            inferImplTypes(tctx, generics, &slots, base, if (pattern != base) tctx.derefAll(concrete_self) else concrete_self);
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
        return b.nextIn(lower.src(), lower.lexed(), generic);
    }

    fn nextIn(b: *Bounds, src: []const u8, lexed: *const lexer.LexResult, generic: []const u8) ?u32 {
        const tags = lexed.tokens.items(.tag);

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
                    b.matching = std.mem.eql(u8, resolve.tokText(src, lexed, i), generic);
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

// A trailing ?Sized relaxes the implicit Sized bound. Preserve the positive
// predicate when the resolver has not populated the blanket default index.
pub fn registerRelaxedDefaults(scratch: Allocator, ws: *const workspace.Workspace, res: *resolve.ResolveResult) !void {
    // Index unconditional constant bodies once per lowering session. The
    // resolver owns the original map, so extend only a scratch copy.
    var copied_members = false;
    var constants = res.assoc_consts.iterator();
    while (constants.next()) |entry| {
        const key = entry.key_ptr.*;
        const trait = res.lookupType(key.owner_type) orelse continue;
        const index = res.first_blanket_impl.get(trait) orelse continue;
        const row = res.trait_impls.items[index];
        if (row.blanket_bound != .empty or row.is_ref_blanket or res.blanket_members.contains(key)) continue;
        const item = entry.value_ptr.*;
        const ast = &ws.files.items(.ast)[res.items.items(.file_id)[item]];
        if (ast.nodes.items(.rhs)[res.items.items(.ast_node)[item]] == parser.null_node) continue;
        if (!copied_members) {
            res.blanket_members = try res.blanket_members.clone(scratch);
            copied_members = true;
        }
        try res.blanket_members.put(scratch, key, item);
        const unqualified = try res.blanket_members.getOrPut(scratch, .{ .owner_type = .empty, .method_name = key.method_name });
        unqualified.value_ptr.* = if (unqualified.found_existing) null else item;
    }
    const original = res.blanket_defaults;
    var cloned = false;
    for (res.trait_impls.items) |row| {
        if (row.blanket_bound != null or row.is_ref_blanket or row.self_type == .empty) continue;
        const tree = &ws.files.items(.ast)[row.file_id];
        const info = tree.implInfo(row.impl_node);
        if (info.is_negative or info.self_ty == parser.null_node or tree.nodes.items(.tag)[info.self_ty] != .ty_path) continue;
        const start = tree.nodes.items(.main_tok)[row.impl_node] + 1;
        const end = tree.nodes.items(.rhs)[info.self_ty];
        const lexed = &ws.files.items(.lexed)[row.file_id];
        const tags = lexed.tokens.items(.tag);
        if (tags[start] != .lt or tags[end] != .l_brace or end != tree.nodes.items(.lhs)[info.self_ty] + 1) continue;
        const src = ws.files.items(.src)[row.file_id];
        const generic = ws.interner.get(row.self_type);
        var bounds = Bounds{ .start = start, .i = start, .end = end };
        const positive = bounds.nextIn(src, lexed, generic) orelse continue;
        const relaxed = bounds.nextIn(src, lexed, generic) orelse continue;
        if (tags[positive] != .ident or relaxed != positive + 2 or tags[relaxed] != .question or
            relaxed + 2 >= end or tags[relaxed + 2] != .gt or
            !std.mem.eql(u8, resolve.tokText(src, lexed, relaxed + 1), "Sized")) continue;
        const bound = ws.interner.lookup(resolve.tokText(src, lexed, positive)) orelse continue;
        for (res.traitMethods(row.trait_name)) |name| {
            const method = res.trait_methods.get(.{ .owner_type = row.trait_name, .method_name = name }) orelse continue;
            const decl = &ws.files.items(.ast)[res.items.items(.file_id)[method]];
            if (decl.fnInfo(res.items.items(.ast_node)[method]).body == parser.null_node) continue;
            for (info.members) |member| {
                const item = res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
                if (res.items.items(.name)[item] == name) break;
            } else {
                if (!cloned) {
                    res.blanket_defaults = try original.clone(scratch);
                    cloned = true;
                }
                const slot = try res.blanket_defaults.getOrPut(scratch, name);
                if (!slot.found_existing) {
                    slot.value_ptr.* = .empty;
                } else if (original.get(name)) |old| {
                    if (slot.value_ptr.items.ptr == old.items.ptr) slot.value_ptr.* = try old.clone(scratch);
                }
                try slot.value_ptr.append(scratch, .{ .method = method, .bound = bound });
            }
        }
    }
}

pub fn dynImpl(self: *FnLowerer, concrete: TypeId, trait: ItemId) ?resolve.TraitImplRow {
    const owner = FnLowerer.receiverItem(self.tctx, concrete);
    const res = self.res;
    const name = res.items.items(.name)[trait];
    if (res.indexed_impls != res.trait_impls.items.len) {
        var next = res.first_impl.get(owner);
        while (next) |i| {
            if (i < res.indexed_impls) break;
            const row = res.trait_impls.items[i];
            if (row.trait_item == trait) return row;
            next = row.next_for_owner;
        }
    }
    if (indexed(res, .nominal, name, owner, .empty)) |id| {
        const row = res.trait_impls.items[id];
        if (row.trait_item == trait) return row;
        for (overloads(res, .nominal, name, owner, .empty)) |entry| {
            const other = res.trait_impls.items[entry.item];
            if (other.trait_item == trait) return other;
        }
    }
    if (!res.first_blanket_impl.contains(trait)) return null;
    // Match the resolver's newest-first precedence, including across chunks.
    // Bound self parameters have an unconstrained constructor mask.
    const mask = ti.signature(name, .any, .empty);
    var candidates: [128]u32 = undefined;
    var end = res.trait_index.masks.items.len;
    while (end != 0) {
        const start = (end - 1) / candidates.len * candidates.len;
        var chunk = ti.TraitIndex{};
        chunk.masks.items = @alignCast(res.trait_index.masks.items[start..end]);
        chunk.blankets.items = res.trait_index.blankets.items[start..end];
        var matches = chunk.filterBlankets(mask, &candidates);
        while (matches.len != 0) {
            const row = res.trait_impls.items[matches[matches.len - 1]];
            matches = matches[0 .. matches.len - 1];
            if (row.trait_item != trait or row.is_ref_blanket) continue;
            const bound = row.blanket_bound orelse continue;
            if (bound == .empty or res.hasItemTraitImpl(owner, bound)) {
                hits.blanket += 1;
                return row;
            }
        }
        end = start;
    }
    return null;
}
