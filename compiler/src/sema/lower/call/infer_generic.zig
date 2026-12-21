const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const max_params = root.max_params;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;

pub fn genericIndex(params: typeck.GenericParamList, sym: SymId) ?usize {
    var index: usize = 0;
    for (0..params.len) |i| {
        if (params.is_const[i]) continue;
        if (index == 4) break;
        if (params.syms[i] == sym) return index;
        index += 1;
    }
    return null;
}

/// A predicate B: BorrowLike<X> can determine an omitted impl parameter X
/// when the indexed impl is BorrowLike<T> for T (or for &T).
fn boundArgument(self: *FnLowerer, trait: SymId, actual: TypeId) ?TypeId {
    if (actual == typeck.TY_ERROR) return null;
    var selected: ?TypeId = null;
    for (self.res.trait_index.blankets.items) |id| {
        const row = self.res.trait_impls.items[id];
        if (row.trait_name != trait) continue;
        const ast = &self.ws.files.items(.ast)[row.file_id];
        const info = ast.implInfo(row.impl_node);
        if (info.is_negative or info.trait_ty == parser.null_node) continue;
        const path = ast.nodes.get(info.trait_ty);
        if (path.tag != .ty_path or path.rhs < path.lhs + 4) continue;
        const lex = &self.ws.files.items(.lexed)[row.file_id];
        const tags = lex.tokens.items(.tag);
        if (tags[path.rhs - 3] != .lt or tags[path.rhs - 1] != .gt) continue;
        const src = self.ws.files.items(.src)[row.file_id];
        const param = self.ws.interner.get(row.self_type);
        if (!std.mem.eql(u8, resolve.tokText(src, lex, path.rhs - 2), param)) continue;
        var head = ast.nodes.get(info.self_ty);
        var ty = actual;
        if (head.tag == .ty_ref) {
            if (self.tctx.types.items(.tag)[ty] != .ref_imm or head.rhs != 0) continue;
            ty = self.tctx.derefType(ty);
            head = ast.nodes.get(head.lhs);
        } else if (self.tctx.derefType(ty) != ty) continue;
        if (head.tag != .ty_path or head.rhs != head.lhs + 1 or !std.mem.eql(u8, resolve.tokText(src, lex, head.lhs), param)) continue;
        if (row.blanket_bound) |bound| {
            if (bound != .empty and !self.matchesBlanketBound(ty, self.concreteOwner(ty, .empty), bound, false)) continue;
        }
        if (selected != null and selected != ty) return null;
        selected = ty;
    }
    return selected;
}

// Resolve associated outputs before fixing the monomorphized ABI.
pub fn inferWhereOutputs(
    self: *FnLowerer,
    item: ItemId,
    self_ty: TypeId,
    eval_args: []const Val,
    hint_ty: TypeId,
    params: typeck.GenericParamList,
    types: *[4]TypeId,
    owner: ?struct { params: typeck.GenericParamList, slots: *[4]TypeId },
) !void {
    const fi = self.res.items.items(.file_id)[item];
    const node = self.res.items.items(.ast_node)[item];
    const ast_target = &self.ws.files.items(.ast)[fi];
    const info = ast_target.fnInfo(node);
    if (info.body == parser.null_node) return;
    const end = ast_target.nodes.items(.main_tok)[info.body];
    const first_param = if (info.params.len != 0) ast_target.nodes.items(.main_tok)[info.params[0]] else end;
    var i = ast_target.nodes.items(.main_tok)[node];
    const lex = &self.ws.files.items(.lexed)[fi];
    const tags = lex.tokens.items(.tag);
    const target_src = self.ws.files.items(.src)[fi];
    var subst: typeck.TypeSubst = if (self.tctx.nominalSubst(self_ty)) |bindings| bindings.* else .{};
    subst.self_ty = self_ty;
    subst.setItemScope(self.res, item);

    // Project the expected return onto R, including wrappers such as Result<R, E>.
    var hints: [4]TypeId = @splat(typeck.TY_ERROR);
    if (self.tctx.fn_sigs.get(item)) |sig|
        inferCallType(self.tctx, params, &hints, sig.ret_ty, hint_ty, false);

    var ai: usize = 0;
    for (info.params) |param| {
        if (ast_target.nodes.items(.lhs)[param] == parser.null_node) continue;
        if (ai == eval_args.len) break;
        const actual = eval_args[ai].ty;
        ai += 1;
        const ty = ast_target.nodes.items(.rhs)[param];
        if (ty == parser.null_node or ast_target.nodes.items(.tag)[ty] != .ty_impl_trait) continue;
        const bound = ast_target.nodes.items(.lhs)[ty];
        if (bound == parser.null_node or ast_target.nodes.items(.tag)[bound] != .ty_path) continue;
        try self.inferCallableOutput(fi, ast_target.nodes.items(.lhs)[bound], ast_target.nodes.items(.rhs)[bound], actual, subst, params, types, hints);
    }

    // Visit inline bounds and the where clause, skipping value parameters.
    while (i + 5 < end) : (i += 1) {
        if (i == first_param) {
            while (i < end and tags[i] != .kw_where) i += 1;
            continue;
        }
        if (owner != null and tags[i + 1] == .colon_colon and tags[i + 3] == .colon and i + 7 < end and tags[i + 5] == .lt and tags[i + 7] == .gt and std.mem.eql(u8, resolve.tokText(target_src, lex, i + 2), "Item")) {
            const idx = genericIndex(params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i)) orelse continue) orelse continue;
            const slot = genericIndex(owner.?.params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i + 6)) orelse continue) orelse continue;
            const trait = self.ws.interner.lookup(resolve.tokText(target_src, lex, i + 4)) orelse continue;
            const base = self.tctx.derefAll(types[idx]);
            const element = switch (self.tctx.types.items(.tag)[base]) {
                .array, .slice, .vec_ty => self.tctx.types.items(.a)[base],
                else => try @import("../../typeck/projection.zig").iteratorItem(self.gpa, self.ws, self.res, self.tctx, base),
            };
            if (owner.?.slots[slot] == typeck.TY_ERROR) owner.?.slots[slot] = boundArgument(self, trait, element) orelse continue;
        }
        if (tags[i + 1] != .colon) continue;
        const trait = resolve.tokText(target_src, lex, i + 2);
        const idx = genericIndex(params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i)) orelse continue) orelse continue;
        const callable = types[idx];
        const kind = self.tctx.types.items(.tag)[callable];
        if (owner != null and tags[i + 3] == .lt and tags[i + 5] == .gt) {
            const slot = genericIndex(owner.?.params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i + 4)) orelse continue) orelse continue;
            if (owner.?.slots[slot] == typeck.TY_ERROR) owner.?.slots[slot] = boundArgument(self, self.ws.interner.lookup(trait) orelse continue, callable) orelse continue;
        }
        const into_iter = std.mem.eql(u8, trait, "IntoIterator");
        if (i + 7 < end and tags[i + 3] == .lt and tags[i + 5] == .eq and
            (tags[i + 7] == .gt or tags[i + 7] == .shr) and (into_iter or std.mem.eql(u8, trait, "Iterator")))
        {
            const projection = resolve.tokText(target_src, lex, i + 4);
            const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, i + 6)) orelse continue;
            // Iterator's blanket IntoIterator impl has IntoIter = Self.
            if (into_iter and std.mem.eql(u8, projection, "IntoIter") and
                (self.storedIterator(callable) != null or self.iteratorNextMethod(callable) != null or
                    (kind == .vec_ty and self.tctx.types.items(.b)[callable] == 1)))
            {
                const slot = if (genericIndex(params, sym)) |index| &types[index] else if (owner) |o|
                    &o.slots[genericIndex(o.params, sym) orelse continue]
                else
                    continue;
                if (slot.* != typeck.TY_ERROR and slot.* != callable) return error.UnsupportedConstruct;
                slot.* = callable;
                continue;
            }
            if (!std.mem.eql(u8, projection, "Item")) continue;
            const slot = genericIndex(params, sym) orelse continue;
            const elem = if (self.isArgs(callable))
                try self.argsItem(callable)
            else if (self.tctx.dynIteratorItem(self.ws, callable)) |iter_item|
                iter_item
            else if (kind == .vec_ty and (self.tctx.types.items(.b)[callable] == 1 or std.mem.eql(u8, trait, "IntoIterator")))
                self.bufferElem(callable)
            else
                continue;
            if (types[slot] != typeck.TY_ERROR and types[slot] != elem) return error.UnsupportedConstruct;
            types[slot] = elem;
            continue;
        }
        try self.inferCallableOutput(fi, i + 2, end, callable, subst, params, types, hints);
    }
}

pub fn inferCallableOutput(
    self: *FnLowerer,
    fi: FileId,
    trait_tok: u32,
    end: u32,
    callable: TypeId,
    owner: typeck.TypeSubst,
    params: typeck.GenericParamList,
    types: *[4]TypeId,
    hints: [4]TypeId,
) !void {
    const lex = &self.ws.files.items(.lexed)[fi];
    const tags = lex.tokens.items(.tag);
    const target_src = self.ws.files.items(.src)[fi];
    if (trait_tok + 2 >= end or tags[trait_tok + 1] != .l_paren) return;
    const trait = resolve.tokText(target_src, lex, trait_tok);
    if (!std.mem.eql(u8, trait, "FnOnce") and !std.mem.eql(u8, trait, "FnMut") and !std.mem.eql(u8, trait, "Fn")) return;
    const kind = self.tctx.types.items(.tag)[callable];
    if (kind != .closure_ty and kind != .fn_ptr) return;

    var subst = owner;
    for (params.syms[0..params.len]) |sym| {
        const slot = genericIndex(params, sym) orelse continue;
        if (types[slot] != typeck.TY_ERROR) subst.add(sym, types[slot]);
    }

    // Only top-level commas separate callable inputs.
    var inputs: [max_params]TypeId = undefined;
    var count: usize = 0;
    const first = trait_tok + 2;
    var begin = first;
    var close = first;
    var nesting: usize = 0;
    while (close < end) : (close += 1) {
        switch (tags[close]) {
            .lt, .l_paren, .l_bracket => nesting += 1,
            .gt, .r_bracket => nesting -|= 1,
            .shr => nesting -|= 2,
            .comma, .r_paren => {
                if (nesting != 0) {
                    if (tags[close] == .r_paren) nesting -= 1;
                    continue;
                }
                if (begin != close) {
                    if (count == inputs.len) return error.TooManyParams;
                    inputs[count] = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, begin, close, &subst);
                    count += 1;
                }
                if (tags[close] == .r_paren) break;
                begin = close + 1;
            },
            else => {},
        }
    }
    if (close >= end) return;
    const has_output = close + 2 < end and tags[close + 1] == .arrow;
    const input = if (count == 1) inputs[0] else typeck.TY_ERROR;
    if (kind == .closure_ty) {
        if (self.out.wave_parent) |parent| if (self.tctx.types.items(.a)[callable] < parent.closures.items.len) return error.RequiresOwner;
        const record = &self.out.closures.items[self.tctx.types.items(.a)[callable]];
        // Reborrow each argument using the bound's mutability and pointee,
        // even when the call supplies a mutable reference or a fixed array.
        for (inputs[0..count], 0..) |ty, i| {
            if (self.tctx.derefAll(ty) == typeck.TY_ERROR) continue;
            const tag = self.tctx.types.items(.tag)[ty];
            // An Err-only call cannot infer the Ok payload (and vice versa).
            // Keep the declared Result layout across all closure calls.
            if (tag == .result_ty) {
                if (FnLowerer.typeHasParam(self.tctx, ty)) continue;
            } else if (ty != typeck.TY_SLICE_U8 and tag != .ref_imm and tag != .ref_mut) continue;
            if (record.bound_inputs[i] != typeck.TY_ERROR and record.bound_inputs[i] != ty)
                return error.UnsupportedConstruct;
            record.bound_inputs[i] = ty;
        }
        if (!has_output) return;
        // A concrete bound takes precedence over a surrounding expression hint.
        const start = close + 2;
        var stop = start;
        var depth: usize = 0;
        while (stop < end) : (stop += 1) {
            switch (tags[stop]) {
                .lt, .l_paren, .l_bracket => depth += 1,
                .gt, .r_paren, .r_bracket, .shr => {
                    if (depth == 0) break;
                    depth -|= if (tags[stop] == .shr) @as(usize, 2) else 1;
                    if (depth == 0) {
                        stop += 1;
                        break;
                    }
                },
                .comma, .plus => if (depth == 0) break,
                else => {},
            }
        }
        const output = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, start, stop, &subst);
        const payload = if (self.tctx.types.items(.tag)[output] == .option_ty) self.tctx.types.items(.a)[output] else output;
        if (payload == typeck.TY_BOOL or self.tctx.isInt(payload) or
            (self.tctx.types.items(.tag)[payload] == .vec_ty and !FnLowerer.typeHasParam(self.tctx, payload)))
            record.bound_output = output
        else if (self.tctx.types.items(.tag)[output] == .result_ty and
            self.tctx.isIoError(self.tctx.types.items(.b)[output]) and self.tctx.types.items(.a)[output] != typeck.TY_ERROR)
            record.bound_output = output;
    }
    if (!has_output) return;
    const output_tok = close + 2;
    if (output_tok + 3 < end and tags[output_tok + 1] == .lt and tags[output_tok + 3] == .gt) {
        const output = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, output_tok, output_tok + 4, &subst);
        if (self.tctx.types.items(.tag)[output] != .vec_ty or self.isDeque(output)) return;
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, output_tok + 2)) orelse return;
        const slot = genericIndex(params, sym) orelse return;
        if (types[slot] != typeck.TY_ERROR) return;
        const result = if (kind == .fn_ptr) self.tctx.extra_types.items[self.tctx.types.items(.a)[callable]] else try self.inferClosureRetType(self.tctx.types.items(.a)[callable], inputs[0..count], typeck.TY_ERROR);
        if (self.tctx.types.items(.tag)[result] == .vec_ty) types[slot] = self.tctx.types.items(.a)[result];
        return;
    }
    const bare = output_tok + 1 == end or switch (tags[output_tok + 1]) {
        .comma, .gt, .plus => true,
        else => false,
    };
    const data = self.tctx.types.items(.a)[callable];
    if (bare and tags[output_tok] == .ident) {
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, output_tok)) orelse return;
        const slot = genericIndex(params, sym) orelse return;
        if (types[slot] != typeck.TY_ERROR) return;
        const ret = if (kind == .fn_ptr) blk: {
            if (self.tctx.types.items(.b)[callable] != count) return error.UnsupportedConstruct;
            break :blk self.tctx.extra_types.items[data];
        } else try self.inferClosureRetType(data, inputs[0..count], hints[slot]);
        if (ret != typeck.TY_ERROR) types[slot] = ret;
        return;
    }
    if (close + 7 >= end or
        !std.mem.eql(u8, resolve.tokText(target_src, lex, close + 2), "Result") or tags[close + 3] != .lt or
        tags[close + 5] != .comma or tags[close + 7] != .gt) return;
    if (input == typeck.TY_ERROR) return;
    const ret = if (kind == .fn_ptr) blk: {
        if (self.tctx.types.items(.b)[callable] != 1) return error.UnsupportedConstruct;
        break :blk self.tctx.extra_types.items[data];
    } else try self.inferClosureRetType(data, &.{input}, typeck.TY_ERROR);
    if (self.tctx.types.items(.tag)[ret] != .result_ty) return;
    for ([_]u32{ close + 4, close + 6 }, [_]TypeId{ self.tctx.types.items(.a)[ret], self.tctx.types.items(.b)[ret] }) |tok, ty| {
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, tok)) orelse continue;
        const slot = genericIndex(params, sym) orelse continue;
        if (types[slot] == typeck.TY_ERROR) types[slot] = ty;
    }
}

// Walk the signature without constructing substituted types. Only the
// outer argument can unsize a buffer, never a field inside a container.
pub fn referencePointee(self: *FnLowerer, ty: TypeId) !?TypeId {
    // The compact &[u8] type has no explicit reference node.
    if (ty == typeck.TY_SLICE_U8) return try self.tctx.internSlice(self.gpa, typeck.TY_U8);
    return switch (self.tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut => self.tctx.derefType(ty),
        else => null,
    };
}

pub fn inferSourceType(self: *FnLowerer, params: typeck.GenericParamList, slots: *[4]TypeId, formal: TypeId, actual: TypeId, argument: bool) !void {
    // Bind &H to the actual pointee before matching a From impl or
    // specializing a call. internRef restores the compact &[u8] type.
    if (self.tctx.types.items(.tag)[formal] == .ref_imm) {
        const inner = self.tctx.derefType(formal);
        if (self.tctx.types.items(.tag)[inner] == .generic_param) {
            const source = try self.referencePointee(actual) orelse return;
            return inferCallType(self.tctx, params, slots, inner, source, false);
        }
    }
    inferCallType(self.tctx, params, slots, formal, actual, argument);
}

pub fn inferCallType(tc: *const typeck.TypeContext, params: typeck.GenericParamList, slots: *[4]TypeId, formal: TypeId, actual: TypeId, argument: bool) void {
    if (formal >= tc.types.len or actual >= tc.types.len or actual == typeck.TY_ERROR) return;
    const tags = tc.types.items(.tag);
    const left = tc.types.items(.a);
    const right = tc.types.items(.b);
    const ft = tags[formal];
    const at = tags[actual];
    if (ft == .generic_param) {
        const slot = genericIndex(params, @fromBackingInt(@intCast(left[formal]))) orelse return;
        if (slots[slot] == typeck.TY_ERROR) slots[slot] = actual;
        return;
    }
    // The canonical &[u8] has no reference or slice nodes to descend.
    if (actual == typeck.TY_SLICE_U8 and ft == .ref_imm and tags[left[formal]] == .slice) {
        inferCallType(tc, params, slots, left[left[formal]], typeck.TY_U8, false);
        return;
    }
    if (argument) {
        if (ft == .ref_mut and (at == .ref_imm or actual == typeck.TY_SLICE_U8)) return;
        const target = if (ft == .ref_imm or ft == .ref_mut) left[formal] else formal;
        if (tags[target] == .slice) {
            const source = if (at == .ref_imm or at == .ref_mut) left[actual] else actual;
            const elem = if (actual == typeck.TY_SLICE_U8) typeck.TY_U8 else switch (tags[source]) {
                .array, .slice => left[source],
                .vec_ty => if (right[source] == 0) left[source] else return,
                else => return,
            };
            inferCallType(tc, params, slots, left[target], elem, false);
            return;
        }
    }
    if (ft != at and !(ft == .ref_imm and at == .ref_mut)) return;
    if (tc.channelElem(formal)) |inner| {
        if (tc.structNameSym(formal) != tc.structNameSym(actual)) return;
        return inferCallType(tc, params, slots, inner, tc.channelElem(actual) orelse return, false);
    }
    if (tc.wrappingInner(formal)) |inner| {
        const concrete = tc.wrappingInner(actual) orelse return;
        return inferCallType(tc, params, slots, inner, concrete, false);
    }
    switch (ft) {
        .ptr_const, .ptr_mut, .ref_imm, .ref_mut, .slice, .option_ty, .set_ty, .cow_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty => inferCallType(tc, params, slots, left[formal], left[actual], false),
        .array, .box_ty, .vec_ty, .mutex_ty, .cell_ty, .range_ty => {
            if (right[formal] == right[actual])
                inferCallType(tc, params, slots, left[formal], left[actual], false);
        },
        .result_ty, .map_ty => {
            inferCallType(tc, params, slots, left[formal], left[actual], false);
            inferCallType(tc, params, slots, right[formal], right[actual], false);
        },
        .tuple => {
            if (right[formal] != right[actual]) return;
            const elems = tc.extra_types.items;
            for (0..right[formal]) |i|
                inferCallType(tc, params, slots, elems[left[formal] + i], elems[left[actual] + i], false);
        },
        .struct_ty, .enum_ty => {
            if (tc.boundElem(formal)) |elem| {
                inferCallType(tc, params, slots, elem, tc.boundElem(actual) orelse return, false);
                return;
            }
            if (receiverItem(tc, formal) != receiverItem(tc, actual)) return;
            const pattern = tc.nominalSubst(formal) orelse return;
            const instance = tc.nominalSubst(actual) orelse return;
            for (pattern.args[0..pattern.len], 0..) |inner, i| {
                const concrete = instance.lookup(pattern.params[i]) orelse continue;
                inferCallType(tc, params, slots, inner, concrete, false);
            }
        },
        else => {},
    }
}

pub fn resolveTypeNodeIn(self: *FnLowerer, row: resolve.ItemRow, node: NodeIndex) Allocator.Error!TypeId {
    if (node == parser.null_node) return typeck.TY_VOID;
    const fi = row.file_id;
    const ast_file = &self.ws.files.items(.ast)[fi];
    const desc = ast_file.nodes.get(node);
    const lex = &self.ws.files.items(.lexed)[fi];
    if (desc.tag == .ty_ptr) {
        const inner = try self.resolveTypeNodeIn(row, desc.lhs);
        return self.tctx.internPtr(self.gpa, inner, lex.tokens.items(.tag)[desc.main_tok + 1] == .kw_mut);
    }
    const ty = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, node, &.{ .scope = row.scope });
    if (ty != typeck.TY_ERROR or desc.tag != .ty_path or desc.rhs <= desc.lhs) return ty;
    // Darwin LP64 aliases may come from a sysroot module without a loaded definition.
    const name = resolve.tokText(self.ws.files.items(.src)[fi], lex, desc.rhs - 1);
    const aliases = std.StaticStringMap(TypeId).initComptime(.{
        .{ "c_char", typeck.TY_I8 },      .{ "c_schar", typeck.TY_I8 },      .{ "c_uchar", typeck.TY_U8 },
        .{ "c_short", typeck.TY_I16 },    .{ "c_ushort", typeck.TY_U16 },    .{ "c_int", typeck.TY_I32 },
        .{ "c_uint", typeck.TY_U32 },     .{ "c_long", typeck.TY_I64 },      .{ "c_ulong", typeck.TY_U64 },
        .{ "c_longlong", typeck.TY_I64 }, .{ "c_ulonglong", typeck.TY_U64 }, .{ "size_t", typeck.TY_USIZE },
        .{ "ssize_t", typeck.TY_ISIZE },  .{ "off_t", typeck.TY_I64 },       .{ "c_void", typeck.TY_VOID },
    });
    return aliases.get(name) orelse ty;
}

// Resolve a vector's element layout before emitting its initializer. An
// associated type in Vec<O::Item> can depend on an O supplied later in the
// call. Inspect declarations only, preserving argument evaluation order.
pub fn vectorArgumentHint(self: *FnLowerer, item: ItemId, args: []const NodeIndex, index: usize, formal_ty: TypeId) Allocator.Error!?TypeId {
    const fi = self.res.items.items(.file_id)[item];
    const tree = &self.ws.files.items(.ast)[fi];
    const params = tree.fnInfo(self.res.items.items(.ast_node)[item]).params;
    if (params.len != args.len or args.len < 2) return null;
    const target = tree.nodes.items(.rhs)[params[index]];
    if (target == parser.null_node or tree.nodes.items(.tag)[target] != .ty_path) return null;
    if (formal_ty != typeck.TY_ERROR and self.tctx.types.items(.tag)[formal_ty] != .vec_ty) return null;
    const impl_node = self.res.items.items(.impl_node)[item];
    if (impl_node == parser.null_node) return null;
    const generics = try typeck.extractImplGenericParams(self.gpa, self.ws, fi, impl_node);
    var bindings = typeck.TypeSubst{};
    bindings.setItemScope(self.res, item);
    for (params, args, 0..) |param, arg, i| {
        if (i == index) continue;
        const formal = tree.nodes.items(.rhs)[param];
        if (formal == parser.null_node) continue;
        const path = tree.nodes.get(formal);
        if (path.tag != .ty_path or path.rhs != path.lhs + 1) continue;
        const sym = self.ws.interner.lookup(resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], path.lhs)) orelse continue;
        if (genericIndex(generics, sym) == null) continue;
        const expr = self.ast().nodes.get(arg);
        const borrowed = expr.tag == .expr_unary and self.lexed().tokens.items(.tag)[expr.main_tok] == .amp;
        const name = try self.localPathSym(if (borrowed) expr.lhs else arg);
        if (name == .empty) continue;
        var ty = if (self.lookupLocal(name)) |local| local.ty else blk: {
            const decl = self.lookupScopedConst(name) orelse continue;
            const file = self.res.items.items(.file_id)[decl];
            const node = self.ws.files.items(.ast)[file].nodes.items(.lhs)[self.res.items.items(.ast_node)[decl]];
            if (node == parser.null_node) continue;
            var scope = typeck.TypeSubst{};
            scope.setItemScope(self.res, decl);
            break :blk try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, file, node, &scope);
        };
        if (ty == typeck.TY_ERROR or FnLowerer.typeHasParam(self.tctx, ty)) continue;
        if (borrowed) ty = try self.tctx.internRef(self.gpa, ty, self.lexed().tokens.items(.tag)[expr.main_tok + 1] == .kw_mut);
        if (bindings.lookup(sym)) |previous| {
            if (previous != ty) return null;
        } else bindings.add(sym, ty);
    }
    if (bindings.len == 0) return null;
    const vec = try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, target, &bindings);
    if (self.tctx.types.items(.tag)[vec] != .vec_ty or self.tctx.types.items(.a)[vec] == typeck.TY_ERROR or FnLowerer.typeHasParam(self.tctx, vec)) return null;
    return vec;
}
