const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const resolveFnSpec = root.resolveFnSpec;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const hashState = @import("hash_format.zig").hashState;
const randomConstructor = @import("hash_format.zig").randomConstructor;
const hashMethod = @import("hash_format.zig").hashMethod;

// One explicit star consumes exactly one layer. In particular, a
// reference to a wrapper must not dispatch to the wrapper's impl.
pub fn overloadedDeref(self: *FnLowerer, operand: Val, mutable: bool) anyerror!?Val {
    if (operand.ty >= self.tctx.types.len) return null;
    if (self.tctx.isManuallyDrop(operand.ty)) {
        const inner = self.tctx.types.items(.a)[operand.ty];
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, mutable), .val = operand.val };
    }
    switch (self.tctx.types.items(.tag)[operand.ty]) {
        .struct_ty, .enum_ty => {
            const method = try self.derefMethod(operand.ty, mutable) orelse return error.UnsupportedConstruct;
            return try self.projectDeref(method, operand.ty, operand, mutable);
        },
        else => return null,
    }
}

pub fn derefPlace(self: *FnLowerer, pv: Val) anyerror!LvalueAddr {
    if (self.tctx.isDstRef(pv.ty) or self.tctx.isFatSlice(pv.ty)) {
        if (pv.kind != .slice) return error.UnsupportedConstruct;
        const inner = if (pv.ty == typeck.TY_SLICE_U8)
            try self.tctx.internSlice(self.gpa, typeck.TY_U8)
        else
            self.tctx.derefType(pv.ty);
        return .{ .ptr = pv.val, .ty = inner, .tail_len = pv.len };
    }
    if (pv.kind == .dyn_obj) {
        const pair = try self.referenceValue(pv, false);
        return .{ .ptr = pair.val, .ty = self.tctx.derefType(pv.ty) };
    }
    return .{
        .ptr = try self.toScalar(pv),
        .ty = self.tctx.derefType(pv.ty),
        .deref_string = pv.kind == .agg_ptr and self.tctx.types.items(.tag)[pv.ty] == .string_ty,
    };
}

pub fn pointerDerefView(self: *FnLowerer, ty: TypeId, mutable: bool) !?TypeId {
    switch (self.tctx.types.items(.tag)[ty]) {
        .box_ty => if (mutable and self.tctx.types.items(.b)[ty] == 1) return error.UnsupportedConstruct,
        .ref_imm => if (mutable) return error.UnsupportedConstruct,
        .ref_mut => {},
        else => return null,
    }
    return try self.tctx.internRef(self.gpa, self.tctx.derefType(ty), mutable);
}

pub fn derefPayload(self: *FnLowerer, ptr: ValueId, ty: TypeId, mutable: bool) anyerror!Val {
    if (try self.pointerDerefView(ty, mutable)) |target| return self.emitLoadTyped(ptr, 0, target);
    const tag = self.tctx.types.items(.tag)[ty];
    const recv = Val{ .kind = .agg_ptr, .ty = ty, .val = ptr };
    switch (tag) {
        .string_ty, .vec_ty, .cow_ty => {
            if (mutable and tag == .cow_ty) return error.UnsupportedConstruct;
            var view = try self.coerceToByteSlice(recv);
            if (tag == .string_ty) {
                view.ty = if (ty == try self.pathBufType())
                    try self.tctx.internPathRef(self.gpa, mutable)
                else
                    try self.tctx.internRef(self.gpa, typeck.TY_STR, mutable);
            } else if (mutable) {
                view.ty = try self.mutableSliceRef(view.ty);
            }
            return view;
        },
        .struct_ty, .enum_ty => {
            // Network values have a concrete layout at construction, but
            // signatures name the same payload through a generic parameter.
            if (self.tctx.structNameSym(ty)) |sym| {
                const name = self.ws.interner.get(sym);
                if (std.mem.startsWith(u8, name, "$net::")) {
                    const owner = try self.ws.interner.intern(self.gpa, name["$net::".len..]);
                    const param = try self.tctx.internGenericParam(self.gpa, owner);
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, param, mutable), .val = ptr };
                }
            }
            const method = try self.derefMethod(ty, mutable) orelse return error.UnsupportedConstruct;
            return self.projectDeref(method, ty, recv, mutable);
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn loadThroughRefs(self: *FnLowerer, arg: Val) !Val {
    var v = arg;
    while (v.kind == .scalar and self.tctx.derefType(v.ty) != v.ty)
        v = try self.emitLoadTyped(v.val, 0, self.tctx.derefType(v.ty));
    return v;
}

pub fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const meth_name = self.tokSlice(name_tok);
    const args = self.ast().methodCallArgs(call_node);
    if (try self.collectionEntry(recv_node, meth_name, args)) |result| return result;
    if (args.len == 0 and std.mem.eql(u8, meth_name, "build_hasher") and randomConstructor(self, recv_node))
        return hashState(self, false, null);

    // Evaluate receiver carefully: if it's an lvalue aggregate, preserve its address so `&mut self` mutates in place!
    const unwrap_result = (args.len == 0 and (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "unwrap_unchecked"))) or
        (args.len == 1 and (std.mem.eql(u8, meth_name, "expect") or
            std.mem.eql(u8, meth_name, "unwrap_or") or std.mem.eql(u8, meth_name, "unwrap_or_else")));
    const as_bstr = args.len == 0 and std.mem.eql(u8, meth_name, "as_bstr");
    const recv_hint: TypeId = if (as_bstr and self.ast().nodes.items(.tag)[recv_node] == .expr_array)
        typeck.TY_SLICE_U8
    else if (unwrap_result and hint_ty != typeck.TY_ERROR)
        try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64)
    else if (args.len == 0 and hint_ty < self.tctx.types.len and std.mem.eql(u8, meth_name, "try_into")) blk: {
        // Box<[T; N]> fixes the element width before vec![0; n] allocates.
        const tc = self.tctx;
        const ok = if (tc.types.items(.tag)[hint_ty] == .result_ty) tc.types.items(.a)[hint_ty] else hint_ty;
        if (ok >= tc.types.len or tc.types.items(.tag)[ok] != .box_ty or tc.types.items(.b)[ok] != 0) break :blk typeck.TY_ERROR;
        const array = tc.derefType(ok);
        if (tc.types.items(.tag)[array] != .array) break :blk typeck.TY_ERROR;
        break :blk try tc.internBox(self.gpa, try tc.internSlice(self.gpa, tc.types.items(.a)[array]));
    } else if (args.len == 0 and std.mem.eql(u8, meth_name, "into_boxed_slice")) blk: {
        const elem = self.tctx.sliceElemType(hint_ty) orelse break :blk typeck.TY_ERROR;
        break :blk try self.tctx.internVec(self.gpa, elem);
    } else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty and
        (std.mem.eql(u8, meth_name, "or") or std.mem.eql(u8, meth_name, "xor") or std.mem.eql(u8, meth_name, "filter") or std.mem.eql(u8, meth_name, "inspect")))
        hint_ty
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "flatten") and hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        try self.tctx.internOption(self.gpa, hint_ty)
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "map")) blk: {
        // map can change the success type. Only its input constrains the receiver.
        const input = try self.mapInputHint(args[0]);
        if (input == typeck.TY_ERROR) break :blk typeck.TY_ERROR;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            break :blk try self.tctx.internOption(self.gpa, input);
        break :blk try self.tctx.internResult(self.gpa, input, typeck.TY_ERROR);
    } else if (args.len == 1 and hint_ty != typeck.TY_ERROR and
        (std.mem.eql(u8, meth_name, "map_err") or std.mem.eql(u8, meth_name, "or_else")))
    blk: {
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty and
            std.mem.eql(u8, meth_name, "or_else")) break :blk hint_ty;
        const ok_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            hint_ty;
        break :blk try self.tctx.internResult(self.gpa, ok_ty, typeck.TY_ERROR);
    } else if (args.len == 1 and (std.mem.eql(u8, meth_name, "context") or std.mem.eql(u8, meth_name, "with_context")) and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        // Context preserves the success type. The receiver determines its own error type.
        try self.tctx.internResult(self.gpa, self.tctx.types.items(.a)[hint_ty], typeck.TY_ERROR)
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        try self.tctx.internOption(self.gpa, self.tctx.types.items(.a)[hint_ty])
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "into_iter") and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty and self.tctx.types.items(.b)[hint_ty] == 1)
        try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[hint_ty])
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "ok") and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        try self.tctx.internResult(self.gpa, self.tctx.types.items(.a)[hint_ty], typeck.TY_I64)
    else if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) blk: {
        if (self.tctx.sliceElemType(hint_ty)) |elem| {
            const inner = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            break :blk try self.tctx.internSlice(self.gpa, inner);
        }
        break :blk typeck.TY_ERROR;
    } else typeck.TY_ERROR;
    // A clone borrows its receiver. Lvalue lookup can already dereference
    // a boxed local, losing the distinction between Box<T>, Arc<T> and T.
    const cloning = args.len == 0 and std.mem.eql(u8, meth_name, "clone");
    // A status-only temporary is dropped immediately after the probe.
    const saved_probe = self.lock_probe;
    defer self.lock_probe = saved_probe;
    if (args.len == 0 and (std.mem.eql(u8, meth_name, "is_ok") or std.mem.eql(u8, meth_name, "is_err")))
        self.lock_probe = recv_node;
    // Into consumes the original value. Projecting a local &[T; N] to
    // its array place would discard the reference needed by From<&H>.
    const into = args.len == 0 and std.mem.eql(u8, meth_name, "into");
    const as_mut = args.len == 0 and std.mem.eql(u8, meth_name, "as_mut");
    var recv_lv = if (cloning or ((into or as_mut) and try self.localPathSym(recv_node) != .empty))
        null
    else
        try self.lowerPlaceAddr(recv_node, .receiver);
    if (recv_lv) |*place| {
        if (self.ast().nodes.items(.tag)[recv_node] == .expr_field and
            (place.ty == typeck.TY_ERROR or (self.tctx.types.items(.tag)[place.ty] == .generic_param and
                self.tctx.types.items(.a)[place.ty] == (self.ws.interner.lookup("NonNull") orelse SymId.empty).index())))
            place.ty = try qualifiedFieldType(self, recv_node, place.ty) orelse place.ty;
    }
    const recv: Val = if (recv_lv) |lv| blk: {
        if (lv.tail_len != null) break :blk try self.borrowUnsizedPlace(lv, as_mut);
        if (self.tctx.isAggregate(lv.ty)) {
            break :blk Val{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr };
        }
        // The field projection already evaluated its base and index.
        if (self.ast().nodes.items(.tag)[recv_node] == .expr_field)
            break :blk try self.emitLoadTyped(lv.ptr, 0, lv.ty);
        break :blk try self.lowerExprWithHint(recv_node, recv_hint);
    } else try self.lowerExprWithHint(recv_node, recv_hint);
    if (self.recovering and recv.ty == typeck.TY_ERROR) return self.poisonVal();
    if (std.mem.startsWith(u8, meth_name, "write") or std.mem.eql(u8, meth_name, "finish") or std.mem.eql(u8, meth_name, "build_hasher"))
        if (try hashMethod(self, recv, meth_name, args)) |value| return value;
    const target = if (hint_ty == typeck.TY_ERROR and (as_mut or (args.len == 0 and std.mem.eql(u8, meth_name, "as_ref"))))
        try self.traitBoundTarget(recv_node, recv.ty, if (as_mut) .AsMut else .AsRef)
    else
        hint_ty;
    const result = try self.dispatchMethod(call_node, recv_node, meth_name, target, recv, recv_lv, 0);
    if (into) try self.consumeLocal(recv_node, .move);
    // A borrowed write on an owned temporary must release the pipe before
    // the next statement can wait for the child to read EOF.
    if (recv_lv == null and self.tctx.hostType(.ChildStdin) == recv.ty and
        (std.mem.eql(u8, meth_name, "write_all") or std.mem.eql(u8, meth_name, "write") or std.mem.eql(u8, meth_name, "flush")))
        try self.dropValue(recv);
    return result;
}

pub fn derefMethod(self: *FnLowerer, ty: TypeId, mutable: bool) !?ItemId {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const name = try self.ws.interner.intern(self.gpa, if (mutable) "deref_mut" else "deref");
    const trait_name = try self.ws.interner.intern(self.gpa, if (mutable) "DerefMut" else "Deref");
    return self.lookupTraitMethod(ty, owner, trait_name, name);
}

pub fn projectDeref(self: *FnLowerer, method: ItemId, ty: TypeId, recv: Val, mutable: bool) anyerror!Val {
    const projected = try self.emitGenericItemCall(method, ty, recv, &.{}, null, typeck.TY_ERROR);
    // &[u8] is interned as a primitive, unlike &str and other &[T].
    if (!mutable and projected.ty == typeck.TY_SLICE_U8 and projected.kind == .slice) return projected;
    const expected: typeck.TypeTag = if (mutable) .ref_mut else .ref_imm;
    if (self.tctx.types.items(.tag)[projected.ty] != expected) return error.UnsupportedConstruct;
    return projected;
}

// Inspect signatures before emitting any calls. A mutable method at the
// end of a chain needs a mutable borrow at every preceding projection.
pub fn needsMutableTarget(self: *FnLowerer, first: TypeId, name: SymId) !bool {
    var ty = first;
    for (0..8) |_| {
        const method = try self.derefMethod(ty, false) orelse break;
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), false);
        ty = self.tctx.derefAll(spec.ret_ty);
        const owner = self.tctx.structNameSym(ty) orelse break;
        if (try self.lookupDotMethod(ty, owner, name)) |item| {
            const target = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, ty, @splat(typeck.TY_ERROR), @splat(0), false);
            return target.param_len != 0 and target.params[0].is_self and self.tctx.types.items(.tag)[target.params[0].ty] == .ref_mut;
        }
    }
    const spelling = self.ws.interner.get(name);
    for ([_][]const u8{
        "push",        "push_str",        "pop",           "clear",              "truncate",              "extend",        "extend_from_slice",
        "insert",      "replace",         "get_or_insert", "get_or_insert_with", "get_or_insert_default", "remove",        "swap_remove",
        "sort",        "sort_by",         "sort_by_key",   "sort_unstable",      "split_off",             "splice",        "retain_mut",
        "dedup",       "dedup_by",        "dedup_by_key",  "reverse",            "swap",                  "drain",         "retain",
        "resize",      "resize_with",     "append",        "reserve",            "reserve_exact",         "shrink_to_fit", "shrink_to",
        "copy_within", "copy_from_slice", "fill",          "fill_with",          "write",                 "write_all",     "write_fmt",
        "flush",       "read",            "read_exact",    "read_to_end",        "read_to_string",        "next",          "next_back",
        "iter_mut",    "as_mut",          "as_mut_slice",  "as_mut_ptr",         "spare_capacity_mut",    "get_mut",       "first_mut",
        "last_mut",    "entry",           "try_reserve",   "try_reserve_exact",  "pop_first",             "replace_range", "each_mut",
    }) |builtin_name| {
        if (std.mem.eql(u8, spelling, builtin_name)) return true;
    }
    return false;
}

pub fn callRefBlanket(self: *FnLowerer, item: ItemId, recv: Val, call_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
    const pattern = tree.implInfo(self.res.items.items(.impl_node)[item]).self_ty;
    var value = recv;
    if (tree.nodes.items(.rhs)[pattern] == 0 and self.tctx.types.items(.tag)[recv.ty] == .ref_mut)
        value.ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(recv.ty), false);
    return self.emitGenericItemCall(item, value.ty, value, self.ast().methodCallArgs(call_node), self.ast().method_turbofish.get(call_node), hint_ty);
}

// A local module can shadow a standard root (e.g. core::State). Type
// lowering skips scoped lookup for those paths. Retry in the declaring
// scope before loading the receiver, retaining the existing field offset.
fn qualifiedFieldType(self: *FnLowerer, node: NodeIndex, original: TypeId) !?TypeId {
    const base = try self.localPathSym(self.ast().nodes.items(.lhs)[node]);
    if (base == .empty) return null;
    const local = self.lookupLocal(base) orelse return null;
    const owner = @import("resolve_method.zig").receiverItem(self.tctx, local.ty);
    if (owner == root.NONE or self.res.items.items(.kind)[owner] != .struct_def) return null;
    const file = self.res.items.items(.file_id)[owner];
    const decl = self.res.items.items(.ast_node)[owner];
    const ast = &self.ws.files.items(.ast)[file];
    const src = self.ws.files.items(.src)[file];
    const lex = &self.ws.files.items(.lexed)[file];
    const field = self.tokSlice(self.ast().nodes.items(.main_tok)[node]);
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    for (ast.extra_data.items[lhs[decl]..rhs[decl]]) |f| {
        if (ast.cfg_disabled_nodes.contains(f) or lhs[f] == root.parser.null_node) continue;
        if (!std.mem.eql(u8, field, root.resolve.tokText(src, lex, lhs[f]))) continue;
        const path = rhs[f];
        if (path == root.parser.null_node or ast.nodes.items(.tag)[path] != .ty_path) return null;
        const first = lhs[path];
        // Standard paths without a loaded declaration can retain only the
        // generic head. Recover the pointee in the declaring struct's scope.
        const end = rhs[path];
        const scope = self.res.items.items(.scope)[owner];
        const tags = lex.tokens.items(.tag);
        if (end >= first + 4 and tags[end - 1] == .gt) {
            var head = first;
            while (head + 2 < end and tags[head + 1] == .colon_colon) head += 2;
            if (head + 3 < end and tags[head + 1] == .lt) {
                const sym = self.ws.interner.lookup(root.resolve.tokText(src, lex, head)) orelse return null;
                const name = if (head == first) blk: {
                    if (self.res.lookupBuiltinAlias(scope, sym)) |alias| break :blk alias.name;
                    if (original == typeck.TY_ERROR) return null;
                    break :blk sym;
                } else blk: {
                    const prefix = root.resolve.tokText(src, lex, first);
                    if (head != first + 4 or !(std.mem.eql(u8, prefix, "core") or std.mem.eql(u8, prefix, "std")) or
                        !std.mem.eql(u8, root.resolve.tokText(src, lex, first + 2), "ptr")) return null;
                    break :blk sym;
                };
                if (std.mem.eql(u8, self.ws.interner.get(name), "NonNull")) {
                    var subst = (self.tctx.nominalSubst(self.tctx.derefAll(local.ty)) orelse return null).*;
                    subst.scope = scope;
                    const elem = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, file, head + 2, end - 1, &subst);
                    if (elem == typeck.TY_ERROR) return null;
                    const ptr = try self.tctx.internPtr(self.gpa, elem, false);
                    const slot = self.tctx.layoutOf(original);
                    const actual = self.tctx.layoutOf(ptr);
                    if (slot.size != actual.size or slot.@"align" != actual.@"align") return null;
                    return try nonNullWrapper(self, name, ptr);
                }
            }
        }
        if (original != typeck.TY_ERROR or end < first + 3) return null;
        const head = rhs[path] - 1;
        const name = self.ws.interner.lookup(root.resolve.tokText(src, lex, head)) orelse return null;
        const item = self.res.pathType(self.ws, file, scope, first, head, name, null) orelse return null;
        const ty = self.tctx.item_to_type.get(item) orelse return null;
        const slot = self.tctx.layoutOf(typeck.TY_ERROR);
        const actual = self.tctx.layoutOf(ty);
        if (actual.size > slot.size or actual.@"align" > slot.@"align") return null;
        return ty;
    }
    return null;
}

pub fn nonNullWrapper(self: *FnLowerer, name: SymId, ptr: TypeId) !TypeId {
    const field = try self.ws.interner.intern(self.gpa, "pointer");
    return self.tctx.createAnonStruct(self.gpa, name, &.{field}, &.{ptr});
}

// A let-bound raw cast can acquire its pointee from a tuple or Result tuple
// return. Follow the actual binding and tuple position, never a matching
// pointer somewhere else in the signature.
pub fn returnedCastTarget(self: *FnLowerer, call: NodeIndex) !TypeId {
    const a = self.ast();
    const init = self.lock_binding;
    var ret = self.abi.ret_ty;
    if (init >= a.nodes.len or ret >= self.tctx.types.len) return typeck.TY_ERROR;
    const result = self.tctx.types.items(.tag)[ret] == .result_ty;
    if (result) ret = self.tctx.types.items(.a)[ret];
    if (self.tctx.types.items(.tag)[ret] != .tuple) return typeck.TY_ERROR;
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    var value = init;
    if (tags[init] == .expr_unsafe_block) {
        const body = lhs[init];
        if (rhs[body] != lhs[body] + 1) return typeck.TY_ERROR;
        const stmt = a.extra_data.items[lhs[body]];
        if (tags[stmt] != .stmt_expr) return typeck.TY_ERROR;
        value = lhs[stmt];
    }
    // Unlike slice constructors, a reborrow lowers the star's operand
    // without passing the expected type of the enclosing reference.
    const reborrow = value != call;
    if (reborrow) {
        if (tags[value] != .expr_unary) return typeck.TY_ERROR;
        const tokens = self.lexed().tokens.items(.tag);
        const main = a.nodes.items(.main_tok);
        const star = lhs[value];
        if (tokens[main[value]] != .amp or tags[star] != .expr_unary or tokens[main[star]] != .star or lhs[star] != call) return typeck.TY_ERROR;
    }
    if (self.macro_ast != null or self.item_id >= self.res.items.len or self.res.items.items(.file_id)[self.item_id] != self.file_id) return typeck.TY_ERROR;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return typeck.TY_ERROR;
    const function_body = a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    if (function_body >= tags.len or tags[function_body] != .expr_block) return typeck.TY_ERROR;
    if (self.closure_body != root.parser.null_node) return typeck.TY_ERROR;

    const binding = init + 1;
    if (binding >= tags.len or tags[binding] != .stmt_let) return typeck.TY_ERROR;
    const info = a.letInfo(binding);
    if (info.init_expr != init or (tags[info.pat] != .pat_ident and tags[info.pat] != .pat_path)) return typeck.TY_ERROR;
    const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, info.pat);
    if (sym == .empty) return typeck.TY_ERROR;

    // Nodes are postorder. Stop at the enclosing block or a nested scope.
    var block = binding + 1;
    while (block < tags.len and tags[block] != .expr_block) : (block += 1) {}
    if (block == tags.len) return typeck.TY_ERROR;
    const stmts = a.extra_data.items[lhs[block]..rhs[block]];
    const index = std.mem.indexOfScalar(NodeIndex, stmts, binding) orelse return typeck.TY_ERROR;
    for (stmts[index + 1 ..]) |stmt| {
        if (tags[stmt] == .stmt_let) {
            const next = a.letInfo(stmt);
            if ((tags[next.pat] != .pat_ident and tags[next.pat] != .pat_path) or try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, next.pat) == sym) break;
            continue;
        }
        if (tags[stmt] != .stmt_expr_semi and tags[stmt] != .stmt_expr) break;
        const expr = lhs[stmt];
        var tuple = if (tags[expr] == .expr_return) lhs[expr] else if (block == function_body and tags[stmt] == .stmt_expr and stmt == stmts[stmts.len - 1]) expr else break;
        if (result) {
            if (tuple >= tags.len or tags[tuple] != .expr_call or tags[lhs[tuple]] != .expr_path) break;
            const path = self.collectPathSegments(lhs[lhs[tuple]], rhs[lhs[tuple]]);
            const args = a.callArgs(tuple);
            if (path.len == 0 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Ok") or args.len != 1) break;
            tuple = args[0];
        }
        if (tuple >= tags.len or tags[tuple] != .expr_tuple) break;
        for (a.extra_data.items[lhs[tuple]..rhs[tuple]], 0..) |field, i| {
            if (try self.localPathSym(field) != sym) continue;
            const expected = self.tupleField(ret, @intCast(i)) orelse break;
            if (reborrow) {
                const tag = self.tctx.types.items(.tag)[expected.ty];
                if (tag != .ref_imm and tag != .ref_mut) break;
            } else if (!root.isRawPointer(self.tctx, expected.ty)) break;
            return self.tctx.derefType(expected.ty);
        }
        break;
    }
    return typeck.TY_ERROR;
}
