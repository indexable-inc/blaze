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
    else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty and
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
    const recv_lv = if (cloning or ((into or as_mut) and try self.localPathSym(recv_node) != .empty))
        null
    else
        try self.lowerPlaceAddr(recv_node, .receiver);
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
        "iter_mut",    "as_mut",          "as_mut_slice",  "as_mut_ptr",         "swap",                  "get_mut",       "first_mut",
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
