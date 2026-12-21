const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const pairKind = root.pairKind;
const FnLowerer = root.FnLowerer;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

pub fn transpose(self: *FnLowerer, src: ValueId, ty: TypeId, outer_option: bool) anyerror!Val {
    const inner = self.tctx.types.items(.a)[ty];
    const payload = self.tctx.types.items(.a)[inner];
    const err_ty = self.tctx.types.items(.b)[if (outer_option) inner else ty];
    const out_ty = if (outer_option)
        try self.tctx.internResult(self.gpa, try self.tctx.internOption(self.gpa, payload), err_ty)
    else
        try self.tctx.internOption(self.gpa, try self.tctx.internResult(self.gpa, payload, err_ty));
    const layout = self.tctx.layoutOf(out_ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const nested = try b.createBlock();
    const none = try b.createBlock();
    const failed = try b.createBlock();
    const success = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, try b.load64(src, 0), zero), if (outer_option) nested else failed, if (outer_option) none else nested);
    b.switchToBlock(nested);
    try b.sealBlock(nested);
    try b.branch(try b.cmp(.cmp_ne, try b.load64(src, 8), zero), if (outer_option) failed else success, if (outer_option) success else none);

    b.switchToBlock(none);
    try b.sealBlock(none);
    try b.store64(out, zero, 0);
    if (outer_option) try b.store64(out, zero, 8);
    try b.jump(done);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(out, one, 0);
    if (!outer_option) try b.store64(out, one, 8);
    if (err_ty != typeck.TY_VOID)
        try self.emitStoreTyped(out, if (outer_option) 8 else 16, err_ty, try self.emitLoadTyped(src, if (outer_option) 16 else 8, err_ty));
    try b.jump(done);

    b.switchToBlock(success);
    try b.sealBlock(success);
    try b.store64(out, if (outer_option) zero else one, 0);
    try b.store64(out, if (outer_option) one else zero, 8);
    if (payload != typeck.TY_VOID)
        try self.emitStoreTyped(out, 16, payload, try self.emitLoadTyped(src, 16, payload));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = out_ty, .val = out };
}

pub fn mapInputHint(self: *FnLowerer, callback: NodeIndex) !TypeId {
    const a = self.ast();
    switch (a.nodes.items(.tag)[callback]) {
        .expr_closure => {
            const info = a.closureInfo(callback);
            if (info.param_count == 1 and info.param_pairs[1] != parser.null_node)
                return resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, info.param_pairs[1], &self.localSubst());
        },
        .expr_path => {
            const path = self.collectPathSegments(a.nodes.items(.lhs)[callback], a.nodes.items(.rhs)[callback]);
            const item = try self.hintCallItem(path) orelse return typeck.TY_ERROR;
            const sig = self.tctx.fn_sigs.get(item) orelse return typeck.TY_ERROR;
            const params = self.tctx.fnSigParams(sig);
            if (params.len == 1) return params[0].ty;
        },
        else => {},
    }
    return typeck.TY_ERROR;
}

pub fn lowerUnwrapOr(self: *FnLowerer, ptr: ValueId, ty: TypeId, fallback: union(enum) { default, eager: NodeIndex, lazy: NodeIndex, or_else: NodeIndex }) anyerror!Val {
    // Option::or_else forwards the whole Some and expects an Option from the closure.
    const keep_option = fallback == .or_else;
    const inner_ty = if (keep_option) ty else self.tctx.types.items(.a)[ty];
    // Explicit defaults are eager. Default::default() runs only on None or Err.
    const eager: ?Val = if (fallback == .eager) try self.lowerExprWithHint(fallback.eager, inner_ty) else null;
    if (fallback == .eager) try self.consumeLocal(fallback.eager, .move);
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    if (inner_ty == typeck.TY_VOID and fallback != .lazy) return .{ .kind = .void_val, .ty = inner_ty };
    const tag_v = try self.b.load64(ptr, 0);
    const success = try self.b.cmp(if (self.tctx.types.items(.tag)[ty] == .option_ty) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
    const success_blk = try self.b.createBlock();
    const default_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    if (self.tctx.isAggregate(inner_ty)) {
        const layout = self.tctx.layoutOf(inner_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    }
    try self.b.branch(success, success_blk, default_blk);

    self.b.switchToBlock(success_blk);
    try self.b.sealBlock(success_blk);
    if (eager) |unused| try self.dropValue(unused);
    if (inner_ty != typeck.TY_VOID) {
        const payload = try self.emitLoadTyped(ptr, if (keep_option) 0 else 8, inner_ty);
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, payload);
        } else if (isPairKind(payload.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, payload.val);
            try self.b.writeVar(res_len_var, self.b.current_block, payload.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(payload));
        }
    }
    try self.b.jump(merge_blk);

    self.b.switchToBlock(default_blk);
    try self.b.sealBlock(default_blk);
    if (fallback != .lazy and self.tctx.types.items(.tag)[ty] == .result_ty)
        try self.visitField(null, ptr, 8, self.tctx.types.items(.b)[ty]);
    const def_val = switch (fallback) {
        .default => try self.emitDefaultValue(inner_ty),
        .eager => eager.?,
        .or_else => |node| try self.invokeInlineCallableZero(node, ty),
        .lazy => |node| if (self.tctx.types.items(.tag)[ty] == .option_ty)
            try self.invokeInlineCallableZero(node, inner_ty)
        else blk: {
            const err_ty = self.tctx.types.items(.b)[ty];
            const err = if (err_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = err_ty } else try self.emitLoadTyped(ptr, 8, err_ty);
            break :blk try invokeCombinatorCallable(self, node, err, inner_ty);
        },
    };
    if (inner_ty != typeck.TY_VOID and !self.isTerminated()) {
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, def_val);
        } else if (isPairKind(def_val.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, def_val.val);
            try self.b.writeVar(res_len_var, self.b.current_block, def_val.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_val));
        }
    }
    if (!self.isTerminated()) try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = inner_ty };
    if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = inner_ty, .val = agg_slot };
    if (isPairType(self.tctx, inner_ty)) {
        return .{ .kind = pairKind(self.tctx, inner_ty), .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    return .{ .kind = .scalar, .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk) };
}

pub const OptionBinary = enum { @"or", @"and", xor, zip };

pub fn dropOptionPayloadIf(self: *FnLowerer, opt: Val, discard: ValueId) anyerror!void {
    try dropPayloadIf(self, opt.val, self.tctx.types.items(.a)[opt.ty], discard);
}

pub fn dropPayloadIf(self: *FnLowerer, ptr: ValueId, inner: TypeId, discard: ValueId) anyerror!void {
    if (!self.mayNeedDrop(inner)) return;
    const drop = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(discard, drop, done);
    self.b.switchToBlock(drop);
    try self.b.sealBlock(drop);
    try self.visitField(null, ptr, 8, inner);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
}

pub fn lowerOptionBinary(self: *FnLowerer, op: OptionBinary, ptr: ValueId, ty: TypeId, node: NodeIndex, hint: TypeId) anyerror!Val {
    const rhs_hint = switch (op) {
        .@"or", .xor => ty,
        .@"and" => hint,
        .zip => blk: {
            if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .option_ty) {
                if (self.tupleField(self.tctx.types.items(.a)[hint], 1)) |field|
                    break :blk try self.tctx.internOption(self.gpa, field.ty);
            }
            break :blk typeck.TY_ERROR;
        },
    };
    // An eager argument can mutate the receiver's original place.
    const left = try self.emitSnapshot(ptr, ty);
    const rhs = try self.lowerExprWithHint(node, rhs_hint);
    try self.consumeLocal(node, .move);
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    if (rhs.ty >= self.tctx.types.len or self.tctx.types.items(.tag)[rhs.ty] != .option_ty) return error.UnsupportedConstruct;
    const present = try self.b.load64(left.val, 0);
    const other = try self.b.load64(rhs.val, 0);
    const both = try self.b.bitAnd(present, other);
    if (op == .@"or" or op == .xor) {
        if (rhs.ty != ty) return error.UnsupportedConstruct;
        const result = try self.emitSnapshot(try self.b.select(.ptr, present, left.val, rhs.val), ty);
        if (op == .xor) {
            try self.b.store64(result.val, try self.b.cmp(.cmp_ne, present, other), 0);
            try self.dropOptionPayloadIf(left, both);
        }
        try self.dropOptionPayloadIf(rhs, both);
        return result;
    }
    try self.dropOptionPayloadIf(left, if (op == .zip) try self.b.bitXor(present, both) else present);
    try self.dropOptionPayloadIf(rhs, try self.b.bitXor(other, both));
    if (op == .zip) return self.lowerConditionalOption(both, .{ .zip = .{ .left = left, .right = rhs } }, hint);
    const result = try self.emitSnapshot(rhs.val, rhs.ty);
    try self.b.store64(result.val, both, 0);
    return result;
}

pub const ConditionalPayload = union(enum) {
    zip: struct { left: Val, right: Val },
    eager: NodeIndex,
    lazy: NodeIndex,
    map: struct { ptr: ValueId, ty: TypeId, func: NodeIndex },
};

pub fn lowerConditionalOption(self: *FnLowerer, tag_v: ValueId, source: ConditionalPayload, hint_ty: TypeId) anyerror!Val {
    const out_inner_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        self.tctx.types.items(.a)[hint_ty]
    else
        typeck.TY_ERROR;
    // then_some evaluates its argument even when the receiver is false.
    const eager: ?Val = if (source == .eager) try self.lowerExprWithHint(source.eager, out_inner_hint) else null;
    if (source == .eager) try self.consumeLocal(source.eager, .move);
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(tag_v, some_blk, none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const mapped = switch (source) {
        .eager => eager.?,
        .lazy => |func| try self.invokeInlineCallableZero(func, out_inner_hint),
        .zip => |z| try self.tuplePair(
            try self.emitLoadTyped(z.left.val, 8, self.tctx.types.items(.a)[z.left.ty]),
            try self.emitLoadTyped(z.right.val, 8, self.tctx.types.items(.a)[z.right.ty]),
        ),
        .map => |m| try invokeCombinatorCallable(self, m.func, try self.emitLoadTyped(m.ptr, 8, m.ty), out_inner_hint),
    };
    const out_opt_ty = try self.tctx.internOption(self.gpa, mapped.ty);
    const layout = self.tctx.layoutOf(out_opt_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        try self.b.store64(out_slot, try self.b.constU64(1), 0);
        if (mapped.ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    if (eager) |unused| try self.dropValue(unused);
    try self.b.store64(out_slot, try self.b.constU64(0), 0);
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
}

pub fn invokeCombinatorCallable(self: *FnLowerer, node: NodeIndex, arg: Val, hint: TypeId) anyerror!Val {
    const a = self.ast();
    if (a.nodes.items(.tag)[node] != .expr_path) return self.invokeInlineCallable(node, arg, hint);
    const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
    if (path.len == 0) return self.invokeInlineCallable(node, arg, hint);
    const name = self.tokSlice(path.toks[path.len - 1]);
    const eq = std.mem.eql;
    if (path.len == 1 and self.lookupLocal(try self.ws.interner.intern(self.gpa, name)) != null)
        return self.invokeInlineCallable(node, arg, hint);

    if (eq(u8, name, "drop") and try self.isMemDrop(path)) {
        try self.dropValue(arg);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (try self.resolveFreeFnItem(path)) |item| {
        const sig = self.tctx.fn_sigs.get(item) orelse return error.UnknownFunction;
        const params = self.tctx.fnSigParams(sig);
        if (params.len != 1) return error.UnsupportedConstruct;
        const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item], self.res.items.items(.ast_node)[item]);
        const generics = try sig.withInputs(declared);
        var types: [4]TypeId = @splat(typeck.TY_ERROR);
        if (generics.len != 0) {
            const infer = @import("../call.zig").inferCallType;
            infer(self.tctx, generics, &types, params[0].ty, arg.ty, true);
            if (types[0] == typeck.TY_ERROR and declared.len == 0 and generics.len == 1) types[0] = arg.ty;
            if (hint != typeck.TY_ERROR) infer(self.tctx, generics, &types, sig.ret_ty, hint, false);
        }
        const id = try @import("../traits.zig").ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, typeck.TY_ERROR, types);
        return self.emitPreEvaluatedCall(id, null, &.{arg});
    }

    if (path.len >= 2 and try self.scopedOwner(path) == null) {
        const owner = if (self.importedOwner(path)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(path.toks[path.len - 2]);
        const ty = self.tctx.derefAll(arg.ty);
        const tag = self.tctx.types.items(.tag)[ty];
        if (eq(u8, owner, "str") and eq(u8, name, "to_owned") and ty == typeck.TY_STR)
            return self.copyBuffer(try self.tctx.internString(self.gpa), arg);
        if (eq(u8, owner, "String") and eq(u8, name, "as_str") and tag == .string_ty) {
            var view = try self.coerceToByteSlice(arg);
            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            return view;
        }
        if (eq(u8, owner, "Vec") and eq(u8, name, "as_slice") and tag == .vec_ty) {
            var view = try self.coerceToByteSlice(arg);
            view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, self.tctx.types.items(.a)[ty]), false);
            return view;
        }
        if (eq(u8, owner, "PathBuf") and eq(u8, name, "as_path") and ty == try self.pathBufType())
            return self.borrowedPath(arg);
        if (eq(u8, owner, "Option") and tag == .option_ty and (eq(u8, name, "is_some") or eq(u8, name, "is_none"))) {
            const ptr = (try self.loadThroughRefs(arg)).val;
            const present = try self.b.load64(ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (eq(u8, name, "is_some")) .cmp_ne else .cmp_eq, present, try self.b.constU64(0)) };
        }
        if (eq(u8, name, "as_ref") and (eq(u8, owner, "Arc") or eq(u8, owner, "Box") or eq(u8, owner, "Rc"))) {
            var box = arg;
            while (self.tctx.types.items(.tag)[box.ty] == .ref_imm or self.tctx.types.items(.tag)[box.ty] == .ref_mut)
                box = try self.emitLoadTyped(box.val, 0, self.tctx.derefType(box.ty));
            if (self.tctx.types.items(.tag)[box.ty] == .box_ty) {
                box.ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(box.ty), false);
                return box;
            }
        }
    }
    return self.invokeInlineCallable(node, arg, hint);
}

pub const MapOrVariant = enum { some, ok, err };

pub const MapOrDefault = union(enum) {
    eager: Val,
    lazy_zero: NodeIndex,
    lazy_err: struct { node: NodeIndex, err_ty: TypeId },
};

pub fn lowerPayloadMapOr(self: *FnLowerer, variant: MapOrVariant, opt_ptr: ValueId, inner_ty: TypeId, def_v: Val, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    return lowerPayloadMapOrWith(self, variant, opt_ptr, inner_ty, .{ .eager = def_v }, fn_node, hint_ty);
}

pub fn lowerPayloadMapOrWith(self: *FnLowerer, variant: MapOrVariant, opt_ptr: ValueId, inner_ty: TypeId, def: MapOrDefault, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const tag_v = try self.b.load64(opt_ptr, 0);
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    const match_zero = variant == .ok;
    const eager_ty = switch (def) {
        .eager => |v| v.ty,
        else => typeck.TY_ERROR,
    };
    const eager_kind: @FieldType(Val, "kind") = switch (def) {
        .eager => |v| v.kind,
        else => .void_val,
    };
    try self.b.branch(tag_v, if (match_zero) none_blk else some_blk, if (match_zero) some_blk else none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const payload = if (inner_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = inner_ty } else try self.emitLoadTyped(opt_ptr, 8, inner_ty);
    const mapped = try invokeCombinatorCallable(self, fn_node, payload, if (eager_ty != typeck.TY_ERROR) eager_ty else hint_ty);
    if (def == .eager and !self.isTerminated()) try self.dropValue(def.eager);
    var res_ty = if (mapped.ty != typeck.TY_VOID and mapped.ty != typeck.TY_ERROR) mapped.ty else if (eager_ty != typeck.TY_ERROR) eager_ty else hint_ty;
    var res_kind = if (mapped.kind != .void_val) mapped.kind else eager_kind;
    if (res_kind == .agg_ptr) {
        const layout = self.tctx.layoutOf(res_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(agg_slot, 0, res_ty, mapped);
    } else if (isPairKind(res_kind)) {
        try self.b.writeVar(res_var, self.b.current_block, mapped.val);
        try self.b.writeVar(res_len_var, self.b.current_block, mapped.len);
    } else if (res_kind == .scalar) {
        try self.b.writeVar(res_var, self.b.current_block, mapped.val);
    }
    if (!self.isTerminated()) try self.b.jump(merge_blk);

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    const def_v = switch (def) {
        .eager => |v| v,
        .lazy_zero => |node| try self.invokeInlineCallableZero(node, res_ty),
        .lazy_err => |info| blk: {
            const err_val = if (info.err_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = info.err_ty } else try self.emitLoadTyped(opt_ptr, 8, info.err_ty);
            break :blk try invokeCombinatorCallable(self, info.node, err_val, res_ty);
        },
    };
    if (!self.isTerminated()) {
        if (res_ty == typeck.TY_VOID or res_ty == typeck.TY_ERROR) res_ty = def_v.ty;
        if (res_kind == .void_val) res_kind = def_v.kind;
        if (agg_slot == NONE and res_kind == .agg_ptr) {
            const layout = self.tctx.layoutOf(res_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        }
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, res_ty, def_v);
        } else if (isPairKind(res_kind)) {
            try self.b.writeVar(res_var, self.b.current_block, def_v.val);
            try self.b.writeVar(res_len_var, self.b.current_block, def_v.len);
        } else if (res_kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_v));
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
    if (isPairKind(res_kind)) {
        return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerOptionAndThen(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const tag_v = try self.b.load64(opt_ptr, 0);
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(tag_v, some_blk, none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const payload = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
    const mapped = try invokeCombinatorCallable(self, fn_node, payload, hint_ty);
    const out_opt_ty = mapped.ty;
    const layout = self.tctx.layoutOf(out_opt_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        try self.emitStoreTyped(out_slot, 0, out_opt_ty, mapped);
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    try self.b.store64(out_slot, try self.b.constU64(0), 0);
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
}

pub const ResultOp = enum { map, and_then, or_else, @"and", @"or" };

pub fn lowerResultMap(self: *FnLowerer, ptr: ValueId, ty: TypeId, arg: NodeIndex, hint_ty: TypeId, op: ResultOp) anyerror!Val {
    const on_err = op == .@"or" or op == .or_else;
    const eager = op == .@"or" or op == .@"and";
    const flatten = op != .map;
    const input = if (on_err) self.tctx.types.items(.b)[ty] else self.tctx.types.items(.a)[ty];
    const kept = if (on_err) self.tctx.types.items(.a)[ty] else self.tctx.types.items(.b)[ty];
    const output_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        if (on_err) self.tctx.types.items(.b)[hint_ty] else self.tctx.types.items(.a)[hint_ty]
    else
        typeck.TY_ERROR;
    const arg_hint = if (!flatten) output_hint else if (kept == typeck.TY_VOID or kept == typeck.TY_ERROR or (op == .and_then and output_hint == typeck.TY_ERROR))
        hint_ty
    else if (on_err)
        try self.tctx.internResult(self.gpa, kept, output_hint)
    else
        try self.tctx.internResult(self.gpa, output_hint, kept);

    // Eager operands may overwrite the receiver's backing place.
    const res_ptr = if (eager) (try self.emitSnapshot(ptr, ty)).val else ptr;
    const rhs = if (eager) try self.lowerExprWithHint(arg, arg_hint) else null;
    if (eager) try self.consumeLocal(arg, .move);
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const tag_v = try self.b.load64(res_ptr, 0);
    const selected = try self.b.cmp(if (on_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
    const apply_blk = try self.b.createBlock();
    const keep_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(selected, apply_blk, keep_blk);

    self.b.switchToBlock(apply_blk);
    try self.b.sealBlock(apply_blk);
    const mapped = rhs orelse blk: {
        const payload = if (input == typeck.TY_VOID) Val{ .kind = .void_val, .ty = typeck.TY_VOID } else try self.emitLoadTyped(res_ptr, 8, input);
        break :blk try invokeCombinatorCallable(self, arg, payload, arg_hint);
    };
    if (eager and self.mayNeedDrop(input)) try self.visitField(null, res_ptr, 8, input);
    if (flatten) {
        if (mapped.ty >= self.tctx.types.len or self.tctx.types.items(.tag)[mapped.ty] != .result_ty) return error.UnsupportedConstruct;
        const shared = if (on_err) self.tctx.types.items(.a)[mapped.ty] else self.tctx.types.items(.b)[mapped.ty];
        if (shared != kept and kept != typeck.TY_VOID and kept != typeck.TY_ERROR) return error.UnsupportedConstruct;
    }
    const out_res_ty = if (flatten) mapped.ty else try self.tctx.internResult(self.gpa, mapped.ty, kept);
    const layout = self.tctx.layoutOf(out_res_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        if (flatten) {
            try self.emitStoreTyped(out_slot, 0, mapped.ty, mapped);
        } else {
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (mapped.ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(keep_blk);
    try self.b.sealBlock(keep_blk);
    if (rhs) |unused| try self.dropValue(unused);
    try self.b.store64(out_slot, tag_v, 0);
    if (kept != typeck.TY_VOID and kept != typeck.TY_ERROR) {
        const value = try self.emitLoadTyped(res_ptr, 8, kept);
        try self.emitStoreTyped(out_slot, 8, kept, value);
    }
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
}
