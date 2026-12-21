const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const pairLocal = root.pairLocal;
const FnLowerer = root.FnLowerer;
const integerOperand = @import("binary.zig").integerOperand;
const wrappingRhsHint = @import("binary.zig").wrappingRhsHint;

// coercePair derives metadata for supported conversions, but can also
// return an unchanged operand. Validate both halves before committing either.
pub fn requireAssignmentPair(expected: root.ValKind, value: Val) error{UnsupportedConstruct}!void {
    if (value.kind != expected or value.val == NONE or value.len == NONE)
        return error.UnsupportedConstruct;
}

pub fn lowerAssign(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];
    return self.assignPlace(op_tag, lhs_node, .{ .expr = rhs_node });
}

pub const AssignSource = union(enum) {
    expr: NodeIndex,
    value: Val,

    pub fn resolve(source: AssignSource, fl: *FnLowerer, hint: TypeId) anyerror!Val {
        return switch (source) {
            .expr => |node| fl.lowerExprWithHint(node, hint),
            .value => |v| v,
        };
    }
};

pub fn tryAppendText(self: *FnLowerer, ptr: ValueId, ty: TypeId, rhs: Val) !?TypeId {
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag != .string_ty and tag != .cow_ty) return null;
    // Cow's AddAssign<&str> fixes its target to str, including when a
    // generic container supplied a conflicting element hint.
    const text_ty = if (tag == .cow_ty) blk: {
        if (self.tctx.types.items(.a)[ty] != typeck.TY_STR and self.tctx.derefAll(rhs.ty) != typeck.TY_STR)
            return error.UnsupportedConstruct;
        break :blk try self.tctx.internCow(self.gpa, typeck.TY_STR);
    } else ty;
    const target = Val{ .kind = .agg_ptr, .ty = text_ty, .val = ptr };
    const string = if (tag == .cow_ty) try self.cowOwned(target, text_ty, true) else target;
    try self.extendVec(string, rhs);
    return text_ty;
}

fn lowerStructAssign(self: *FnLowerer, op: lexer.TokenTag, ptr: ValueId, ty: TypeId, source: AssignSource) anyerror!Val {
    // The trait's Rhs can be a scalar even when Self is an aggregate.
    const rhs_val = try source.resolve(self, typeck.TY_ERROR);
    if (self.recovering and rhs_val.ty == typeck.TY_ERROR) return self.poisonVal();
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    const method = try self.ws.interner.intern(self.gpa, switch (op) {
        .plus_eq => "add_assign",
        .minus_eq => "sub_assign",
        .star_eq => "mul_assign",
        .slash_eq => "div_assign",
        .percent_eq => "rem_assign",
        .amp_eq => "bitand_assign",
        .pipe_eq => "bitor_assign",
        .caret_eq => "bitxor_assign",
        .shl_eq => "shl_assign",
        .shr_eq => "shr_assign",
        else => return error.UnsupportedConstruct,
    });
    const rhs_tag = self.tctx.types.items(.tag)[rhs_val.ty];
    const rhs_is_ref = rhs_tag == .ref_imm or rhs_tag == .ref_mut;
    var selected: ?ItemId = null;
    const owner_item = FnLowerer.receiverItem(self.tctx, ty);
    if (owner_item != NONE) {
        if (self.res.item_trait_methods.get(.{ .owner = owner_item, .name = method })) |head| {
            var cur: ?ItemId = head;
            while (cur) |cand| : (cur = self.res.next_method.get(cand)) {
                const c_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[cand]];
                const c_params = c_ast.fnInfo(self.res.items.items(.ast_node)[cand]).params;
                if (c_params.len < 2) continue;
                const p_ty_node = c_ast.nodes.items(.rhs)[c_params[1]];
                const p_is_ref = p_ty_node != parser.null_node and c_ast.nodes.items(.tag)[p_ty_node] == .ty_ref;
                if (p_is_ref == rhs_is_ref) {
                    selected = cand;
                    break;
                }
            }
        }
    }
    const item = selected orelse self.lookupReceiverMethod(ty, owner, method) orelse return error.UnsupportedConstruct;
    const target = Val{ .kind = .agg_ptr, .ty = ty, .val = ptr };
    const callee_id = try root.ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    return self.emitPreEvaluatedCall(callee_id, target, &.{rhs_val});
}

pub fn assignPlace(self: *FnLowerer, op_tag: lexer.TokenTag, lhs_node: NodeIndex, source: AssignSource) anyerror!Val {
    const a = self.ast();
    const ltag = a.nodes.items(.tag)[lhs_node];
    if (ltag == .expr_paren) return self.assignPlace(op_tag, a.nodes.items(.lhs)[lhs_node], source);
    if (ltag == .expr_tuple) {
        if (op_tag != .eq) return error.UnsupportedConstruct;
        const targets = a.extra_data.items[a.nodes.items(.lhs)[lhs_node]..a.nodes.items(.rhs)[lhs_node]];
        const tuple = try source.resolve(self, typeck.TY_ERROR);
        if (self.recovering and tuple.ty == typeck.TY_ERROR) return self.poisonVal();
        if (self.isTerminated() or (targets.len == 0 and tuple.ty == typeck.TY_VOID))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (tuple.kind != .agg_ptr or self.tctx.types.items(.tag)[tuple.ty] != .tuple or
            self.tctx.types.items(.b)[tuple.ty] != targets.len) return error.UnsupportedConstruct;

        // Tuple literals already own a fresh slot. Snapshot borrowed storage
        // once at the root so earlier writes cannot change later fields.
        var slot = tuple.val;
        if (source == .expr and a.nodes.items(.tag)[source.expr] != .expr_tuple) {
            const layout = self.tctx.layoutOf(tuple.ty);
            slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitCopyBytes(slot, tuple.val, layout.size);
            try self.consumeLocal(source.expr, .move);
        }
        for (targets, 0..) |target, i| {
            const field = self.tupleField(tuple.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            const value = try self.emitLoadTyped(slot, field.offset, field.ty);
            _ = try self.assignPlace(.eq, target, .{ .value = value });
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // Case 1: Local variable assignment (`x = ...`, `x += ...`).
    if (ltag == .expr_path) {
        const segs = self.collectPathSegments(a.nodes.items(.lhs)[lhs_node], a.nodes.items(.rhs)[lhs_node]);
        if (segs.len == 1) {
            const name = self.tokSlice(segs.toks[0]);
            if (op_tag == .eq and std.mem.eql(u8, name, "_")) {
                _ = try source.resolve(self, typeck.TY_ERROR);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const sym = try self.ws.interner.intern(self.gpa, name);
            const loc_idx: ?usize = blk: {
                var li = self.locals.items.len;
                while (li > 0) {
                    li -= 1;
                    if (self.locals.items[li].name == sym) break :blk li;
                }
                break :blk null;
            };
            if (loc_idx) |li| {
                var loc = self.locals.items[li];
                // Plain assignment establishes an unannotated local's type.
                // Only compound operators need a valid previous value.
                if (self.recovering and loc.ty == typeck.TY_ERROR and op_tag != .eq) return self.poisonVal();
                if (op_tag != .eq) {
                    if (self.tctx.wrappingInner(loc.ty)) |inner|
                        return self.assignWrapping(op_tag, loc.slot_a, inner, try source.resolve(self, wrappingRhsHint(op_tag, loc.ty)));
                    if (loc.kind == .agg_slot and self.tctx.types.items(.tag)[loc.ty] == .struct_ty)
                        return lowerStructAssign(self, op_tag, loc.slot_a, loc.ty, source);
                }
                const operand = try source.resolve(self, loc.ty);
                // A diverging RHS has no value to commit to the local.
                if (self.isTerminated()) return operand;
                const rhs = if (op_tag != .eq and self.tctx.isInt(loc.ty)) try integerOperand(self, operand) else operand;
                if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
                if (op_tag == .eq and loc.ty == typeck.TY_ERROR and rhs.ty != typeck.TY_ERROR and rhs.kind != .void_val) {
                    const needs_slot = self.slot_locals.contains(sym) or self.tctx.types.items(.tag)[rhs.ty] == .box_ty;
                    loc.ty = rhs.ty;
                    switch (rhs.kind) {
                        .agg_ptr => {
                            const layout = self.tctx.layoutOf(rhs.ty);
                            loc.kind = .agg_slot;
                            loc.slot_a = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
                        },
                        .slice, .dyn_obj, .int128 => {
                            loc.kind = pairLocal(self.tctx, rhs.ty, needs_slot);
                            if (needs_slot) {
                                loc.slot_a = try self.emitEntryAlloca(16, 8);
                            } else {
                                loc.slot_a = self.allocVarId();
                                loc.slot_b = self.allocVarId();
                            }
                        },
                        // A loop header can already read this variable or slot.
                        // Refining a scalar's type must preserve that storage.
                        .scalar => if (needs_slot and loc.kind != .scalar_slot) {
                            loc.kind = .scalar_slot;
                            loc.slot_a = try self.emitEntryAlloca(8, 8);
                        },
                        .void_val => {},
                    }
                    self.locals.items[li] = loc;
                }
                if (op_tag == .eq and loc.kind == .agg_slot and rhs.kind == .agg_ptr and self.tctx.types.items(.tag)[loc.ty] == .option_ty) {
                    try self.refineAggregate(loc.slot_a, &loc.ty, rhs.ty);
                    self.locals.items[li].ty = loc.ty;
                }
                if (op_tag == .plus_eq and loc.kind == .agg_slot) {
                    if (try self.tryAppendText(loc.slot_a, loc.ty, rhs)) |text_ty| {
                        self.locals.items[li].ty = text_ty;
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    }
                }
                if (op_tag == .eq and loc.kind == .agg_slot and
                    self.tctx.types.items(.tag)[loc.ty] == .vec_ty and self.refinesVecElem(loc.ty, rhs.ty))
                    _ = try self.inferVecReceiver(lhs_node, try self.readLocal(loc), self.bufferElem(rhs.ty));
                const rv = if (op_tag != .eq and self.tctx.isInt128(loc.ty))
                    try self.wideBinary(op_tag, try self.readLocal(loc), rhs)
                else
                    try self.coercePair(rhs, loc.ty);
                switch (loc.kind) {
                    .scalar_var => {
                        const new_val = if (op_tag == .eq)
                            try self.toScalar(rv)
                        else blk: {
                            const old_v = try self.b.readVar(loc.slot_a, self.b.current_block);
                            break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                        };
                        try self.b.writeVar(loc.slot_a, self.b.current_block, new_val);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .scalar_slot => {
                        const new_val = if (op_tag == .eq)
                            try self.toScalar(rv)
                        else blk: {
                            const old_v = try self.b.load64(loc.slot_a, 0);
                            break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                        };
                        try self.b.store64(loc.slot_a, new_val, 0);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .slice_var, .dyn_var, .int128_var => {
                        try requireAssignmentPair(root.pairKind(self.tctx, loc.ty), rv);
                        try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                        try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .slice_slot, .dyn_slot, .int128_slot => {
                        try requireAssignmentPair(root.pairKind(self.tctx, loc.ty), rv);
                        try self.b.store64(loc.slot_a, rv.val, 0);
                        try self.b.store64(loc.slot_a, rv.len, 8);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .agg_slot => {
                        if (op_tag == .eq and !self.isTerminated()) {
                            if (source == .expr) try self.consumeLocal(source.expr, .move);
                            for (self.held_locks.items, 0..) |held, index| {
                                if (held.binding != li or held.drop_ty == typeck.TY_VOID) continue;
                                try self.releaseGuard(index);
                                try self.b.store64(held.delta, try self.b.constU64(1), 0);
                            }
                        }
                        try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                }
            }
        }
    }

    // Case 2: Memory lvalue (`self.start = ...`, `(self.0).0[i] |= ...`, `arr[i] = ...`, `*p = ...`).
    if (try self.lowerPlaceAddr(lhs_node, .mutable)) |lv| {
        if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (op_tag != .eq) {
            if (self.tctx.wrappingInner(lv.ty)) |inner|
                return self.assignWrapping(op_tag, lv.ptr, inner, try source.resolve(self, wrappingRhsHint(op_tag, lv.ty)));
            if (self.tctx.types.items(.tag)[lv.ty] == .struct_ty)
                return lowerStructAssign(self, op_tag, lv.ptr, lv.ty, source);
        }
        const operand = try source.resolve(self, lv.ty);
        const rv = if (op_tag != .eq and self.tctx.isInt(lv.ty)) try integerOperand(self, operand) else operand;
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (op_tag == .plus_eq) {
            if (try self.tryAppendText(lv.ptr, lv.ty, rv) != null) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (op_tag == .eq) {
            try self.emitStoreTyped(lv.ptr, 0, lv.ty, rv);
            if (source == .expr) try self.consumeLocal(source.expr, .move);
        } else {
            const old_val = try self.emitLoadTyped(lv.ptr, 0, lv.ty);
            if (self.tctx.isInt128(lv.ty)) {
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, try self.wideBinary(op_tag, old_val, rv));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const updated = try self.applyCompoundOp(op_tag, lv.ty, try self.toScalar(old_val), try self.toScalar(rv));
            try self.emitStoreTyped(lv.ptr, 0, lv.ty, .{ .kind = .scalar, .ty = lv.ty, .val = updated });
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    if (ltag == .expr_path) {
        const sym = try self.localPathSym(lhs_node);
        if (sym != .empty and self.lookupScopedConst(sym) == null) {
            self.noteError("UnknownVariable", self.ws.interner.get(sym), lhs_node, "unresolved assignment target");
            return error.UnknownVariable;
        }
    }
    return error.UnsupportedConstruct;
}

pub fn applyCompoundOp(self: *FnLowerer, op_tag: lexer.TokenTag, ty: TypeId, old_v: ValueId, rhs_v: ValueId) !ValueId {
    if (self.tctx.isFloat(ty)) {
        return switch (op_tag) {
            .plus_eq => self.b.fadd(old_v, rhs_v),
            .minus_eq => self.b.fsub(old_v, rhs_v),
            .star_eq => self.b.fmul(old_v, rhs_v),
            .slash_eq => self.b.fdiv(old_v, rhs_v),
            else => rhs_v,
        };
    }
    return (try self.integerBinary(op_tag, ty, old_v, rhs_v)).val;
}
