const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const LvalueAddr = @import("places.zig").LvalueAddr;

pub fn lowerUnary(self: *FnLowerer, op_tok: u32, rhs_node: NodeIndex, is_mut_flag: u32, hint_ty: TypeId) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];
    switch (op_tag) {
        .minus => {
            var v = try self.lowerExprWithHint(rhs_node, hint_ty);
            const target = self.tctx.derefType(v.ty);
            if (self.tctx.types.items(.tag)[v.ty] == .ref_imm and (self.tctx.isInt(target) or self.tctx.isFloat(target)))
                v = try self.emitLoadTyped(v.val, 0, target);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (self.tctx.wrappingInner(v.ty)) |inner| {
                if (!self.tctx.isInt(inner)) return error.UnsupportedConstruct;
                const x = try self.emitLoadTyped(v.val, 0, inner);
                const result: Val = if (x.kind == .int128)
                    try self.negate128(x)
                else
                    .{ .kind = .scalar, .ty = inner, .val = try self.b.sub(try self.b.constU64(0), x.val) };
                return self.wrappingValue(v.ty, result);
            }
            if (v.kind == .int128) return self.negate128(v);
            if (self.tctx.isFloat(v.ty)) return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.fneg(v.val) };
            const z = try self.b.constU64(0);
            return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.sub(z, try self.toScalar(v)) };
        },
        .bang => {
            var v = try self.lowerExprWithHint(rhs_node, hint_ty);
            const target = self.tctx.derefType(v.ty);
            if (self.tctx.types.items(.tag)[v.ty] == .ref_imm and (self.tctx.isInt(target) or target == typeck.TY_BOOL))
                v = try self.emitLoadTyped(v.val, 0, target);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (self.tctx.wrappingInner(v.ty)) |inner| {
                if (!self.tctx.isInt(inner)) return error.UnsupportedConstruct;
                const x = try self.emitLoadTyped(v.val, 0, inner);
                const result: Val = if (x.kind == .int128)
                    try self.wideBinary(.caret, x, try self.const128(inner, std.math.maxInt(u128)))
                else
                    .{ .kind = .scalar, .ty = inner, .val = try self.b.bitXor(x.val, try self.b.constU64(std.math.maxInt(u64))) };
                return self.wrappingValue(v.ty, result);
            }
            if (v.kind == .int128) return self.wideBinary(.caret, v, try self.const128(v.ty, std.math.maxInt(u128)));
            const s = try self.toScalar(v);
            if (v.ty == typeck.TY_BOOL) {
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, s, z) };
            }
            const all_ones = try self.b.constU64(std.math.maxInt(u64));
            const inv = try self.maskToWidth(try self.b.bitXor(s, all_ones), v.ty);
            return .{ .kind = .scalar, .ty = v.ty, .val = inv };
        },
        .amp, .amp_amp => {
            const is_mut = is_mut_flag == 1;
            const rtag = self.ast().nodes.items(.tag)[rhs_node];
            if (rtag == .expr_struct_lit and self.tctx.isDstRef(hint_ty)) {
                if (is_mut != (self.tctx.types.items(.tag)[hint_ty] == .ref_mut)) return error.UnsupportedConstruct;
                const a = self.ast();
                return self.lowerStructLit(a.nodes.items(.main_tok)[rhs_node], a.nodes.items(.lhs)[rhs_node], a.nodes.items(.rhs)[rhs_node], hint_ty);
            }

            // `&s[a..b]` or `&s[match_val]` (`Index<Match>` for `[u8]` / `str` / `Vec<u8>`)!
            if (rtag == .expr_index) {
                const base_node = self.ast().nodes.items(.lhs)[rhs_node];
                const idx_node = self.ast().nodes.items(.rhs)[rhs_node];
                if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) {
                    const base_hint: TypeId = if (self.tctx.sliceElemType(hint_ty)) |elem|
                        try self.tctx.internSlice(self.gpa, elem)
                    else
                        typeck.TY_ERROR;
                    var view = try self.lowerSliceRangeWithHint(base_node, idx_node, base_hint, is_mut);
                    if (self.recovering and view.ty == typeck.TY_ERROR) return self.poisonVal();
                    if (is_mut) view.ty = try self.mutableSliceRef(view.ty);
                    return view;
                }
                return self.lowerIndexReference(base_node, idx_node, is_mut);
            }

            if (rtag == .expr_array and self.isEmptyArrayInit(rhs_node)) {
                const array = try self.lowerExprWithHint(rhs_node, hint_ty);
                if (self.recovering and array.ty == typeck.TY_ERROR) return self.poisonVal();
                return self.coercePair(try self.referenceValue(array, is_mut), hint_ty);
            }

            // Promote the array itself, never the address of an entry alloca.
            if (!is_mut and rtag == .expr_array) {
                const ast = self.ast();
                const elems = ast.extra_data.items[ast.nodes.items(.lhs)[rhs_node]..ast.nodes.items(.rhs)[rhs_node]];
                const inner = self.tctx.derefType(hint_ty);
                const elem = self.tctx.sliceElemType(hint_ty) orelse if (inner < self.tctx.types.len and self.tctx.types.items(.tag)[inner] == .array)
                    self.tctx.types.items(.a)[inner]
                else
                    (try @import("arrays.zig").inferredArrayElem(self, elems)) orelse typeck.TY_U8;
                if (try self.tryPromoteArray(rhs_node, elem)) |promoted|
                    return self.coercePair(promoted, hint_ty);
                if (elem != typeck.TY_U8 and self.tctx.sliceElemType(hint_ty) != null)
                    return self.coerceToByteSlice(try self.lowerExprWithHint(rhs_node, hint_ty));
            }

            const place: ?LvalueAddr = blk: {
                const a = self.ast();
                var target = rhs_node;
                while (a.nodes.items(.tag)[target] == .expr_paren) target = a.nodes.items(.lhs)[target];
                if (a.nodes.items(.tag)[target] == .expr_unary and
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[target]] == .star)
                {
                    const operand = try self.lowerExpr(a.nodes.items(.lhs)[target]);
                    if (self.recovering and operand.ty == typeck.TY_ERROR) return self.poisonVal();
                    if (is_mut and self.tctx.types.items(.tag)[operand.ty] == .box_ty and self.tctx.types.items(.b)[operand.ty] == 1) return error.UnsupportedConstruct;
                    // Keep the returned reference intact, including slice or dyn metadata.
                    if (try self.overloadedDeref(operand, is_mut)) |projected| return projected;
                    if (!is_mut and operand.kind == .agg_ptr and operand.ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[operand.ty] == .cow_ty)
                    {
                        var view = try self.coerceToByteSlice(operand);
                        if (self.tctx.types.items(.a)[operand.ty] == typeck.TY_STR)
                            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                        return view;
                    }
                    if (operand.kind == .agg_ptr and operand.ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[operand.ty] == .vec_ty)
                    {
                        if (try self.borrowBuffer(operand.ty, operand.val, hint_ty, is_mut)) |view| return view;
                    }
                    break :blk try self.derefPlace(operand);
                }
                break :blk try self.lowerPlaceAddr(target, if (is_mut) .mutable else .shared);
            };
            if (place) |lv| {
                if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
                if (lv.tail_len != null) return self.borrowUnsizedPlace(lv, is_mut);
                // Dereferencing String produces str even without an expected type
                // (e.g. iter().map(|s| &**s)). An ordinary &*s on &String
                // still borrows the String descriptor.
                if (!is_mut and lv.deref_string)
                    return self.coercePair(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr }, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
                if (!is_mut and lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .string_ty and
                    self.tctx.derefType(hint_ty) == typeck.TY_STR)
                    return self.coercePair(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr }, hint_ty);
                if (lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .cow_ty and
                    (self.tctx.sliceElemType(hint_ty) != null or (rtag == .expr_unary and
                        self.lexed().tokens.items(.tag)[self.ast().nodes.items(.main_tok)[rhs_node]] == .star)))
                {
                    return self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr });
                }
                if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .ref_mut and
                    self.tctx.types.items(.tag)[hint_ty] == (if (is_mut) typeck.TypeTag.ref_mut else typeck.TypeTag.ref_imm) and
                    self.tctx.derefType(lv.ty) == self.tctx.derefType(hint_ty))
                    return self.emitLoadTyped(lv.ptr, 0, hint_ty);
                if (try self.borrowBuffer(lv.ty, lv.ptr, hint_ty, is_mut)) |view| return view;
                const ref_ty = try self.tctx.internRef(self.gpa, lv.ty, is_mut);
                if (self.tctx.isFatDyn(ref_ty) or self.tctx.isFatSlice(ref_ty)) return self.emitLoadTyped(lv.ptr, 0, ref_ty);
                return .{ .kind = .scalar, .ty = ref_ty, .val = lv.ptr };
            }
            // Apply slice coercion after a local closure call produces its owned result.
            const is_closure_call = rtag == .expr_call and blk: {
                const callee = self.ast().nodes.items(.lhs)[rhs_node];
                const sym = try self.localPathSym(callee);
                if (sym == .empty) break :blk false;
                const loc = self.lookupLocal(sym) orelse break :blk false;
                const cty = self.tctx.derefAll(loc.ty);
                break :blk cty < self.tctx.types.len and self.tctx.types.items(.tag)[cty] == .closure_ty;
            };
            const inner_hint: TypeId = if (is_closure_call and
                (self.tctx.sliceElemType(hint_ty) != null or self.tctx.derefType(hint_ty) == typeck.TY_STR))
                typeck.TY_ERROR
            else if (self.tctx.sliceElemType(hint_ty)) |elem|
                try self.tctx.internSlice(self.gpa, elem)
            else if (hint_ty != typeck.TY_ERROR)
                self.tctx.derefType(hint_ty)
            else
                typeck.TY_ERROR;
            const v = try self.lowerExprWithHint(rhs_node, inner_hint);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (v.lazy_payload_ref) {
                if (is_mut) return error.UnsupportedConstruct;
                return self.coercePair(v, hint_ty);
            }
            if (v.kind == .slice and self.tctx.types.items(.tag)[v.ty] != .box_ty) {
                // Borrow the descriptor itself for a reference to a slice reference.
                if (self.tctx.derefType(hint_ty) == v.ty and hint_ty != v.ty)
                    return self.referenceValue(v, is_mut);
                return v;
            }
            if (v.kind == .agg_ptr) {
                if (!is_mut and self.tctx.types.items(.tag)[v.ty] == .string_ty and self.tctx.derefType(hint_ty) == typeck.TY_STR)
                    return self.coercePair(v, hint_ty);
                if (try self.borrowBuffer(v.ty, v.val, hint_ty, is_mut)) |view| return view;
            }
            // Promote borrowed aggregates in static initializers so references outlive the init frame.
            if (self.active_const) |frame| {
                if (self.res.items.items(.kind)[frame.item] == .static_def and v.kind == .agg_ptr) {
                    const size = self.tctx.layoutOf(v.ty).size;
                    const data = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(@max(size, 1))});
                    if (size != 0) try self.emitCopyBytes(data, v.val, size);
                    const promoted = Val{ .kind = .agg_ptr, .ty = v.ty, .val = data };
                    if (self.tctx.isFatDyn(hint_ty)) return self.coercePair(promoted, hint_ty);
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, v.ty, is_mut), .val = data };
                }
            }
            return self.referenceValue(v, is_mut);
        },
        .star => {
            const byte_array = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array and
                self.tctx.types.items(.a)[hint_ty] == typeck.TY_U8;
            const inner_hint: TypeId = if (byte_array)
                try self.tctx.internRef(self.gpa, hint_ty, false)
            else if (self.tctx.sliceElemType(hint_ty)) |elem|
                try self.tctx.internSlice(self.gpa, elem)
            else if (hint_ty != typeck.TY_ERROR)
                self.tctx.derefType(hint_ty)
            else
                typeck.TY_ERROR;
            const operand = try self.lowerExprWithHint(rhs_node, inner_hint);
            if (self.recovering and operand.ty == typeck.TY_ERROR) return self.poisonVal();
            const v = try self.overloadedDeref(operand, false) orelse operand;
            if (v.kind == .slice and v.ty != operand.ty) return v;
            if (byte_array and v.kind == .slice and self.tctx.sliceElemType(v.ty) == typeck.TY_U8 and
                self.tctx.derefType(v.ty) != typeck.TY_STR)
            {
                const n = try self.b.constU64(self.tctx.types.items(.b)[hint_ty]);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, v.len, n));
                return self.emitSnapshot(v.val, hint_ty);
            }
            if (v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .cow_ty) {
                var view = try self.coerceToByteSlice(v);
                if (self.tctx.types.items(.a)[v.ty] == typeck.TY_STR) view.ty = typeck.TY_STR;
                return view;
            }
            const inner_ty = self.tctx.derefType(v.ty);
            if (inner_ty < self.tctx.types.len and self.tctx.types.items(.tag)[inner_ty] == .array and
                ((v.kind == .scalar and inner_ty != v.ty) or (v.kind == .agg_ptr and inner_ty == v.ty)))
            {
                if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .slice and
                    self.tctx.types.items(.a)[hint_ty] == self.tctx.types.items(.a)[inner_ty])
                {
                    return .{ .kind = .slice, .ty = hint_ty, .val = v.val, .len = try self.b.constU64(self.tctx.types.items(.b)[inner_ty]) };
                }
                if (byte_array and inner_ty != hint_ty) return error.InvalidLiteral;
                return self.emitSnapshot(v.val, inner_ty);
            }
            if (v.kind == .dyn_obj and self.tctx.types.items(.tag)[inner_ty] == .dyn_callable) return v;
            if (v.kind == .dyn_obj) return self.coerceToDynTrait(v, inner_ty);
            if (v.kind == .slice) return .{ .kind = .slice, .ty = inner_ty, .val = v.val, .len = v.len };
            return self.emitLoadTyped(try self.toScalar(v), 0, inner_ty);
        },
        else => return self.lowerExpr(rhs_node),
    }
}

pub fn lowerBorrowDeref(self: *FnLowerer, input: Val, hint_ty: TypeId) !Val {
    var cur = input;
    while (cur.ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[cur.ty];
        if (tag != .ref_imm and tag != .ref_mut) break;
        const inner = self.tctx.resolveType(self.tctx.types.items(.a)[cur.ty]);
        if (hint_ty != typeck.TY_ERROR and self.tctx.resolveType(hint_ty) == cur.ty) break;
        if (inner >= self.tctx.types.len) break;
        switch (self.tctx.types.items(.tag)[inner]) {
            .ref_imm, .ref_mut => cur = try self.emitLoadTyped(try self.toScalar(cur), 0, inner),
            .box_ty => {
                const box_inner = self.tctx.resolveType(self.tctx.types.items(.a)[inner]);
                if (box_inner >= self.tctx.types.len or self.tctx.types.items(.tag)[box_inner] == .cell_ty) break;
                var loaded = try self.emitLoadTyped(try self.toScalar(cur), 0, inner);
                loaded.ty = try self.tctx.internRef(self.gpa, box_inner, false);
                cur = loaded;
            },
            else => break,
        }
    }
    return cur;
}
