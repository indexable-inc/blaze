const root = @import("../../lower.zig");
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const isRawPointer = root.isRawPointer;
const FnLowerer = root.FnLowerer;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

pub fn wildcardPointerMutability(a: *const parser.Ast, lex: *const lexer.LexResult, node: NodeIndex) ?bool {
    if (node == parser.null_node) return null;
    const ptr = a.nodes.get(node);
    if (ptr.tag != .ty_ptr or ptr.lhs == parser.null_node or a.nodes.items(.tag)[ptr.lhs] != .ty_infer) return null;
    return lex.tokens.items(.tag)[ptr.main_tok + 1] == .kw_mut;
}

pub fn inferPointerCast(self: *FnLowerer, source: TypeId, is_mut: bool) Allocator.Error!TypeId {
    // Preserve the entire unsized pointee, including slice and str metadata.
    const inner = if (isRawPointer(self.tctx, source))
        self.tctx.derefType(source)
    else
        try self.referencePointee(source) orelse return typeck.TY_ERROR;
    return self.tctx.internPtr(self.gpa, inner, is_mut);
}

pub fn lowerCast(self: *FnLowerer, expr_node: NodeIndex, ty_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    if (wildcardPointerMutability(self.ast(), self.lexed(), ty_node)) |is_mut| {
        const v = try self.lowerExpr(expr_node);
        if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
        const inferred = try self.inferPointerCast(v.ty, is_mut);
        const target = if (inferred != typeck.TY_ERROR)
            inferred
        else if (isRawPointer(self.tctx, hint_ty))
            try self.tctx.internPtr(self.gpa, self.tctx.derefType(hint_ty), is_mut)
        else
            try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.localSubst());
        return self.castValue(v, target);
    }
    const target_ty = if (self.ast().nodes.items(.tag)[ty_node] == .ty_infer and hint_ty != typeck.TY_ERROR)
        hint_ty
    else
        try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.localSubst());
    // An inferred slice element can come from the enclosing tuple or binding.
    // Supply it before lowering &[] so its dangling pointer has the right alignment.
    const target_tag = self.tctx.types.items(.tag)[target_ty];
    if ((target_tag == .ref_imm or target_tag == .ref_mut) and self.sliceElemHint(target_ty) == typeck.TY_ERROR and
        self.tctx.isFatSlice(hint_ty) and self.tctx.derefType(hint_ty) != typeck.TY_STR)
    {
        const hint_tag = if (hint_ty == typeck.TY_SLICE_U8) .ref_imm else self.tctx.types.items(.tag)[hint_ty];
        if (target_tag == hint_tag and self.arrayElemHint(hint_ty) != typeck.TY_ERROR)
            return self.castValue(try self.lowerExprWithHint(expr_node, hint_ty), hint_ty);
    }
    return self.castValue(try self.lowerExprWithHint(expr_node, target_ty), target_ty);
}

pub fn castValue(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
    if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.tctx.isFatDyn(target_ty)) return self.coercePair(v, target_ty);
    // Raw casts between slice-tailed pointers preserve the metadata word
    // verbatim, even when the nominal pointee or element stride changes.
    if (isRawPointer(self.tctx, target_ty) and
        (self.tctx.isFatSlice(target_ty) or self.tctx.isDstRef(target_ty)))
    {
        if (v.kind == .slice and (self.tctx.isFatSlice(v.ty) or self.tctx.isDstRef(v.ty)))
            return .{ .kind = .slice, .ty = target_ty, .val = v.val, .len = v.len };
        if (self.tctx.isDstRef(target_ty)) return error.UnsupportedConstruct;
    }
    // Unsizing an array reference retains the element count in the second word.
    if (self.tctx.isFatSlice(target_ty)) {
        var view = try self.coercePair(v, target_ty);
        if (view.kind != .slice) return error.UnsupportedConstruct;
        view.ty = target_ty;
        return view;
    }
    return self.convertPrimitive(v, target_ty);
}

// Normalize both limbs, then round once at the destination precision.
// Going through a rounded f64 first can change halfway cases for f32.
fn wideFloat(self: *FnLowerer, v: Val, target: TypeId) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const sign = if (self.tctx.isSigned(v.ty)) try b.cmp(.cmp_lt, v.len, zero) else zero;
    const mag = try self.select128(sign, try self.negate128(v), v);
    const small = try b.cmp(.cmp_eq, mag.len, zero);
    var hi = try b.select(.u64, small, mag.val, mag.len);
    var lo = try b.select(.u64, small, zero, mag.val);
    var exponent = try b.select(.u64, small, try b.constU64(1085), try b.constU64(1149));
    inline for (.{ 32, 16, 8, 4, 2, 1 }) |n| {
        const shift = try b.constU64(n);
        const carry = try b.lsr(lo, try b.constU64(64 - n));
        const move = try b.cmp(.cmp_ult, hi, try b.constU64(1 << (64 - n)));
        hi = try b.select(.u64, move, try b.bitOr(try b.shl(hi, shift), carry), hi);
        lo = try b.select(.u64, move, try b.shl(lo, shift), lo);
        exponent = try b.sub(exponent, try b.select(.u64, move, shift, zero));
    }
    const discard: u6 = if (target == typeck.TY_F32) 40 else 11;
    const kept = try b.lsr(hi, try b.constU64(discard));
    const guard = try b.lsr(hi, try b.constU64(discard - 1));
    const tail = try b.bitOr(lo, try b.bitAnd(hi, try b.constU64((@as(u64, 1) << (discard - 1)) - 1)));
    const up = try b.bitAnd(try b.bitAnd(guard, one), try b.bitOr(kept, try b.cmp(.cmp_ne, tail, zero)));
    // The leading significand bit supplies the last unit of the exponent.
    const rounded = try b.shl(try b.add(kept, up), try b.constU64(discard - 11));
    const magnitude = try b.add(try b.shl(exponent, try b.constU64(52)), rounded);
    const signed_bits = try b.bitOr(magnitude, try b.shl(sign, try b.constU64(63)));
    const bits = try b.select(.u64, try b.cmp(.cmp_ne, hi, zero), signed_bits, zero);
    return .{ .kind = .scalar, .ty = target, .val = if (target == typeck.TY_F32) try self.expandF32(try self.packF32(bits)) else bits };
}

pub fn convertPrimitive(self: *FnLowerer, source: Val, target_ty: TypeId) !Val {
    if (source.kind == .int128 and self.tctx.isFloat(target_ty)) return wideFloat(self, source, target_ty);
    var v = source;
    if (self.tctx.isInt(target_ty) and v.ty < self.tctx.types.len) {
        const tags = self.tctx.types.items(.tag);
        const by_ref = tags[v.ty] == .ref_imm or tags[v.ty] == .ref_mut;
        const ty = if (by_ref) self.tctx.derefType(v.ty) else v.ty;
        if (ty < tags.len and tags[ty] == .enum_ty) {
            // Unit enums can be narrower than the tag stored in a payload enum.
            if (by_ref or v.kind == .agg_ptr) v = try self.emitLoadTyped(v.val, 0, ty);
            if (v.kind == .agg_ptr)
                v = .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(v.val, 0) };
        }
    }
    const raw = try self.toScalar(v);
    const sv = try self.signExtendFromType(raw, v.ty);
    if (self.tctx.isFloat(target_ty)) {
        const fv = if (self.tctx.isFloat(v.ty)) sv else if (self.tctx.isSigned(v.ty)) try self.b.i64ToF64(sv) else try self.b.u64ToF64(sv);
        const rounded = if (target_ty == typeck.TY_F32) try self.expandF32(try self.packF32(fv)) else fv;
        return .{ .kind = .scalar, .ty = target_ty, .val = rounded };
    }
    if (self.tctx.isFloat(v.ty)) {
        const iv = if (self.tctx.isSigned(target_ty)) try self.b.f64ToI64(sv) else try self.b.f64ToU64(sv);
        return .{ .kind = .scalar, .ty = target_ty, .val = iv };
    }
    if (self.tctx.isInt128(target_ty)) {
        var normalized = v;
        normalized.val = sv;
        return self.widen(normalized, target_ty);
    }
    const result = if (target_ty == typeck.TY_BOOL)
        try self.b.cmp(.cmp_ne, sv, try self.b.constU64(0))
    else if (self.tctx.isSigned(target_ty))
        try self.signExtendFromType(sv, target_ty)
    else
        try self.maskToWidth(sv, target_ty);
    return .{ .kind = .scalar, .ty = target_ty, .val = result };
}

pub fn tryFromInteger(self: *FnLowerer, v: Val, target_ty: TypeId) !Val {
    // A conversion fits iff extending both values to 128 bits preserves
    // every bit and a signed/unsigned change preserves the sign.
    const source_bits = try self.convertPrimitive(v, typeck.TY_U128);
    const converted = try self.convertPrimitive(v, target_ty);
    const dst = try self.widen(converted, typeck.TY_U128);
    const lo_diff = try self.b.bitXor(source_bits.val, dst.val);
    const hi_diff = try self.b.bitXor(source_bits.len, dst.len);
    var diff = try self.b.bitOr(lo_diff, hi_diff);
    if (self.tctx.isSigned(v.ty) != self.tctx.isSigned(target_ty)) {
        diff = try self.b.bitOr(diff, try self.b.lsr(source_bits.len, try self.b.constU64(63)));
    }
    const failed = try self.b.cmp(.cmp_ne, diff, try self.b.constU64(0));
    const result_ty = try self.tctx.internResult(self.gpa, target_ty, typeck.TY_I64);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, failed, 0);
    try self.b.store64(slot, try self.b.select(.u64, failed, try self.b.constU64(1), dst.val), 8);
    if (self.tctx.isInt128(target_ty)) try self.b.store64(slot, dst.len, 16);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}
