const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const intLiteralSuffix = root.intLiteralSuffix;

// Keep non-slices (null) distinct from slices whose element must be inferred.
pub fn sliceElemHint(self: *FnLowerer, ty: TypeId) ?TypeId {
    const elem = self.tctx.resolveType(self.tctx.sliceElemType(ty) orelse return null);
    return if (self.tctx.types.items(.tag)[elem] == .type_var) typeck.TY_ERROR else elem;
}

pub fn arrayElemHint(self: *FnLowerer, ty: TypeId) TypeId {
    if (ty == typeck.TY_SLICE_U8) return typeck.TY_U8;
    const base = self.tctx.derefAll(ty);
    const elem = if (base < self.tctx.types.len and
        (self.tctx.types.items(.tag)[base] == .array or self.tctx.types.items(.tag)[base] == .vec_ty))
        self.tctx.resolveType(self.tctx.types.items(.a)[base])
    else
        self.sliceElemHint(base) orelse return typeck.TY_ERROR;
    return switch (self.tctx.types.items(.tag)[elem]) {
        .type_var, .generic_param => typeck.TY_ERROR,
        else => elem,
    };
}

pub fn lowerArrayLit(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
    const elems = self.ast().extra_data.items[span_s..span_e];
    var elem_ty = self.arrayElemHint(hint_ty);
    if (elems.len == 0) {
        const array = try self.tctx.internArray(self.gpa, elem_ty, 0);
        const alignment = if (elem_ty == typeck.TY_ERROR) 1 else self.tctx.layoutOf(elem_ty).@"align";
        return .{ .kind = .agg_ptr, .ty = array, .val = try self.b.constU64(alignment) };
    }
    var has_hint = elem_ty != typeck.TY_ERROR;
    if (!has_hint) elem_ty = typeck.TY_U64;
    if (!has_hint and elems.len > 1) {
        const a = self.ast();
        const ntags = a.nodes.items(.tag);
        const nlhss = a.nodes.items(.lhs);
        const nrhss = a.nodes.items(.rhs);
        const nmains = a.nodes.items(.main_tok);
        for (elems) |en| {
            if (ntags[en] == .expr_path and nrhss[en] == nlhss[en] + 1) {
                if (self.ws.interner.lookup(self.tokSlice(nlhss[en]))) |sym| {
                    if (self.lookupLocal(sym)) |loc| {
                        if (loc.ty != typeck.TY_ERROR) {
                            elem_ty = loc.ty;
                            has_hint = true;
                            break;
                        }
                    } else if (self.subst.lookupConst(sym) == null) {
                        const item = self.lookupScopedConst(sym) orelse continue;
                        const row = self.res.items.get(item);
                        if (row.kind != .const_def) continue;
                        const annotation = self.ws.files.items(.ast)[row.file_id].nodes.items(.lhs)[row.ast_node];
                        const ty = try self.resolveTypeNodeIn(row, annotation);
                        if (!self.tctx.isInt(ty)) continue;
                        elem_ty = ty;
                        has_hint = true;
                        break;
                    }
                }
            } else if (ntags[en] == .expr_literal) {
                const lt = self.lexed().tokens.items(.tag)[nmains[en]];
                if (lt == .byte_lit) {
                    elem_ty = typeck.TY_U8;
                    has_hint = true;
                    break;
                } else if (lt == .int_lit) {
                    // An unsuffixed literal can take its type from a later element.
                    if (intLiteralSuffix(self.tokSlice(nmains[en]))) |it| {
                        elem_ty = it;
                        has_hint = true;
                        break;
                    }
                }
            }
        }
    }
    var lowered_vals: std.ArrayListUnmanaged(Val) = .empty;
    defer lowered_vals.deinit(self.gpa);
    try lowered_vals.ensureTotalCapacity(self.gpa, elems.len);
    // A leading None carries no payload type. Defer these pure constructors
    // until a later element determines both the payload and the array stride.
    var deferred: usize = 0;
    if (!has_hint) {
        const a = self.ast();
        for (elems[0 .. elems.len - 1]) |en| {
            if (a.nodes.items(.tag)[en] != .expr_path) break;
            const start = a.nodes.items(.lhs)[en];
            if (a.nodes.items(.rhs)[en] != start + 1 or !std.mem.eql(u8, self.tokSlice(start), "None")) break;
            deferred += 1;
        }
    }
    for (elems[deferred..], 0..) |en, i| {
        const v = try self.lowerExprWithHint(en, if (has_hint) elem_ty else typeck.TY_ERROR);
        // A loop pattern may constrain only some fields. Use the first
        // completed tuple for the stride and for subsequent elements.
        const partial_tuple = i == 0 and has_hint and elem_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[elem_ty] == .tuple and blk: {
            const start = self.tctx.types.items(.a)[elem_ty];
            const count = self.tctx.types.items(.b)[elem_ty];
            break :blk std.mem.indexOfScalar(TypeId, self.tctx.extra_types.items[start..][0..count], typeck.TY_ERROR) != null;
        };
        // A loop-body inference hint cannot change an existing struct's layout.
        const concrete_struct = v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .struct_ty and
            self.ast().nodes.items(.tag)[en] == .expr_path;
        if (i == 0 and (!has_hint or partial_tuple or concrete_struct) and v.ty != typeck.TY_ERROR) {
            elem_ty = v.ty;
            has_hint = true;
        }
        if (i == 0) {
            for (elems[0..deferred]) |none| lowered_vals.appendAssumeCapacity(try self.lowerExprWithHint(none, elem_ty));
        }
        lowered_vals.appendAssumeCapacity(v);
    }
    const elem_l = self.tctx.layoutOf(elem_ty);
    const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
    const total = std.math.mul(u32, stride, @intCast(elems.len)) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(@max(total, 8), @max(elem_l.@"align", 8));
    for (lowered_vals.items, 0..) |v, i| {
        try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, v);
        try self.consumeLocal(elems[i], .move);
    }
    const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, @intCast(elems.len));
    return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
}

/// Lower the callable once inside the loop, even when its result determines
/// the array layout. Entry allocations dominate the loop and its exit.
pub fn lowerArrayTransform(self: *FnLowerer, source: ?Val, callable: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var expected = hint_ty;
    if (source == null and (expected >= self.tctx.types.len or self.tctx.types.items(.tag)[expected] != .array)) {
        expected = self.abi.ret_ty;
        if (expected < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[expected];
            if (tag == .result_ty or tag == .option_ty) expected = self.tctx.types.items(.a)[expected];
        }
    }
    const has_array = expected < self.tctx.types.len and self.tctx.types.items(.tag)[expected] == .array;
    if (!has_array and source == null) return error.UnsupportedConstruct;
    const input_ty = if (source) |src_val| self.tctx.derefAll(src_val.ty) else expected;
    const count = self.tctx.types.items(.b)[input_ty];
    if (has_array and self.tctx.types.items(.b)[expected] != count) return error.UnsupportedConstruct;
    const elem_hint = if (has_array) self.tctx.types.items(.a)[expected] else typeck.TY_ERROR;

    if (count <= 8) {
        var slot: ValueId = NONE;
        var elem_ty: TypeId = elem_hint;
        var out_stride: u32 = 0;
        for (0..count) |idx| {
            const arg: Val = if (source) |src_val| blk: {
                const elem = self.tctx.types.items(.a)[input_ty];
                const layout = self.tctx.layoutOf(elem);
                const in_stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
                break :blk try self.emitLoadTyped(src_val.val, @intCast(idx * in_stride), elem);
            } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(idx) };
            const value = try self.invokeInlineCallable(callable, arg, elem_hint);
            if (idx == 0) {
                elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
                if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                const out = self.tctx.layoutOf(elem_ty);
                out_stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
                const bytes = std.math.mul(u32, out_stride, count) catch return error.UnsupportedConstruct;
                slot = try self.emitEntryAlloca(@max(bytes, 8), @max(out.@"align", 8));
            }
            if (out_stride != 0) try self.emitStoreTyped(slot, @intCast(idx * out_stride), elem_ty, value);
        }
        if (count == 0) {
            if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            slot = try self.emitEntryAlloca(8, 8);
        }
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
    }

    const hdr = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const iv = try self.iteratorCounter();
    try self.b.jump(hdr);
    self.b.switchToBlock(hdr);
    const i = try self.b.readVar(iv, hdr);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, try self.b.constU64(count)), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const arg: Val = if (source) |src_val| blk: {
        const elem = self.tctx.types.items(.a)[input_ty];
        const layout = self.tctx.layoutOf(elem);
        const stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
        const ptr = if (stride == 0) src_val.val else try self.b.gep(src_val.val, i, stride);
        break :blk try self.emitLoadTyped(ptr, 0, elem);
    } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i };
    const value = try self.invokeInlineCallable(callable, arg, elem_hint);
    const elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
    if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const out = self.tctx.layoutOf(elem_ty);
    const stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
    const bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(bytes, out.@"align");
    if (stride != 0) try self.emitStoreTyped(try self.b.gep(slot, i, stride), 0, elem_ty, value);
    try self.b.writeVar(iv, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.jump(hdr);
    try self.b.sealBlock(hdr);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
}

pub fn lowerArrayRepeat(self: *FnLowerer, val_node: NodeIndex, count_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var elem_ty = self.arrayElemHint(hint_ty);
    const raw_count = typeck.evalConstInAst(self.ast(), self.ws, self.res, self.tctx, self.file_id, count_node, &self.subst, 0) orelse
        (typeck.parseRustInt(self.tokSlice(self.ast().nodes.items(.main_tok)[count_node])) orelse 0);
    const count = std.math.cast(u32, raw_count) orelse return error.UnsupportedConstruct;
    const elem_val = try self.lowerExprWithHint(val_node, elem_ty);
    if (elem_ty == typeck.TY_ERROR) {
        elem_ty = if (elem_val.ty != typeck.TY_ERROR) elem_val.ty else typeck.TY_U64;
    }
    const elem_l = self.tctx.layoutOf(elem_ty);
    const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
    const total_bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(@max(total_bytes, 8), @max(elem_l.@"align", 8));
    if (count <= 16) {
        for (0..count) |i| {
            try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, elem_val);
        }
    } else {
        const hdr = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const iv = self.allocVarId();
        try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
        try self.b.jump(hdr);
        self.b.switchToBlock(hdr);
        const cur = try self.b.readVar(iv, hdr);
        try self.b.branch(try self.b.cmp(.cmp_ult, cur, try self.b.constU64(count)), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const dst_p = try self.b.gep(slot, cur, stride);
        try self.emitStoreTyped(dst_p, 0, elem_ty, elem_val);
        try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
        try self.b.jump(hdr);
        try self.b.sealBlock(hdr);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
    if (count == 1) try self.consumeLocal(val_node, .move);
    const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, count);
    return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
}
