const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Helper = root.Helper;
const Val = root.Val;
const ensureVecPushFn = root.ensureVecPushFn;
const ensureVecExtendFn = root.ensureVecExtendFn;
const FnLowerer = root.FnLowerer;

pub fn pushVec(self: *FnLowerer, vec: Val, value_in: Val) !void {
    const elem = self.bufferElem(vec.ty);
    if (elem == typeck.TY_U8) {
        _ = try self.b.call(try ensureVecPushFn(self.gpa, self.out), .void, &.{ vec.val, value_in.val });
        return;
    }
    // Snapshot aggregate values before reserveVec so `v.push(v[0])` cannot alias a grown/unmapped buffer.
    const value: Val = if (value_in.kind == .agg_ptr) blk: {
        const layout = self.tctx.layoutOf(elem);
        const tmp = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
        try self.emitCopyBytes(tmp, value_in.val, layout.size);
        break :blk .{ .kind = .agg_ptr, .ty = value_in.ty, .val = tmp };
    } else value_in;
    const one = try self.b.constU64(1);
    _ = try self.reserveVec(vec, elem, one);
    const len = try self.b.load64(vec.val, 8);
    const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, @max(1, self.tctx.layoutOf(elem).size));
    try self.emitStoreTyped(dest, 0, elem, value);
    try self.b.store64(vec.val, try self.b.add(len, one), 8);
}

pub fn pushChar(self: *FnLowerer, vec: Val, cp: ValueId) !void {
    try self.extendVec(vec, try self.charBytes(cp));
}

pub fn charBytes(self: *FnLowerer, cp: ValueId) !Val {
    const buf = try self.emitEntryAlloca(4, 1);
    var width = try self.b.constU64(1);
    var first = cp;
    inline for (.{ 0x80, 0x800, 0x10000 }, .{ 0xc0, 0xe0, 0xf0 }, 1..) |limit, prefix, n| {
        const longer = try self.b.cmp(.cmp_ule, try self.b.constU64(limit), cp);
        width = try self.b.select(.u64, longer, try self.b.constU64(n + 1), width);
        const lead = try self.b.bitOr(try self.b.constU64(prefix), try self.b.lsr(cp, try self.b.constU64(n * 6)));
        first = try self.b.select(.u64, longer, lead, first);
    }
    try self.b.store8(buf, first, 0);
    inline for (1..4) |i| {
        const pos = try self.b.constU64(i + 1);
        const remaining = try self.b.select(.u64, try self.b.cmp(.cmp_ult, width, pos), try self.b.constU64(0), try self.b.sub(width, pos));
        const shift = try self.b.mul(remaining, try self.b.constU64(6));
        const bits = try self.b.bitAnd(try self.b.lsr(cp, shift), try self.b.constU64(63));
        try self.b.store8(buf, try self.b.bitOr(bits, try self.b.constU64(128)), i);
    }
    return .{ .kind = .slice, .val = buf, .len = width, .ty = typeck.TY_SLICE_U8 };
}

pub fn transformBytes(self: *FnLowerer, comptime op: Helper, source: Val) !Val {
    const sl = try self.coerceToByteSlice(source);
    const ty = switch (op) {
        .lowercase, .bstr_escape => try self.tctx.internString(self.gpa),
        .bstr_unescape => try self.tctx.internVec(self.gpa, typeck.TY_U8),
        else => @compileError("expected a byte transform"),
    };
    const out = try self.emitEntryAlloca(24, 8);
    _ = try self.b.call(try self.helper(op), .void, &.{ out, sl.val, sl.len });
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn replaceVecRange(self: *FnLowerer, vec: Val, dst: Val, removed: Val, replacement: ?NodeIndex, hint: TypeId) anyerror!Val {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const zero = try b.constU64(0);
    // Exhaust adapters before moving the tail. A plain owned Vec already
    // has the exact contiguous layout needed by the replacement.
    const items: ?Val = if (replacement) |node| blk: {
        if (self.tctx.types.items(.tag)[vec.ty] == .string_ty) {
            const str = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const text = (try lowerArgument(self, node, str)) orelse return self.poisonVal();
            break :blk try self.moveBuffer(vec.ty, text);
        }
        const value = try self.lowerExprWithHint(node, vec.ty);
        if (value.ty == vec.ty) break :blk value;
        const tmp = try self.newVec(elem);
        _ = try self.consumeIterator(try self.forIterator(value), .{ .extend = tmp }, typeck.TY_VOID);
        break :blk tmp;
    } else null;
    var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (hint == typeck.TY_VOID) {
        try self.dropSequence(removed.val, removed.len, null, elem);
    } else {
        result = try self.vecIntoIter(try self.moveBuffer(vec.ty, removed), elem);
    }
    // Save offsets, never pointers, across reserve. A growing gap requires
    // a backwards move so the overlapping tail isn't overwritten.
    const offset = try b.sub(removed.val, dst.val);
    const tail_bytes = try b.sub(try b.gep(dst.val, dst.len, stride), try b.gep(removed.val, removed.len, stride));
    const count = if (items) |v| try b.load64(v.val, 8) else zero;
    const grow = try b.cmp(.cmp_ult, removed.len, count);
    if (items != null) _ = try self.reserveVec(vec, elem, try b.select(.u64, grow, try b.sub(count, removed.len), zero));
    const gap = try b.gep(try b.load64(vec.val, 0), offset, 1);
    try self.moveBytes(try b.gep(gap, count, stride), try b.gep(gap, removed.len, stride), tail_bytes, grow);
    if (items) |v| {
        try self.moveBytes(gap, try b.load64(v.val, 0), try b.mul(count, try b.constU64(stride)), null);
        try b.store64(v.val, zero, 8);
        try self.dropValue(v);
    }
    try b.store64(vec.val, try b.add(try b.sub(dst.len, removed.len), count), 8);
    return result;
}

pub fn moveBytes(self: *FnLowerer, dest: ValueId, source: ValueId, total_bytes: ValueId, backwards: ?ValueId) !void {
    const iv = self.allocVarId();
    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
    // Reverse moves consume high words first, leaving a short prefix.
    inline for (.{ 8, 1 }) |width| {
        const step = try self.b.constU64(width);
        const hdr = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.jump(hdr);
        self.b.switchToBlock(hdr);
        const cur = try self.b.readVar(iv, hdr);
        try self.b.branch(try self.b.cmp(.cmp_ult, try self.b.sub(total_bytes, cur), step), done, body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const next = try self.b.add(cur, step);
        const index = if (backwards) |rev| try self.b.select(.u64, rev, try self.b.sub(total_bytes, next), cur) else cur;
        const src = try self.b.gep(source, index, 1);
        const dst = try self.b.gep(dest, index, 1);
        if (width == 8) {
            try self.b.store64(dst, try self.b.load64(src, 0), 0);
        } else {
            try self.b.store8(dst, try self.b.load8(src, 0), 0);
        }
        try self.b.writeVar(iv, self.b.current_block, next);
        try self.b.jump(hdr);
        try self.b.sealBlock(hdr);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
}

pub fn copyBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
    var vec = try self.newBuffer(ty);
    if (self.bufferElem(ty) == typeck.TY_ERROR) {
        // A loop may clone an initially empty vector before the first
        // push reveals its element type. Copy the current contents (which
        // can be nonempty on backedges) using the same deferred stride
        // as with_capacity, then restore length and capacity in elements.
        const stride = try self.b.constU64(1);
        vec.pending_stride = .{ .clone = stride };
        const data = try self.b.load64(source.val, 0);
        const len = try self.b.load64(source.val, 8);
        const bytes = try self.b.mul(len, stride);
        _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, data, bytes });
        const capacity = try self.b.load64(vec.val, 16);
        try self.b.store64(vec.val, len, 8);
        try self.b.store64(vec.val, try self.b.udiv(capacity, stride), 16);
        return vec;
    }
    try self.extendVec(vec, source);
    return vec;
}

pub fn joinStrings(self: *FnLowerer, recv: Val, elem: TypeId, separator: Val, result_ty: TypeId) !Val {
    const items = try self.coerceToByteSlice(recv);
    const sep = try self.coerceToByteSlice(separator);
    const result = try self.newBuffer(result_ty);
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    const zero = try b.constU64(0);
    try b.writeVar(index, b.current_block, zero);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, items.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var prefix = sep;
    prefix.len = try b.select(.u64, try b.cmp(.cmp_ne, i, zero), sep.len, zero);
    try self.extendVec(result, prefix);
    const ptr = try b.gep(items.val, i, self.tctx.layoutOf(elem).size);
    try self.extendVec(result, try self.emitLoadTyped(ptr, 0, elem));
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn extendVec(self: *FnLowerer, vec: Val, source: Val) !void {
    return self.extendBuffer(vec, source, .clone);
}

/// The caller must exclude the moved range from the original owner's length.
pub fn moveBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
    if (self.bufferElem(ty) == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const result = try self.newBuffer(ty);
    try self.extendBuffer(result, source, .move);
    return result;
}

pub const ElementTransfer = enum { clone, move, narrow };

pub fn extendBuffer(self: *FnLowerer, vec: Val, source: Val, mode: ElementTransfer) !void {
    const sl = try self.coerceToByteSlice(source);
    const elem = self.bufferElem(vec.ty);
    if (elem == typeck.TY_U8) {
        _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, sl.val, sl.len });
        return;
    }
    _ = try self.reserveVec(vec, elem, sl.len);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const len = try self.b.load64(vec.val, 8);
    const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, stride);
    try self.transferElements(dest, sl, elem, mode);
    try self.b.store64(vec.val, try self.b.add(len, sl.len), 8);
}

pub fn transferElements(self: *FnLowerer, dest: ValueId, sl: Val, elem: TypeId, mode: ElementTransfer) anyerror!void {
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
    try self.b.jump(check);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, sl.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const source_stride = if (mode == .narrow) self.tctx.layoutOf(self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct).size else stride;
    const src_elem = try self.b.gep(sl.val, i, source_stride);
    const dst_elem = try self.b.gep(dest, i, stride);
    switch (mode) {
        .clone => try self.visitField(dst_elem, src_elem, 0, elem),
        .move, .narrow => try self.emitCopyBytes(dst_elem, src_elem, stride),
    }
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.jump(check);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
}

// Borrow valid input. On the first error, start an owned buffer and
// consume one maximal invalid subsequence per replacement character.
pub fn lossyUtf8(self: *FnLowerer, bytes: Val) !Val {
    const b = &self.b;
    const validate = try self.helper(.utf8_error);
    const zero = try b.constU64(0);
    const success = try b.constU64(std.math.maxInt(u64));
    const slot = try self.emitEntryAlloca(32, 8);
    try b.store64(slot, zero, 0);
    try b.store64(slot, bytes.val, 8);
    try b.store64(slot, bytes.len, 16);
    try b.store64(slot, zero, 24);
    const init = try b.createBlock();
    const replace = try b.createBlock();
    const tail = try b.createBlock();
    const done = try b.createBlock();
    const first = try b.call(validate, .u64, &.{ bytes.val, bytes.len });
    try b.branch(try b.cmp(.cmp_eq, first, success), done, init);
    b.switchToBlock(init);
    try b.sealBlock(init);
    const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
    const replacement = try self.literalBytes("\u{fffd}", typeck.TY_SLICE_U8);
    const offset = self.allocVarId();
    const detail = self.allocVarId();
    try b.writeVar(offset, init, zero);
    try b.writeVar(detail, init, first);
    try b.jump(replace);
    b.switchToBlock(replace);
    const pos = try b.readVar(offset, replace);
    const failure = try b.readVar(detail, replace);
    const prefix = try b.lsr(failure, try b.constU64(2));
    const skip = try b.bitAnd(failure, try b.constU64(3));
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, pos, 1), .len = prefix });
    try self.extendVec(dest, replacement);
    // A truncated final character consumes the entire remaining suffix.
    const next = try b.select(.u64, try b.cmp(.cmp_eq, skip, zero), bytes.len, try b.add(pos, try b.add(prefix, skip)));
    const rest = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, next, 1), .len = try b.sub(bytes.len, next) };
    const result = try b.call(validate, .u64, &.{ rest.val, rest.len });
    try b.writeVar(offset, replace, next);
    try b.writeVar(detail, replace, result);
    try b.branch(try b.cmp(.cmp_eq, result, success), tail, replace);
    try b.sealBlock(replace);
    b.switchToBlock(tail);
    try b.sealBlock(tail);
    try self.extendVec(dest, rest);
    try b.store64(slot, try b.constU64(1), 0);
    try self.emitCopyBytes(try b.gep(slot, try b.constU64(8), 1), dest.val, 24);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internCow(self.gpa, typeck.TY_STR), .val = slot };
}

pub fn makeCow(self: *FnLowerer, source: Val, owned: bool, hint_ty: TypeId) anyerror!Val {
    const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cow_ty;
    const src_ty = self.tctx.derefAll(source.ty);
    const bytes = try self.coerceToByteSlice(source);
    const src_tag = self.tctx.types.items(.tag)[src_ty];
    if (owned and src_tag != .string_ty and src_tag != .vec_ty) return error.UnsupportedConstruct;
    const elem = if (src_tag == .string_ty or src_ty == typeck.TY_STR) typeck.TY_STR else self.tctx.sliceElemType(bytes.ty) orelse typeck.TY_U8;
    const cow_ty = if (hinted) hint_ty else try self.tctx.internCow(self.gpa, elem);
    const slot = try self.emitEntryAlloca(32, 8);
    try self.b.store64(slot, try self.b.constU64(@intFromBool(owned)), 0);
    try self.b.store64(slot, bytes.val, 8);
    try self.b.store64(slot, bytes.len, 16);
    try self.b.store64(slot, if (owned) try self.b.load64(source.val, 16) else try self.b.constU64(0), 24);
    return .{ .kind = .agg_ptr, .ty = cow_ty, .val = slot };
}

pub fn cowOwnedType(self: *FnLowerer, ty: TypeId) !TypeId {
    const elem = self.tctx.types.items(.a)[ty];
    if (elem == typeck.TY_STR) return self.tctx.internString(self.gpa);
    return self.tctx.internVec(self.gpa, elem);
}

pub fn cowOwned(self: *FnLowerer, recv: Val, ty: TypeId, mutable: bool) !Val {
    const owned_ty = try self.cowOwnedType(ty);
    const payload = try self.b.gep(recv.val, try self.b.constU64(8), 1);
    const copy = try self.b.createBlock();
    const ready = try self.b.createBlock();
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 0), try self.b.constU64(0)), copy, ready);
    self.b.switchToBlock(copy);
    try self.b.sealBlock(copy);
    const owned = try self.copyBuffer(owned_ty, recv);
    try self.emitCopyBytes(payload, owned.val, 24);
    try self.b.store64(recv.val, try self.b.constU64(1), 0);
    try self.b.jump(ready);
    self.b.switchToBlock(ready);
    try self.b.sealBlock(ready);
    if (mutable) return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, owned_ty, true), .val = payload };
    return .{ .kind = .agg_ptr, .ty = owned_ty, .val = payload };
}

pub fn referenceValue(self: *FnLowerer, v: Val, is_mut: bool) !Val {
    const ptr = if (v.kind == .agg_ptr) v.val else blk: {
        const layout = self.tctx.layoutOf(v.ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(slot, 0, v.ty, v);
        break :blk slot;
    };
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, v.ty, is_mut), .val = ptr };
}

pub fn borrowBuffer(self: *FnLowerer, ty: TypeId, ptr: ValueId, hint_ty: TypeId, is_mut: bool) !?Val {
    if (self.tctx.sliceElemType(hint_ty) == null or ty >= self.tctx.types.len) return null;
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag != .array and tag != .vec_ty) return null;
    var view = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = ty, .val = ptr });
    if (is_mut) view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, self.bufferElem(ty)), true);
    return view;
}

pub fn mutableSliceRef(self: *FnLowerer, ty: TypeId) !TypeId {
    // The canonical &[u8] is a primitive, so derefType cannot recover [u8].
    const inner = if (ty == typeck.TY_SLICE_U8)
        try self.tctx.internSlice(self.gpa, typeck.TY_U8)
    else
        self.tctx.derefType(ty);
    return self.tctx.internRef(self.gpa, inner, true);
}

pub fn coerceToByteSlice(self: *FnLowerer, v: Val) !Val {
    if (v.kind == .slice) return v;
    if (self.isDeque(v.ty)) return error.UnsupportedConstruct;
    const dty = self.tctx.derefAll(v.ty);
    // iter() over borrowed strings yields &&str. Load the descriptor
    // through the outer reference before using the pointer and length.
    if (v.kind == .scalar and dty == typeck.TY_STR and self.tctx.derefType(v.ty) != dty) {
        const view = try self.loadThroughRefs(v);
        if (view.kind != .slice) return error.UnsupportedConstruct;
        return view;
    }
    if (dty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[dty];
        if (tag == .cow_ty) {
            const elem = self.tctx.types.items(.a)[dty];
            const ty = if (elem == typeck.TY_STR)
                try self.tctx.internRef(self.gpa, typeck.TY_STR, false)
            else
                try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            return .{
                .kind = .slice,
                .ty = ty,
                .val = try self.b.load64(v.val, 8),
                .len = try self.b.load64(v.val, 16),
            };
        }
        if (tag == .vec_ty or tag == .array or tag == .string_ty) {
            const elem = self.bufferElem(dty);
            const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            return .{
                .kind = .slice,
                .ty = ty,
                .val = if (tag == .array) v.val else try self.b.load64(v.val, 0),
                .len = if (tag == .array) try self.b.constU64(self.tctx.types.items(.b)[dty]) else try self.b.load64(v.val, 8),
            };
        }
    }
    return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try self.toScalar(v), .len = try self.b.constU64(0) };
}
