const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const isPairType = root.isPairType;
const isPtrType = root.isPtrType;
const FnLowerer = root.FnLowerer;

pub const PointerOp = enum {
    read,
    read_volatile,
    read_unaligned,
    drop_in_place,
    write,
    write_volatile,
    write_unaligned,
    swap,
    replace,
    slice_from_raw_parts,
    slice_from_raw_parts_mut,
    eq,
    addr_eq,
    copy,
    copy_nonoverlapping,
    copy_to,
    copy_to_nonoverlapping,
    copy_from,
    copy_from_nonoverlapping,
    write_bytes,
};

pub const PointerMath = enum {
    add,
    sub,
    offset,
    wrapping_add,
    wrapping_sub,
    wrapping_offset,
    byte_add,
    byte_sub,
    byte_offset,
    wrapping_byte_add,
    wrapping_byte_sub,
    wrapping_byte_offset,
    align_offset,
    offset_from,
    offset_from_unsigned,
    byte_offset_from,
    byte_offset_from_unsigned,

    pub fn result(op: PointerMath, ptr: TypeId) TypeId {
        return switch (op) {
            .offset_from, .byte_offset_from => typeck.TY_ISIZE,
            .align_offset, .offset_from_unsigned, .byte_offset_from_unsigned => typeck.TY_USIZE,
            else => ptr,
        };
    }
};

pub fn pointerMath(self: *FnLowerer, ptr: Val, op: PointerMath, arg: NodeIndex) anyerror!Val {
    const elem = self.tctx.derefType(ptr.ty);
    const bytes = switch (op) {
        .byte_add, .byte_sub, .byte_offset, .wrapping_byte_add, .wrapping_byte_sub, .wrapping_byte_offset, .byte_offset_from, .byte_offset_from_unsigned => true,
        else => false,
    };
    if (!bytes and ptr.kind != .scalar) return error.UnsupportedConstruct;
    const stride = if (bytes) 1 else self.tctx.layoutOf(elem).size;
    const ty = op.result(ptr.ty);
    if (op == .align_offset) return alignmentOffset(self, ptr.val, stride, arg);
    if (ty != ptr.ty) {
        if (stride == 0) return error.UnsupportedConstruct;
        const origin = try self.lowerExprWithHint(arg, try self.tctx.internPtr(self.gpa, elem, false));
        switch (self.tctx.types.items(.tag)[origin.ty]) {
            .ptr_const, .ptr_mut, .ref_imm, .ref_mut => {},
            else => return error.UnsupportedConstruct,
        }
        if (!bytes and self.tctx.derefType(origin.ty) != elem) return error.UnsupportedConstruct;
        const diff = try self.b.sub(ptr.val, origin.val);
        const distance = if (stride == 1) diff else if (ty == typeck.TY_ISIZE)
            try self.b.sdiv(diff, try self.b.constU64(stride))
        else
            try self.b.udiv(diff, try self.b.constU64(stride));
        return .{ .kind = .scalar, .ty = ty, .val = distance };
    }
    const count_ty: TypeId = switch (op) {
        .offset, .wrapping_offset, .byte_offset, .wrapping_byte_offset => typeck.TY_ISIZE,
        else => typeck.TY_USIZE,
    };
    const count = try self.toScalar(try self.lowerExprWithHint(arg, count_ty));
    if (stride == 0) return ptr;
    const index = switch (op) {
        .sub, .wrapping_sub, .byte_sub, .wrapping_byte_sub => try self.b.sub(try self.b.constU64(0), count),
        else => count,
    };
    // Byte arithmetic on wide pointers preserves metadata.
    var moved = ptr;
    moved.val = try self.b.gep(ptr.val, index, stride);
    return moved;
}

pub fn pointerOp(name: []const u8, count: usize, method: bool) ?PointerOp {
    const op = std.meta.stringToEnum(PointerOp, name) orelse return null;
    const valid = switch (op) {
        .read, .read_volatile, .read_unaligned, .drop_in_place => count == 0,
        .write, .write_volatile, .write_unaligned, .swap, .replace => count == 1,
        .slice_from_raw_parts, .slice_from_raw_parts_mut, .eq, .addr_eq => !method and count == 1,
        .copy, .copy_nonoverlapping => !method and count == 2,
        .copy_to, .copy_to_nonoverlapping, .copy_from, .copy_from_nonoverlapping => method and count == 2,
        .write_bytes => count == 2,
    };
    return if (valid) op else null;
}

fn volatileCopy(self: *FnLowerer, dst: ValueId, src: ValueId, size: u32) !void {
    const b = &self.b;
    var offset: u32 = 0;
    while (offset < size) {
        const remaining = size - offset;
        const width: u32 = if (remaining >= 8) 8 else if (remaining >= 4) 4 else 1;
        const target = try b.fnPtr(try self.helper(if (width == 8) .volatile64 else if (width == 4) .volatile32 else .volatile8));
        const index = try b.constU64(offset);
        _ = try b.callIndirect(target, .void, &.{ try b.gep(dst, index, 1), try b.gep(src, index, 1) });
        offset += width;
    }
}

pub fn pointerOperation(self: *FnLowerer, ptr: Val, op: PointerOp, args: []const NodeIndex) anyerror!Val {
    const mutable = switch (self.tctx.types.items(.tag)[ptr.ty]) {
        .ptr_mut, .ref_mut => true,
        .ptr_const, .ref_imm => false,
        else => return error.UnsupportedConstruct,
    };
    const b = &self.b;
    const elem = self.tctx.derefType(ptr.ty);
    const unit: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (op == .eq or op == .addr_eq) {
        const other = try self.lowerExprWithHint(args[0], ptr.ty);
        return pointerEqual(self, ptr, other, op == .eq);
    }
    if (op == .drop_in_place) {
        if (!mutable) return error.UnsupportedConstruct;
        if (self.tctx.sliceElemType(ptr.ty)) |item| {
            try self.dropSequence(ptr.val, ptr.len, null, item);
        } else {
            if (isPairType(self.tctx, ptr.ty)) return error.UnsupportedConstruct;
            try self.visitField(null, ptr.val, 0, elem);
        }
    } else if (isPairType(self.tctx, ptr.ty)) {
        return error.UnsupportedConstruct;
    } else if (op == .read_volatile) {
        const layout = self.tctx.layoutOf(elem);
        const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
        try volatileCopy(self, slot, ptr.val, layout.size);
        return self.emitLoadTyped(slot, 0, elem);
    } else if (args.len == 0) {
        return self.emitSnapshot(ptr.val, elem);
    } else if (op == .slice_from_raw_parts or op == .slice_from_raw_parts_mut) {
        const mut = op == .slice_from_raw_parts_mut;
        if (mut and !mutable) return error.UnsupportedConstruct;
        const len = try self.lowerExprWithHint(args[0], typeck.TY_USIZE);
        const ty = try self.tctx.internPtr(self.gpa, try self.tctx.internSlice(self.gpa, elem), mut);
        return .{ .kind = .slice, .ty = ty, .val = ptr.val, .len = try self.toScalar(len) };
    } else if (args.len == 2) {
        const fill = op == .write_bytes;
        const from = op == .copy_from or op == .copy_from_nonoverlapping;
        if ((fill or from) and !mutable) return error.UnsupportedConstruct;
        const hint = if (fill) typeck.TY_U8 else try self.tctx.internPtr(self.gpa, elem, !from);
        const other = try self.lowerExprWithHint(args[0], hint);
        const count = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
        // Even a zero-sized transfer evaluates both arguments.
        if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const stride = self.tctx.layoutOf(elem).size;
        if (stride == 0) return unit;
        const bytes = try b.mul(count, try b.constU64(stride));
        if (fill) {
            try self.fillSlice(.{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr.val, .len = bytes }, typeck.TY_U8, other);
        } else {
            const src_ptr = if (from) other else ptr;
            const dst = if (from) ptr else other;
            const tag = self.tctx.types.items(.tag)[dst.ty];
            if ((tag != .ptr_mut and tag != .ref_mut) or !isPtrType(self.tctx, other.ty) or
                self.tctx.derefType(other.ty) != elem) return error.UnsupportedConstruct;
            if (runtime_helpers.NestedJit.supported and self.opts.test_panic_addr != 0) {
                const target = try b.constTyped(.ptr, @intFromPtr(&runtime_helpers.NestedJit.copy));
                _ = try b.callIndirect(target, .void, &.{ dst.val, src_ptr.val, bytes });
                return unit;
            }
            const overlap = op == .copy or op == .copy_to or op == .copy_from;
            try self.moveBytes(dst.val, src_ptr.val, bytes, if (overlap) try b.cmp(.cmp_ult, src_ptr.val, dst.val) else null);
        }
    } else {
        if (!mutable) return error.UnsupportedConstruct;
        if (op == .swap) {
            const other = try self.lowerExprWithHint(args[0], ptr.ty);
            const tag = self.tctx.types.items(.tag)[other.ty];
            if ((tag != .ptr_mut and tag != .ref_mut) or self.tctx.derefType(other.ty) != elem)
                return error.UnsupportedConstruct;
            if (self.tctx.layoutOf(elem).size == 0) return unit;
            // Both snapshots precede either store because ptr::swap allows overlap.
            const left = try self.emitSnapshot(ptr.val, elem);
            const right = try self.emitSnapshot(other.val, elem);
            try self.emitStoreTyped(ptr.val, 0, elem, right);
            try self.emitStoreTyped(other.val, 0, elem, left);
            return unit;
        }
        const value = try self.lowerExprWithHint(args[0], elem);
        try self.consumeLocal(args[0], .move);
        if (op == .write_volatile) {
            const layout = self.tctx.layoutOf(elem);
            if (layout.size == 0) return unit;
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 0, elem, value);
            try volatileCopy(self, ptr.val, slot, layout.size);
            return unit;
        }
        if (op == .replace and value.ty != elem) return error.UnsupportedConstruct;
        const result = if (op == .replace) try self.emitSnapshot(ptr.val, elem) else unit;
        if (self.tctx.layoutOf(elem).size != 0) try self.emitStoreTyped(ptr.val, 0, elem, value);
        return result;
    }
    return unit;
}

// Receiver adjustment must stop at the raw address. loadThroughRefs would
// read the pointee, which may be null, dangling, or uninitialized.
pub fn rawReceiver(self: *FnLowerer, recv: Val, name: []const u8) !Val {
    var ty = recv.ty;
    while (true) switch (self.tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .box_ty => ty = self.tctx.derefType(ty),
        .ptr_const, .ptr_mut => break,
        else => return recv,
    };
    if (ty == recv.ty) return recv;
    const Method = enum { cast, cast_const, cast_mut, is_null, as_ref, as_mut };
    if (std.meta.stringToEnum(Method, name) == null and std.meta.stringToEnum(PointerMath, name) == null and std.meta.stringToEnum(PointerOp, name) == null) return recv;
    var ptr = recv;
    while (ptr.ty != ty) ptr = try self.emitLoadTyped(ptr.val, 0, self.tctx.derefType(ptr.ty));
    return ptr;
}

pub fn nonNullEqual(self: *FnLowerer, recv: Val, arg: NodeIndex) anyerror!Val {
    const lhs = try self.loadThroughRefs(recv);
    const rhs = try self.loadThroughRefs(try self.lowerExprWithHint(arg, try self.tctx.internRef(self.gpa, lhs.ty, false)));
    const name = self.tctx.structNameSym(lhs.ty) orelse return error.UnsupportedConstruct;
    if (name != self.tctx.structNameSym(rhs.ty)) return error.UnsupportedConstruct;
    const field = self.tctx.lookupStructFieldByIndex(lhs.ty, 0) orelse return error.UnsupportedConstruct;
    const tag = self.tctx.types.items(.tag)[field.ty];
    if (tag != .ptr_mut and tag != .ptr_const) return error.UnsupportedConstruct;
    // Separate constructors create distinct anonymous wrapper IDs. Match
    // the pointer fields, including the pointee, before comparing addresses.
    const other = self.tctx.lookupStructFieldByIndex(rhs.ty, 0) orelse return error.UnsupportedConstruct;
    if (field.ty != other.ty or field.offset != other.offset) return error.UnsupportedConstruct;
    const a = try self.emitLoadTyped(lhs.val, field.offset, field.ty);
    const b = try self.emitLoadTyped(rhs.val, field.offset, field.ty);
    return pointerEqual(self, a, b, true);
}

fn pointerEqual(self: *FnLowerer, ptr: Val, other: Val, metadata: bool) !Val {
    const b = &self.b;
    const wide = isPairType(self.tctx, ptr.ty);
    if (wide != isPairType(self.tctx, other.ty)) return error.UnsupportedConstruct;
    var equal = try b.cmp(.cmp_eq, ptr.val, other.val);
    if (wide and metadata)
        equal = try b.bitAnd(equal, try b.cmp(.cmp_eq, ptr.len, other.len));
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = equal };
}

fn alignmentOffset(self: *FnLowerer, address: ValueId, stride: u64, arg: NodeIndex) anyerror!Val {
    const b = &self.b;
    const alignment = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_USIZE));
    const zero = try b.constU64(0);
    const mask = try b.sub(alignment, try b.constU64(1));
    try self.emitBoundsCheck(try b.bitAnd(try b.cmp(.cmp_ne, alignment, zero), try b.cmp(.cmp_eq, try b.bitAnd(alignment, mask), zero)));

    // Solve stride * n == -address (mod alignment). Remove the power of
    // two from stride and invert the odd factor once during lowering.
    const delta = try b.bitAnd(try b.sub(zero, address), mask);
    const impossible = try b.constU64(std.math.maxInt(u64));
    if (stride == 0) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.select(.u64, try b.cmp(.cmp_eq, delta, zero), zero, impossible) };
    const shift: u6 = @intCast(@ctz(stride));
    const odd = stride >> shift;
    var inverse: u64 = 1;
    for (0..6) |_| inverse *%= 2 -% (odd *% inverse);
    const bits = try b.constU64(shift);
    const units = if (shift == 0) delta else try b.lsr(delta, bits);
    const steps = if (odd == 1) units else try b.bitAnd(try b.mul(units, try b.constU64(inverse)), try b.lsr(mask, bits));
    if (shift == 0) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = steps };
    const low = try b.bitAnd(delta, try b.constU64((@as(u64, 1) << shift) - 1));
    return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.select(.u64, try b.cmp(.cmp_eq, low, zero), steps, impossible) };
}
