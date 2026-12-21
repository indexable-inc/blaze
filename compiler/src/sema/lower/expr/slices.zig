const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const appendUnitVariant = @import("structs.zig").appendUnitVariant;

pub fn tryPromoteArray(self: *FnLowerer, node: NodeIndex, elem: TypeId) !?Val {
    const a = self.ast();
    const count = a.nodes.items(.rhs)[node] - a.nodes.items(.lhs)[node];
    const array = try self.tctx.internArray(self.gpa, elem, count);
    var image: std.ArrayList(u8) = .empty;
    defer image.deinit(self.gpa);
    if (!try self.literalImage(node, array, &image)) {
        if (self.tctx.types.items(.tag)[elem] != .enum_ty) return null;
        const elems = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
        for (elems) |en| if (!try appendUnitVariant(self, en, elem, &image)) return null;
    }
    const alignment = @max(self.tctx.layoutOf(elem).@"align", 8);
    if (image.items.len == 0) try image.append(self.gpa, 0);
    const off = try self.out.module.addAlignedRodata(self.gpa, image.items, alignment);
    const ptr = try self.b.strPtr(off, @intCast(image.items.len));
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, array, false), .val = ptr };
}

pub fn lowerSliceWithBounds(self: *FnLowerer, base: Val, start_v: ValueId, end_v: ValueId) anyerror!Val {
    return self.sliceAccess(base, parser.null_node, .{ .pair = .{ start_v, end_v } }, .checked);
}

pub fn lowerSliceRange(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex) anyerror!Val {
    return self.lowerSliceRangeWithHint(base_node, range_node, typeck.TY_ERROR, false);
}

pub fn lowerSliceRangeWithHint(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex, base_hint: TypeId, mutable: bool) anyerror!Val {
    return self.sliceAccess(try self.lowerIndexBase(base_node, base_hint, mutable), range_node, null, .checked);
}

// A valid UTF-8 string can only be split at the end or before a non-continuation byte.
pub fn stringBoundary(self: *FnLowerer, ptr: ValueId, len: ValueId, index: ValueId) !ValueId {
    const check = try self.b.createBlock();
    const done = try self.b.createBlock();
    const valid = self.allocVarId();
    try self.b.writeVar(valid, self.b.current_block, try self.b.cmp(.cmp_eq, index, len));
    try self.b.branch(try self.b.cmp(.cmp_ult, index, len), check, done);
    self.b.switchToBlock(check);
    try self.b.sealBlock(check);
    const byte = try self.b.load8(try self.b.gep(ptr, index, 1), 0);
    const prefix = try self.b.bitAnd(byte, try self.b.constU64(0xc0));
    try self.b.writeVar(valid, check, try self.b.cmp(.cmp_ne, prefix, try self.b.constU64(0x80)));
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return self.b.readVar(valid, done);
}

// Convert a Bound<usize> to a half-open endpoint. A successor is valid
// only below len, so usize::MAX cannot wrap back into the slice.
fn sliceEndpoint(self: *FnLowerer, pair: Val, field: typeck.FieldLoc, len: ValueId, first: bool) !ValueId {
    const elem = self.tctx.boundElem(field.ty) orelse return error.UnsupportedConstruct;
    const b = &self.b;
    const zero = try b.constU64(0);
    const open = if (first) zero else len;
    if (elem != typeck.TY_USIZE) return error.UnsupportedConstruct;
    const tag = try b.load64(pair.val, field.offset);
    const value = try b.load64(pair.val, field.offset + 8);
    const unbounded = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(FnLowerer.BoundTag.Unbounded)));
    const advance = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(if (first) FnLowerer.BoundTag.Excluded else FnLowerer.BoundTag.Included)));
    const within = try b.cmp(.cmp_ult, value, len);
    const next = try b.select(.u64, within, try b.add(value, try b.select(.u64, within, try b.constU64(1), zero)), try b.constU64(std.math.maxInt(u64)));
    return b.select(.u64, unbounded, open, try b.select(.u64, advance, next, value));
}

/// Indexing and get share element strides and bounds. Only indexing traps.
pub fn sliceAccess(self: *FnLowerer, base: Val, index: NodeIndex, bounds: ?union(enum) { pair: [2]ValueId, range: Val }, mode: AccessMode) anyerror!Val {
    const mutable = mode.isMutable();
    const ty = self.tctx.derefAll(base.ty);
    const is_string = ty == typeck.TY_STR or (ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[ty] == .string_ty or
            (self.tctx.types.items(.tag)[ty] == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR)));
    var ptr = base.val;
    var len = base.len;
    var elem = self.tctx.sliceElemType(base.ty) orelse typeck.TY_U8;
    if (base.kind != .slice) {
        switch (self.tctx.types.items(.tag)[ty]) {
            .array => {
                elem = self.tctx.types.items(.a)[ty];
                len = try self.b.constU64(self.tctx.types.items(.b)[ty]);
            },
            .vec_ty, .string_ty => {
                if (!is_string) elem = self.tctx.types.items(.a)[ty];
                ptr = try self.b.load64(base.val, 0);
                len = try self.b.load64(base.val, 8);
            },
            .cow_ty => {
                if (mutable) return error.UnsupportedConstruct;
                const view = try self.coerceToByteSlice(base);
                if (!is_string) elem = self.tctx.sliceElemType(view.ty) orelse typeck.TY_U8;
                ptr = view.val;
                len = view.len;
            },
            else => return error.UnsupportedConstruct,
        }
    }
    const nodes = self.ast().nodes;
    var start: ValueId = undefined;
    var end: ValueId = undefined;
    var inclusive = false;
    if (bounds != null and bounds.? == .pair) {
        start = bounds.?.pair[0];
        end = bounds.?.pair[1];
    } else if (bounds == null and nodes.items(.tag)[index] == .expr_range) {
        const lo = nodes.items(.lhs)[index];
        const hi = nodes.items(.rhs)[index];
        start = if (lo == parser.null_node) try self.b.constU64(0) else try self.toScalar(try self.lowerExpr(lo));
        end = if (hi == parser.null_node) len else try self.toScalar(try self.lowerExpr(hi));
        inclusive = self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[index]] == .dot_dot_eq;
    } else {
        const idx = if (bounds) |given| given.range else if (nodes.items(.tag)[index] == .expr_tuple) blk: {
            const bound = try self.tctx.internBound(self.gpa, self.ws, typeck.TY_USIZE);
            break :blk try self.lowerExprWithHint(index, try self.tctx.internTuple(self.gpa, &.{ bound, bound }));
        } else try self.lowerExpr(index);
        if (idx.ty < self.tctx.types.len and self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
            const shape = self.tctx.rangeKind(idx.ty);
            start = if (shape.hasStart()) try self.b.load64(idx.val, 0) else try self.b.constU64(0);
            end = if (shape.hasEnd()) try self.b.load64(idx.val, self.tctx.rangeStride(idx.ty)) else len;
            inclusive = shape.isInclusive();
        } else if (idx.ty < self.tctx.types.len and self.tctx.types.items(.tag)[idx.ty] == .tuple and self.tctx.types.items(.b)[idx.ty] == 2) {
            start = try sliceEndpoint(self, idx, self.tupleField(idx.ty, 0) orelse return error.UnsupportedConstruct, len, true);
            end = try sliceEndpoint(self, idx, self.tupleField(idx.ty, 1) orelse return error.UnsupportedConstruct, len, false);
        } else {
            if (is_string) return error.UnsupportedConstruct;
            return elementAccess(self, .{ .slice = .{ .ptr = ptr, .len = len, .elem = elem } }, try self.toScalar(idx), mode);
        }
    }

    const address = try self.b.gep(ptr, start, @max(self.tctx.layoutOf(elem).size, 1));
    const within = try self.b.cmp(if (inclusive) .cmp_ult else .cmp_ule, end, len);
    // Advance only an in-bounds inclusive endpoint. In particular, get(..=usize::MAX)
    // must reject the range without wrapping its end to the first byte.
    const stop = if (inclusive) try self.b.add(end, try self.b.select(.u64, within, try self.b.constU64(1), try self.b.constU64(0))) else end;
    var ok = try self.b.bitAnd(within, try self.b.cmp(.cmp_ule, start, stop));
    if (is_string) {
        const begin_ok = try self.stringBoundary(ptr, len, start);
        const end_ok = try self.stringBoundary(ptr, len, stop);
        ok = try self.b.bitAnd(ok, try self.b.bitAnd(begin_ok, end_ok));
    }
    const inner = if (is_string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem);
    const result: Val = .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, inner, mutable), .val = address, .len = try self.b.sub(stop, start) };
    if (try mode.check(self, ok)) |valid| return optionalRef(self, result, valid);
    return result;
}

fn optionalRef(self: *FnLowerer, result: Val, ok: ValueId) !Val {
    const opt = try self.tctx.internOption(self.gpa, result.ty);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(opt).size, 8);
    try self.b.store64(slot, ok, 0);
    try self.emitStoreTyped(slot, 8, result.ty, result);
    return .{ .kind = .agg_ptr, .ty = opt, .val = slot };
}

// Preserve the slice descriptor through view conversions. A fresh iterator
// has no consumed prefix, and Cell<T> has the same layout as T.
pub fn lowerSliceConversion(self: *FnLowerer, recv: NodeIndex, name: []const u8, hint: TypeId) anyerror!?Val {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const eql = std.mem.eql;
    if (eql(u8, name, "as_slice_of_cells") and tags[recv] == .expr_call and a.callArgs(recv).len == 1) {
        const callee = lhs[recv];
        if (tags[callee] != .expr_path) return null;
        const path = self.collectPathSegments(lhs[callee], a.nodes.items(.rhs)[callee]);
        if (path.len < 2 or !eql(u8, self.tokSlice(path.toks[path.len - 2]), "Cell") or
            !eql(u8, self.tokSlice(path.toks[path.len - 1]), "from_mut") or try self.scopedOwner(path) != null) return null;
        var slice = try self.lowerExpr(a.callArgs(recv)[0]);
        if (slice.kind != .slice or self.tctx.types.items(.tag)[slice.ty] != .ref_mut) return error.UnsupportedConstruct;
        const elem = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
        const cell = try self.tctx.internCell(self.gpa, elem, false);
        slice.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, cell), false);
        return slice;
    }
    if (tags[recv] != .expr_method_call or a.methodCallArgs(recv).len != 0) return null;
    const method = self.tokSlice(a.nodes.items(.main_tok)[recv]);
    if (eql(u8, name, "unwrap_or_default") and eql(u8, method, "try_into") and self.tctx.types.items(.tag)[hint] == .array) {
        const result = try self.lowerExprWithHint(recv, try self.tctx.internResult(self.gpa, hint, typeck.TY_ERROR));
        if (self.tctx.types.items(.tag)[result.ty] != .result_ty) return error.UnsupportedConstruct;
        return try self.lowerUnwrapOr(result.val, result.ty, .default);
    }
    if (eql(u8, name, "as_slice") and @import("../call/registry.zig").operation(method) == .iter) {
        if (try self.hintReceiverType(lhs[recv], &.{}, recv)) |ty| {
            if (self.tctx.structNameSym(self.tctx.derefAll(ty)) != null) return null;
        }
        const iter = try self.lowerExpr(recv);
        const spec = self.iterators.get(iter.val) orelse return error.UnsupportedConstruct;
        if (spec.mode != .elements or spec.last != null or spec.builtin != .none) return error.UnsupportedConstruct;
        return try self.coerceToByteSlice(spec.source);
    }
    return null;
}

pub const AccessMode = enum {
    checked,
    checked_mut,
    optional,
    optional_mut,
    unchecked,
    unchecked_mut,

    fn isMutable(mode: AccessMode) bool {
        return switch (mode) {
            .checked, .optional, .unchecked => false,
            .checked_mut, .optional_mut, .unchecked_mut => true,
        };
    }

    // A predicate survives only when it becomes the Option discriminant.
    fn check(mode: AccessMode, self: *FnLowerer, valid: ValueId) !?ValueId {
        switch (mode) {
            .checked, .checked_mut => try self.emitBoundsCheck(valid),
            .optional, .optional_mut => return valid,
            .unchecked, .unchecked_mut => {},
        }
        return null;
    }
};

const Elements = union(enum) {
    slice: struct { ptr: ValueId, len: ValueId, elem: TypeId },
    deque: Val,
};

/// Test the logical index before translating it to a physical deque slot.
pub fn elementAccess(self: *FnLowerer, elements: Elements, index: ValueId, mode: AccessMode) anyerror!Val {
    const len = switch (elements) {
        .slice => |view| view.len,
        .deque => |deque| try self.b.load64(deque.val, 8),
    };
    const predicate = try mode.check(self, try self.b.cmp(.cmp_ult, index, len));
    const elem = switch (elements) {
        .slice => |view| view.elem,
        .deque => |deque| self.bufferElem(deque.ty),
    };
    const address = switch (elements) {
        .slice => |view| try self.b.gep(view.ptr, index, @max(self.tctx.layoutOf(elem).size, 1)),
        .deque => |deque| try self.dequePtr(deque, index),
    };
    const result: Val = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, mode.isMutable()), .val = address };
    if (predicate) |valid| return optionalRef(self, result, valid);
    return result;
}
