const root = @import("../../lower.zig");
const sysroot_loader = @import("../../sysroot_loader.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn orderedKey(self: *FnLowerer, key: Val) !Val {
    var v = try self.loadThroughRefs(key);
    if (v.kind == .agg_ptr) switch (self.tctx.types.items(.tag)[v.ty]) {
        .struct_ty, .tuple, .option_ty, .result_ty => return v,
        .enum_ty => return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(v.val, 0) },
        .string_ty => v = if (v.ty == try self.pathBufType()) try self.borrowedPath(v) else try self.coerceToByteSlice(v),
        .vec_ty, .array, .cow_ty => v = try self.coerceToByteSlice(v),
        else => return error.UnsupportedConstruct,
    };
    return v;
}

pub const KeyOrder = struct { less: ValueId, equal: ValueId };

pub fn selectExtremum(self: *FnLowerer, lhs: Val, rhs: Val, minimum: bool) anyerror!Val {
    const less = try self.emitGenericLt(rhs, lhs);
    const a = if (minimum) rhs else lhs;
    const b = if (minimum) lhs else rhs;
    var result = lhs;
    result.val = try self.b.select(.u64, less, a.val, b.val);
    if (lhs.kind == .slice or lhs.kind == .int128)
        result.len = try self.b.select(.u64, less, a.len, b.len);
    return result;
}

pub fn emitGenericLt(self: *FnLowerer, lv: Val, rv: Val) anyerror!ValueId {
    return (try self.compareKeys(lv, rv)).less;
}

pub fn orderingCode(name: []const u8) ?u64 {
    if (std.mem.eql(u8, name, "Less")) return std.math.maxInt(u64);
    if (std.mem.eql(u8, name, "Equal")) return 0;
    if (std.mem.eql(u8, name, "Greater")) return 1;
    return null;
}

pub fn orderingValue(self: *FnLowerer, order: KeyOrder) !Val {
    const b = &self.b;
    const non_less = try b.select(.u64, order.equal, try b.constU64(0), try b.constU64(1));
    return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try b.select(.u64, order.less, try b.constU64(std.math.maxInt(u64)), non_less) };
}

pub fn compareValues(self: *FnLowerer, lhs: Val, rhs: Val, partial: bool) anyerror!Val {
    const order = try self.compareKeys(lhs, rhs);
    const b = &self.b;
    const result = try self.orderingValue(order);
    if (!partial) return result;
    // Nested NaNs can make all three relations false.
    const greater = try self.emitGenericLt(rhs, lhs);
    const option = try self.emitOptionSome(result, typeck.TY_ERROR);
    try b.store64(option.val, try b.bitOr(try b.bitOr(order.less, order.equal), greater), 0);
    return option;
}

// Carry equality alongside less-than so nested keys are traversed only once.
pub fn compareKeys(self: *FnLowerer, lhs: Val, rhs: Val) anyerror!KeyOrder {
    return self.compareKeyFields(lhs, rhs, 0);
}

pub fn compareKeyFields(self: *FnLowerer, lhs: Val, rhs: Val, depth: u8) anyerror!KeyOrder {
    if (depth == 64) return error.UnsupportedConstruct;
    const x = try self.orderedKey(lhs);
    const y = try self.orderedKey(rhs);
    if (self.tctx.isPathRef(x.ty) and self.tctx.isPathRef(y.ty))
        return self.comparePaths(x, y, depth);
    const b = &self.b;
    if (x.kind != y.kind) return error.UnsupportedConstruct;
    if (x.kind == .agg_ptr) {
        const tag = self.tctx.types.items(.tag)[x.ty];
        const y_tag = self.tctx.types.items(.tag)[y.ty];
        if (x.ty != y.ty and !((tag == .option_ty or tag == .result_ty) and y_tag == tag)) return error.UnsupportedConstruct;
        const finished = try b.createBlock();
        const field_less = self.allocVarId();
        const field_equal = self.allocVarId();
        if (tag == .option_ty or tag == .result_ty) {
            // None < Some and Ok < Err follow discriminant order. Only
            // inspect a payload when both operands have that variant.
            const left = try b.load64(x.val, 0);
            const right = try b.load64(y.val, 0);
            const same = try b.cmp(.cmp_eq, left, right);
            try b.writeVar(field_less, b.current_block, try b.cmp(.cmp_ult, left, right));
            try b.writeVar(field_equal, b.current_block, same);
            const count: usize = if (tag == .option_ty) 1 else 2;
            for (0..count) |i| {
                const x_ty = if (i == 0) self.tctx.types.items(.a)[x.ty] else self.tctx.types.items(.b)[x.ty];
                const y_ty = if (i == 0) self.tctx.types.items(.a)[y.ty] else self.tctx.types.items(.b)[y.ty];
                if (x_ty == typeck.TY_VOID and y_ty == typeck.TY_VOID) continue;
                if (x_ty == typeck.TY_VOID or y_ty == typeck.TY_VOID) return error.UnsupportedConstruct;
                const discr = try b.constU64(if (tag == .option_ty) 1 else i);
                const active = try b.createBlock();
                const next = try b.createBlock();
                try b.branch(try b.bitAnd(same, try b.cmp(.cmp_eq, left, discr)), active, next);
                b.switchToBlock(active);
                try b.sealBlock(active);
                const a = try self.emitLoadTyped(x.val, 8, x_ty);
                const d = try self.emitLoadTyped(y.val, 8, y_ty);
                const part = try self.compareKeyFields(a, d, depth + 1);
                try b.writeVar(field_less, b.current_block, part.less);
                try b.writeVar(field_equal, b.current_block, part.equal);
                try b.jump(finished);
                b.switchToBlock(next);
                try b.sealBlock(next);
            }
            try b.jump(finished);
            b.switchToBlock(finished);
            try b.sealBlock(finished);
            return .{ .less = try b.readVar(field_less, finished), .equal = try b.readVar(field_equal, finished) };
        }
        var field_idx: u32 = 0;
        while (self.tctx.lookupStructFieldByIndex(x.ty, field_idx) orelse self.tupleField(x.ty, field_idx)) |field| : (field_idx += 1) {
            const lhs_field = try self.emitLoadTyped(x.val, field.offset, field.ty);
            const rhs_field = try self.emitLoadTyped(y.val, field.offset, field.ty);
            const order = try self.compareKeyFields(lhs_field, rhs_field, depth + 1);
            try b.writeVar(field_less, b.current_block, order.less);
            try b.writeVar(field_equal, b.current_block, order.equal);
            const next = try b.createBlock();
            try b.branch(order.equal, next, finished);
            b.switchToBlock(next);
            try b.sealBlock(next);
        }
        try b.writeVar(field_less, b.current_block, try b.constU64(0));
        try b.writeVar(field_equal, b.current_block, try b.constU64(1));
        try b.jump(finished);
        b.switchToBlock(finished);
        try b.sealBlock(finished);
        return .{ .less = try b.readVar(field_less, finished), .equal = try b.readVar(field_equal, finished) };
    }
    if (x.kind == .int128) return .{
        .less = (try self.wideBinary(.lt, x, y)).val,
        .equal = (try self.wideBinary(.eq_eq, x, y)).val,
    };
    if (x.kind == .scalar) {
        if (self.tctx.isFloat(x.ty)) return .{
            .less = try b.cmp(.fcmp_lt, x.val, y.val),
            .equal = try b.cmp(.fcmp_eq, x.val, y.val),
        };
        // Unsuffixed integer bounds can still carry the u64 default.
        // Range containment reverses the operands at the upper bound,
        // so either operand must supply the signed ordering.
        const signed = self.tctx.isSigned(x.ty) or self.tctx.isSigned(y.ty);
        const a = if (signed) try self.signExtendFromType(x.val, x.ty) else x.val;
        const d = if (signed) try self.signExtendFromType(y.val, y.ty) else y.val;
        return .{ .less = try b.cmp(if (signed) .cmp_lt else .cmp_ult, a, d), .equal = try b.cmp(.cmp_eq, a, d) };
    }
    if (x.kind != .slice) return error.UnsupportedConstruct;

    // The first unequal element decides order. Equal prefixes compare by length.
    const index = try self.iteratorCounter();
    const less = self.allocVarId();
    const equal = self.allocVarId();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(index, header);
    try b.writeVar(less, header, try b.cmp(.cmp_ult, x.len, y.len));
    try b.writeVar(equal, header, try b.cmp(.cmp_eq, x.len, y.len));
    try b.branch(try b.bitAnd(try b.cmp(.cmp_ult, i, x.len), try b.cmp(.cmp_ult, i, y.len)), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const elem = self.tctx.sliceElemType(x.ty) orelse typeck.TY_U8;
    if (elem != (self.tctx.sliceElemType(y.ty) orelse typeck.TY_U8)) return error.UnsupportedConstruct;
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const a = try self.emitLoadTyped(try b.gep(x.val, i, stride), 0, elem);
    const d = try self.emitLoadTyped(try b.gep(y.val, i, stride), 0, elem);
    const part = try self.compareKeyFields(a, d, depth + 1);
    try b.writeVar(less, b.current_block, part.less);
    try b.writeVar(equal, b.current_block, part.equal);
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.branch(part.equal, header, done);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .less = try b.readVar(less, done), .equal = try b.readVar(equal, done) };
}

pub const Compaction = union(enum) {
    retain: struct { predicate: NodeIndex, mutable: bool },
    dedup: SequenceComparison,
};

pub fn compactSequence(self: *FnLowerer, seq: Val, elem: TypeId, vec: ?ValueId, operation: Compaction) anyerror!Val {
    const b = &self.b;
    const layout = self.tctx.layoutOf(elem);
    const stride = @max(1, layout.size);
    const one = try b.constU64(1);
    const first = if (operation == .retain)
        try b.constU64(0)
    else
        try b.select(.u64, try b.cmp(.cmp_ult, seq.len, one), seq.len, one);
    const read = self.allocVarId();
    const kept = self.allocVarId();
    const header = try b.createBlock();
    const check = try b.createBlock();
    const keep = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(read, b.current_block, first);
    try b.writeVar(kept, b.current_block, first);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(read, header);
    const n = try b.readVar(kept, header);
    try b.branch(try b.cmp(.cmp_ult, i, seq.len), check, done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const deque = self.isDeque(seq.ty);
    const elem_src = if (deque) try self.dequePtr(seq, i) else try b.gep(seq.val, i, stride);
    const discard = if (vec != null and self.mayNeedDrop(elem)) try b.createBlock() else next;
    if (operation == .retain) {
        const filter = operation.retain;
        const result = if (self.tctx.types.items(.tag)[seq.ty] == .map_ty) blk: {
            const key = self.tctx.types.items(.a)[seq.ty];
            const value = self.tctx.types.items(.b)[seq.ty];
            const field = self.tupleField(elem, 1) orelse return error.UnsupportedConstruct;
            const ptr = try b.gep(elem_src, try b.constU64(field.offset), 1);
            break :blk try self.invokeInlineCallableArgs(filter.predicate, &.{
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, key, false), .val = elem_src },
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, value, true), .val = ptr },
            }, typeck.TY_BOOL);
        } else try self.invokeInlineCallable(filter.predicate, .{
            .kind = .scalar,
            .ty = try self.tctx.internRef(self.gpa, elem, filter.mutable),
            .val = elem_src,
        }, typeck.TY_BOOL);
        if (result.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
        try b.branch(try self.toScalar(result), keep, discard);
    } else {
        const comparison = operation.dedup;
        const prev = try b.gep(seq.val, try b.sub(n, one), stride);
        const ref = try self.tctx.internRef(self.gpa, elem, true);
        const current = Val{ .kind = .scalar, .ty = ref, .val = elem_src };
        const previous = Val{ .kind = .scalar, .ty = ref, .val = prev };
        const equal = switch (comparison) {
            .natural => try self.emitGenericEq(try self.emitLoadTyped(elem_src, 0, elem), try self.emitLoadTyped(prev, 0, elem)),
            .key => |f| blk: {
                const a = try self.invokeInlineCallable(f, current, typeck.TY_ERROR);
                const b_key = try self.invokeInlineCallable(f, previous, typeck.TY_ERROR);
                break :blk try self.emitGenericEq(a, b_key);
            },
            .comparator => |f| blk: {
                const result = try self.invokeInlineCallableArgs(f, &.{ current, previous }, typeck.TY_BOOL);
                if (result.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
                break :blk try self.toScalar(result);
            },
        };
        try b.branch(equal, discard, keep);
    }
    if (discard != next) {
        b.switchToBlock(discard);
        try b.sealBlock(discard);
        try self.visitField(null, elem_src, 0, elem);
        try b.jump(next);
    }
    b.switchToBlock(keep);
    try b.sealBlock(keep);
    const move = try b.createBlock();
    const advance = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, i, n), advance, move);
    b.switchToBlock(move);
    try b.sealBlock(move);
    const dst = if (deque) try self.dequePtr(seq, n) else try b.gep(seq.val, n, stride);
    // Fixed storage still owns the suffix, so move displaced values there.
    if (vec == null) {
        const tmp = try self.emitEntryAlloca(stride, layout.@"align");
        try self.emitCopyBytes(tmp, dst, layout.size);
        try self.emitCopyBytes(dst, elem_src, layout.size);
        try self.emitCopyBytes(elem_src, tmp, layout.size);
    } else {
        try self.emitCopyBytes(dst, elem_src, layout.size);
    }
    try b.jump(advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    try b.writeVar(kept, advance, try b.add(n, one));
    try b.jump(next);
    b.switchToBlock(next);
    try b.sealBlock(next);
    try b.writeVar(read, next, try b.add(i, one));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (vec) |ptr| {
        try b.store64(ptr, n, 8);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    return .{ .kind = .slice, .ty = seq.ty, .val = seq.val, .len = n };
}

pub const SequenceComparison = union(enum) { natural, key: NodeIndex, comparator: NodeIndex };

fn emitCompareLess(self: *FnLowerer, a_ptr: ValueId, b_ptr: ValueId, elem: TypeId, ref: TypeId, order: SequenceComparison) anyerror!ValueId {
    const b = &self.b;
    const a_ref = Val{ .kind = .scalar, .ty = ref, .val = a_ptr };
    const b_ref = Val{ .kind = .scalar, .ty = ref, .val = b_ptr };
    return switch (order) {
        .natural => try self.emitGenericLt(try self.emitLoadTyped(a_ptr, 0, elem), try self.emitLoadTyped(b_ptr, 0, elem)),
        .key => |f| try self.emitGenericLt(
            try self.invokeInlineCallable(f, a_ref, typeck.TY_ERROR),
            try self.invokeInlineCallable(f, b_ref, typeck.TY_ERROR),
        ),
        .comparator => |f| blk: {
            const result = try self.invokeInlineCallableArgs(f, &.{ a_ref, b_ref }, typeck.TY_ORDERING);
            if (result.ty != typeck.TY_ORDERING) return error.UnsupportedConstruct;
            break :blk try b.cmp(.cmp_lt, try self.toScalar(result), try b.constU64(0));
        },
    };
}

pub fn emitSwapBytes(self: *FnLowerer, a_ptr: ValueId, b_ptr: ValueId, tmp: ValueId, stride: u32) anyerror!void {
    try self.emitCopyBytes(tmp, a_ptr, stride);
    try self.emitCopyBytes(a_ptr, b_ptr, stride);
    try self.emitCopyBytes(b_ptr, tmp, stride);
}

// Build from the last parent down, then extract maxima into the sorted suffix.
// Both phases share one sift loop and one element-sized scratch slot.
fn emitHeapSort(self: *FnLowerer, seq: Val, elem: TypeId, ref: TypeId, order: SequenceComparison, tmp: ValueId, stride: u32, done: @TypeOf(self.b.current_block)) anyerror!void {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const phase = try b.createBlock();
    const build = try b.createBlock();
    const check_end = try b.createBlock();
    const extract = try b.createBlock();
    const sift = try b.createBlock();
    const children = try b.createBlock();
    const siblings = try b.createBlock();
    const compare = try b.createBlock();
    const swap = try b.createBlock();
    const start_var = self.allocVarId();
    const end_var = self.allocVarId();
    const root_var = self.allocVarId();
    const child_var = self.allocVarId();
    try b.writeVar(start_var, b.current_block, try b.udiv(seq.len, two));
    try b.writeVar(end_var, b.current_block, seq.len);
    try b.jump(phase);

    b.switchToBlock(phase);
    const start = try b.readVar(start_var, phase);
    const end = try b.readVar(end_var, phase);
    try b.branch(try b.cmp(.cmp_eq, start, zero), check_end, build);

    b.switchToBlock(build);
    try b.sealBlock(build);
    const parent = try b.sub(start, one);
    try b.writeVar(start_var, build, parent);
    try b.writeVar(root_var, build, parent);
    try b.jump(sift);

    b.switchToBlock(check_end);
    try b.sealBlock(check_end);
    try b.branch(try b.cmp(.cmp_ult, one, end), extract, done);
    b.switchToBlock(extract);
    try b.sealBlock(extract);
    const last = try b.sub(end, one);
    try emitSwapBytes(self, seq.val, try b.gep(seq.val, last, stride), tmp, stride);
    try b.writeVar(end_var, b.current_block, last);
    try b.writeVar(root_var, b.current_block, zero);
    try b.jump(sift);

    b.switchToBlock(sift);
    const parent_index = try b.readVar(root_var, sift);
    const size = try b.readVar(end_var, sift);
    try b.branch(try b.cmp(.cmp_ult, parent_index, try b.udiv(size, two)), children, phase);

    b.switchToBlock(children);
    try b.sealBlock(children);
    const left = try b.add(try b.add(parent_index, parent_index), one);
    const right = try b.add(left, one);
    try b.writeVar(child_var, children, left);
    try b.branch(try b.cmp(.cmp_ult, right, size), siblings, compare);

    b.switchToBlock(siblings);
    try b.sealBlock(siblings);
    const left_ptr = try b.gep(seq.val, left, stride);
    const right_ptr = try b.gep(seq.val, right, stride);
    const larger = try emitCompareLess(self, left_ptr, right_ptr, elem, ref, order);
    try b.writeVar(child_var, b.current_block, try b.select(.u64, larger, right, left));
    try b.jump(compare);

    b.switchToBlock(compare);
    try b.sealBlock(compare);
    const child = try b.readVar(child_var, compare);
    const root_ptr = try b.gep(seq.val, parent_index, stride);
    const child_ptr = try b.gep(seq.val, child, stride);
    try b.branch(try emitCompareLess(self, root_ptr, child_ptr, elem, ref, order), swap, phase);

    b.switchToBlock(swap);
    try b.sealBlock(swap);
    try emitSwapBytes(self, root_ptr, child_ptr, tmp, stride);
    try b.writeVar(root_var, b.current_block, child);
    try b.jump(sift);
    try b.sealBlock(sift);
    try b.sealBlock(phase);
}

// Keep the exported lowering entry point. Heapsort can reorder equal keys.
pub fn insertionSort(self: *FnLowerer, seq: Val, elem: TypeId, order: SequenceComparison) anyerror!Val {
    if (order == .natural) {
        if (sysroot_loader.findSysrootCrate(self.ws)) |sysroot_crate| {
            // Keep lowering the sysroot itself independent of sort_slice.
            if (self.ws.files.items(.crate_id)[self.file_id] != sysroot_crate) {
                const sort_fn = sysroot_loader.findSysrootFn(self.ws, self.res, "collections/sort.bl", "sort_slice") orelse return error.MissingSysrootSortSlice;
                const mut_slice: Val = .{
                    .kind = .slice,
                    .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), true),
                    .val = seq.val,
                    .len = seq.len,
                };
                const callee = try root.ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, sort_fn, typeck.TY_ERROR, .{ elem, typeck.TY_ERROR, typeck.TY_ERROR, typeck.TY_ERROR });
                _ = try self.emitPreEvaluatedCall(callee, null, &.{mut_slice});
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
        }
    }

    const b = &self.b;
    const layout = self.tctx.layoutOf(elem);
    if (layout.size == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const stride = layout.size;
    const tmp = try self.emitEntryAlloca(stride, layout.@"align");
    const ref = try self.tctx.internRef(self.gpa, elem, false);
    const one = try b.constU64(1);
    const outer = try b.createBlock();
    const start = try b.createBlock();
    const inner = try b.createBlock();
    const check = try b.createBlock();
    const swap = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    const small = try b.createBlock();
    const heap = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, seq.len, try b.constU64(17)), small, heap);
    b.switchToBlock(heap);
    try b.sealBlock(heap);
    try emitHeapSort(self, seq, elem, ref, order, tmp, stride, done);

    b.switchToBlock(small);
    try b.sealBlock(small);
    const index = self.allocVarId();
    const cursor = self.allocVarId();
    try b.writeVar(index, b.current_block, one);
    try b.jump(outer);
    b.switchToBlock(outer);
    const i = try b.readVar(index, outer);
    try b.branch(try b.cmp(.cmp_ult, i, seq.len), start, done);
    b.switchToBlock(start);
    try b.sealBlock(start);
    try b.writeVar(cursor, start, i);
    try b.jump(inner);
    b.switchToBlock(inner);
    const j = try b.readVar(cursor, inner);
    try b.branch(try b.cmp(.cmp_eq, j, try b.constU64(0)), next, check);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const prev = try b.sub(j, one);
    const cur_ptr = try b.gep(seq.val, j, stride);
    const prev_ptr = try b.gep(seq.val, prev, stride);
    try b.branch(try emitCompareLess(self, cur_ptr, prev_ptr, elem, ref, order), swap, next);
    b.switchToBlock(swap);
    try b.sealBlock(swap);
    try emitSwapBytes(self, cur_ptr, prev_ptr, tmp, stride);
    try b.writeVar(cursor, b.current_block, prev);
    try b.jump(inner);
    try b.sealBlock(inner);
    b.switchToBlock(next);
    try b.sealBlock(next);
    try b.writeVar(index, next, try b.add(i, one));
    try b.jump(outer);
    try b.sealBlock(outer);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub const Search = enum {
    binary_search,
    binary_search_by,
    binary_search_by_key,
    partition_point,

    pub fn parse(name: []const u8, argc: usize) ?Search {
        const op = std.meta.stringToEnum(Search, name) orelse return null;
        const arity: usize = if (op == .binary_search_by_key) 2 else 1;
        return if (argc == arity) op else null;
    }
};

pub fn searchSorted(self: *FnLowerer, seq: Val, elem: TypeId, op: Search, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const target = switch (op) {
        .binary_search, .binary_search_by_key => try self.lowerExpr(args[0]),
        .binary_search_by, .partition_point => null,
    };
    const low = try self.iteratorCounter();
    const high = self.allocVarId();
    try b.writeVar(high, b.current_block, seq.len);
    const slot = if (op != .partition_point) try self.emitEntryAlloca(16, 8) else null;
    const one = try b.constU64(1);
    const zero = try b.constU64(0);
    if (slot) |ptr| try b.store64(ptr, one, 0);
    const header = try b.createBlock();
    const check = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const lo = try b.readVar(low, header);
    const hi = try b.readVar(high, header);
    try b.branch(try b.cmp(.cmp_ult, lo, hi), check, done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const mid = try b.add(lo, try b.lsr(try b.sub(hi, lo), one));
    const probe = Val{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, elem, false),
        .val = try b.gep(seq.val, mid, @max(1, self.tctx.layoutOf(elem).size)),
    };
    const order: KeyOrder = switch (op) {
        .binary_search => try self.compareKeys(probe, target.?),
        .binary_search_by_key => try self.compareKeys(try self.invokeInlineCallable(args[1], probe, typeck.TY_ERROR), target.?),
        .binary_search_by => blk: {
            const cmp = try self.invokeInlineCallable(args[0], probe, typeck.TY_ORDERING);
            if (cmp.ty != typeck.TY_ORDERING) return error.UnsupportedConstruct;
            const value = try self.toScalar(cmp);
            break :blk .{ .less = try b.cmp(.cmp_lt, value, zero), .equal = try b.cmp(.cmp_eq, value, zero) };
        },
        .partition_point => blk: {
            const pred = try self.invokeInlineCallable(args[0], probe, typeck.TY_BOOL);
            if (pred.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
            break :blk .{ .less = try self.toScalar(pred), .equal = zero };
        },
    };
    // Equality collapses [lo, hi) to [mid, mid), preserving the hit index.
    var next_lo = try b.select(.u64, order.less, try b.add(mid, one), lo);
    if (slot) |ptr| {
        next_lo = try b.select(.u64, order.equal, mid, next_lo);
        try b.store64(ptr, try b.select(.u64, order.equal, zero, one), 0);
    }
    try b.writeVar(low, b.current_block, next_lo);
    try b.writeVar(high, b.current_block, try b.select(.u64, order.less, hi, mid));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const result = slot orelse return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = lo };
    try b.store64(result, lo, 8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, typeck.TY_USIZE), .val = result };
}
