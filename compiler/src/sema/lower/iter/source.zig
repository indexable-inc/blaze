const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const VarId = root.VarId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const IterSpec = @import("state.zig").IterSpec;
const recoverIterator = @import("method.zig").recoverIterator;

pub fn iteratorCounter(self: *FnLowerer) !VarId {
    const id = self.allocVarId();
    try self.b.writeVar(id, self.b.current_block, try self.b.constU64(0));
    return id;
}

// Keep the remaining slice in the Vec prefix and preserve the allocation base.
pub fn vecIntoIter(self: *FnLowerer, vec: Val, elem: TypeId) !Val {
    const slot = try self.emitEntryAlloca(32, 8);
    try self.emitCopyBytes(slot, vec.val, 24);
    try self.b.store64(slot, try self.b.load64(vec.val, 0), 24);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internVecIter(self.gpa, elem), .val = slot };
}

pub fn isArgs(self: *FnLowerer, ty: TypeId) bool {
    return self.out.args_iter_ty == ty or self.out.args_os_iter_ty == ty;
}

pub fn argsItem(self: *FnLowerer, ty: TypeId) !TypeId {
    return if (self.out.args_os_iter_ty == ty)
        try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"))
    else
        try self.tctx.internString(self.gpa);
}

pub fn argsNext(self: *FnLowerer, recv: Val) !Val {
    const elem = try self.argsItem(self.tctx.derefAll(recv.ty));
    const slot = try self.emitEntryAlloca(32, 8);
    _ = try self.b.call(try self.helper(.args_next), .void, &.{ slot, recv.val });
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, elem), .val = slot };
}

pub const StoredIterator = enum { chars, char_indices, peekable };

pub fn storedIterator(self: *FnLowerer, ty: TypeId) ?StoredIterator {
    const sym = self.tctx.structNameSym(ty) orelse return null;
    const repr = self.ws.interner.get(sym);
    if (std.mem.eql(u8, repr, "$std::str::Chars")) return .chars;
    if (std.mem.eql(u8, repr, "$std::str::CharIndices")) return .char_indices;
    if (std.mem.eql(u8, repr, "$std::iter::Peekable")) return .peekable;
    return null;
}

pub fn charsAsStr(self: *FnLowerer, recv: Val) anyerror!Val {
    const b = &self.b;
    const pos = try b.load64(recv.val, 16);
    return .{
        .kind = .slice,
        .ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false),
        .val = try b.gep(try b.load64(recv.val, 0), pos, 1),
        .len = try b.sub(try b.load64(recv.val, 8), pos),
    };
}

pub fn charsNext(self: *FnLowerer, recv: Val, reverse: bool, with_index: bool) anyerror!Val {
    const b = &self.b;
    const item_ty = if (with_index)
        try self.tctx.internTuple(self.gpa, &.{ typeck.TY_USIZE, typeck.TY_CHAR })
    else
        typeck.TY_CHAR;
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, item_ty));
    const pos = try b.load64(recv.val, 16);
    const decode = try b.createBlock();
    const done = try b.createBlock();
    const end = try b.load64(recv.val, 8);
    try b.branch(try b.cmp(.cmp_ult, pos, end), decode, done);
    b.switchToBlock(decode);
    try b.sealBlock(decode);
    const ptr = try b.load64(recv.val, 0);
    var start = pos;
    if (reverse) {
        start = try b.sub(end, try b.constU64(1));
        // A UTF-8 scalar has at most three trailing continuation bytes.
        for (0..3) |_| {
            const byte = try b.load8(try b.gep(ptr, start, 1), 0);
            const continuation = try b.cmp(.cmp_eq, try b.bitAnd(byte, try b.constU64(0xc0)), try b.constU64(0x80));
            start = try b.sub(start, continuation);
        }
        try b.store64(recv.val, start, 8);
    }
    const scalar = try self.readScalarAt(try b.gep(ptr, start, 1));
    if (!reverse) try b.store64(recv.val, try b.add(pos, scalar.width), 16);
    try b.store64(result.val, try b.constU64(1), 0);
    if (with_index) {
        const pair = try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = start }, scalar.ch);
        try self.emitStoreTyped(result.val, 8, item_ty, pair);
    } else {
        try self.emitStoreTyped(result.val, 8, typeck.TY_CHAR, scalar.ch);
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn iteratorNextMethod(self: *FnLowerer, ty: TypeId) ?ItemId {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const trait = self.ws.interner.lookup("Iterator") orelse return null;
    const next = self.ws.interner.lookup("next") orelse return null;
    return self.lookupTraitMethod(ty, owner, trait, next);
}

pub fn iteratorSource(self: *FnLowerer, recv: Val, borrow: bool) !?IterSpec {
    const ty = self.tctx.derefAll(recv.ty);
    if (ty >= self.tctx.types.len) return null;
    if (recoverIterator(self, ty)) |local| return local;
    if (self.tctx.dynIteratorItem(self.ws, recv.ty)) |item| return .{ .source = recv, .builtin = .{ .dyn_iter = item }, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() };
    var source = recv;
    var full_span: ?VarId = null;
    var unbounded = false;
    if (self.isArgs(ty)) return .{ .source = recv, .builtin = .argv, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() };
    var next_fn: ?ItemId = null;
    if (recv.kind != .slice) {
        switch (self.tctx.types.items(.tag)[ty]) {
            .read_dir_ty => return .{ .source = recv, .builtin = .directory, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() },
            .range_ty => range: {
                const shape = self.tctx.rangeKind(ty);
                if (!shape.hasStart()) return null;
                const elem = self.tctx.types.items(.a)[ty];
                if (!shape.hasEnd()) {
                    unbounded = true;
                    if (!self.tctx.isInt128(elem)) source.val = try self.b.load64(recv.val, 0);
                    source.len = try self.b.constU64(std.math.maxInt(u64));
                    break :range;
                }
                if (elem == typeck.TY_U128 or elem == typeck.TY_I128) {
                    const lo = try self.emitLoadTyped(recv.val, 0, elem);
                    const hi = try self.emitLoadTyped(recv.val, 16, elem);
                    const ordered = (try self.wideBinary(.lt_eq, lo, hi)).val;
                    const distance = try self.wideBinary(.minus, hi, lo);
                    const length = if (shape.isInclusive()) try self.wideBinary(.plus, distance, try self.const128(elem, 1)) else distance;
                    // The iteration cursor measures a machine-word offset from the full base.
                    const zero = try self.b.constU64(0);
                    const fits = try self.b.cmp(.cmp_eq, length.len, zero);
                    const valid = if (shape.isInclusive()) try self.b.bitAnd(fits, try self.b.cmp(.cmp_ne, length.val, zero)) else fits;
                    try self.emitBoundsCheck(try self.b.bitOr(valid, try self.b.cmp(.cmp_eq, ordered, zero)));
                    source.len = try self.b.select(.u64, ordered, length.val, zero);
                    break :range;
                }
                const lo = try self.b.load64(recv.val, 0);
                const hi = try self.b.load64(recv.val, 8);
                const signed = self.tctx.isSigned(self.tctx.types.items(.a)[ty]);
                const ordered = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo, hi);
                const distance = try self.b.sub(hi, lo);
                const length = if (shape.isInclusive()) try self.b.add(distance, try self.b.constU64(1)) else distance;
                if (shape.isInclusive()) {
                    full_span = self.allocVarId();
                    const wrapped = try self.b.cmp(.cmp_eq, length, try self.b.constU64(0));
                    try self.b.writeVar(full_span.?, self.b.current_block, try self.b.bitAnd(ordered, wrapped));
                }
                source.val = lo;
                source.len = try self.b.select(.u64, ordered, length, try self.b.constU64(0));
            },
            .option_ty => {
                // The discriminant is the length of the zero-or-one payload sequence.
                source.len = try self.b.load64(recv.val, 0);
                source.val = try self.b.gep(recv.val, try self.b.constU64(8), 1);
            },
            .array => source.len = try self.b.constU64(self.tctx.types.items(.b)[ty]),
            .vec_ty, .map_ty, .set_ty => {
                source.len = try self.b.load64(recv.val, 8);
                // Keep the ring header for logical indexing in either direction.
                if (!self.isDeque(ty)) source.val = try self.b.load64(recv.val, 0);
            },
            .struct_ty, .enum_ty => {
                if (borrow) return null;
                if (self.storedIterator(ty)) |kind| return .{
                    .source = .{ .kind = .agg_ptr, .ty = ty, .val = recv.val },
                    .builtin = switch (kind) {
                        .chars => .chars,
                        .char_indices => .char_indices,
                        .peekable => .peekable,
                    },
                    .index = try self.iteratorCounter(),
                    .end = try self.iteratorCounter(),
                };
                next_fn = self.iteratorNextMethod(ty) orelse blk: {
                    const owner = self.tctx.structNameSym(ty) orelse return null;
                    const next = self.ws.interner.lookup("next") orelse return null;
                    break :blk self.lookupReceiverMethod(ty, owner, next) orelse return null;
                };
                // Keep borrowed receivers intact. An owned scalar enum needs
                // one address for the entire loop, not a fresh copy per poll.
                if (recv.ty == ty and recv.kind == .scalar) {
                    const layout = self.tctx.layoutOf(ty);
                    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                    try self.emitStoreTyped(slot, 0, ty, recv);
                    source = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = slot };
                }
            },
            else => return null,
        }
    }
    const end = self.allocVarId();
    if (next_fn == null) try self.b.writeVar(end, self.b.current_block, source.len);
    const owned_cursor = self.tctx.types.items(.tag)[recv.ty] == .box_ty and
        self.tctx.types.items(.tag)[ty] == .vec_ty and self.tctx.types.items(.b)[ty] == 1;
    return .{
        .source = source,
        .full_span = full_span,
        .unbounded = unbounded,
        .end = end,
        .index = try self.iteratorCounter(),
        .builtin = if (next_fn) |method| .{ .custom = method } else .none,
        .borrow = borrow or (ty != recv.ty and !owned_cursor) or recv.kind == .slice,
        // IntoIterator preserves &mut, while .iter() takes a shared reborrow.
        .mutable = !borrow and self.tctx.types.items(.tag)[recv.ty] == .ref_mut,
    };
}

pub fn pollIterator(self: *FnLowerer, spec: IterSpec) anyerror!Val {
    const sequence = spec.source;
    return switch (spec.builtin) {
        .dyn_iter => |item| blk: {
            const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, item));
            const shift = try self.b.constU64(32);
            const delta = try self.b.asr(try self.b.shl(try self.b.load32(sequence.len, 0), shift), shift);
            const addr = try self.b.gep(sequence.len, delta, 1);
            _ = try self.b.callIndirect(addr, .void, &.{ result.val, sequence.val });
            break :blk result;
        },
        .repeat, .repeat_with, .from_fn, .path_ancestors => unreachable,
        .chars => try self.charsNext(sequence, spec.reverse, false),
        .char_indices => try self.charsNext(sequence, spec.reverse, true),
        .peekable, .local_peek => try self.peekOperation(spec, "next", &.{}),
        .directory => try self.readDirNext(sequence),
        .argv => try self.argsNext(sequence),
        .causes => try self.nextCause(spec),
        .chain => |rhs| try self.chainNext(spec, rhs),
        .buf_lines => |reader| try self.bufLinesNext(reader.ptr, reader.kind),
        .none => return error.UnsupportedConstruct,
        .custom => |next| blk: {
            const ty = self.tctx.derefAll(sequence.ty);
            const method = if (spec.reverse)
                self.lookupTraitMethod(ty, self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct, self.ws.interner.lookup("DoubleEndedIterator") orelse return error.UnsupportedConstruct, self.ws.interner.lookup("next_back") orelse return error.UnsupportedConstruct)
            else
                next;
            break :blk try self.emitGenericItemCall(method orelse return error.UnsupportedConstruct, ty, sequence, &.{}, null, typeck.TY_ERROR);
        },
    };
}

pub fn peekOperation(self: *FnLowerer, spec: IterSpec, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const local = spec.builtin == .local_peek;
    const cursor = spec.source;
    const expected = if (std.mem.eql(u8, name, "next_if_eq")) try self.lowerExpr(args[0]) else null;
    const flag = if (local) 0 else (self.tctx.lookupStructFieldByIndex(cursor.ty, 1) orelse return error.UnsupportedConstruct).offset;
    const stored = if (local) null else blk: {
        const field = self.tctx.lookupStructFieldByIndex(cursor.ty, 2) orelse return error.UnsupportedConstruct;
        break :blk try self.emitLoadTyped(cursor.val, field.offset, field.ty);
    };
    const full = if (local) try b.readVar(spec.index, b.current_block) else try b.load64(cursor.val, flag);
    const fill = try b.createBlock();
    const ready = try b.createBlock();
    try b.branch(full, ready, fill);
    b.switchToBlock(fill);
    try b.sealBlock(fill);
    const next = if (local) blk: {
        const inner = self.iterators.get(cursor.val) orelse return error.UnsupportedConstruct;
        break :blk try self.consumeIterator(inner, .next, typeck.TY_ERROR);
    } else blk: {
        const field = self.tctx.lookupStructFieldByIndex(cursor.ty, 0) orelse return error.UnsupportedConstruct;
        const value = try self.emitLoadTyped(cursor.val, field.offset, field.ty);
        const inner = try self.forIterator(value);
        if (self.tctx.types.items(.tag)[self.tctx.derefAll(value.ty)] != .range_ty)
            break :blk try self.pollIterator(inner);
        // Range's lower bound is its persistent cursor. Advance only for Some.
        const opt = try self.consumeIterator(inner, .next, typeck.TY_ERROR);
        try b.store64(value.val, try b.add(inner.source.val, try b.load64(opt.val, 0)), 0);
        break :blk opt;
    };
    const cache = stored orelse blk: {
        const upstream = self.iterators.getPtr(cursor.val) orelse return error.UnsupportedConstruct;
        if (upstream.peek_slot == null) {
            const layout = self.tctx.layoutOf(next.ty);
            upstream.peek_slot = .{ .kind = .agg_ptr, .ty = next.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
        }
        break :blk upstream.peek_slot.?;
    };
    if (cache.ty != next.ty) return error.UnsupportedConstruct;
    try self.emitStoreTyped(cache.val, 0, cache.ty, next);
    const one = try b.constU64(1);
    if (local) try b.writeVar(spec.index, b.current_block, one) else try b.store64(cursor.val, one, flag);
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);

    const present = try b.load64(cache.val, 0);
    const item = self.tctx.types.items(.a)[cache.ty];
    const mutable = std.mem.eql(u8, name, "peek_mut");
    const reference = Val{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, item, mutable),
        .val = try b.gep(cache.val, try b.constU64(8), 1),
    };
    if (mutable or std.mem.eql(u8, name, "peek")) {
        const result = try self.emitOptionSome(reference, typeck.TY_ERROR);
        try b.store64(result.val, present, 0);
        return result;
    }

    const result = try self.emitOptionNone(cache.ty);
    const done = try b.createBlock();
    if (args.len != 0) {
        const check = try b.createBlock();
        const take = try b.createBlock();
        try b.branch(present, check, take);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const accept = if (expected) |value|
            try self.emitGenericEq(reference, value)
        else
            try self.toScalar(try self.invokeInlineCallable(args[0], reference, typeck.TY_BOOL));
        try b.branch(accept, take, done);
        b.switchToBlock(take);
        try b.sealBlock(take);
    }
    try self.emitStoreTyped(result.val, 0, cache.ty, cache);
    const zero = try b.constU64(0);
    // Invalidate the moved payload before a subsequent structural clone.
    try b.store64(cache.val, zero, 0);
    if (local) try b.writeVar(spec.index, b.current_block, zero) else try b.store64(cursor.val, zero, flag);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}
