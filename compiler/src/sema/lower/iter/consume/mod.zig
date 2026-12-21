const root = @import("../../../lower.zig");
const typeck = root.typeck;
const TypeId = root.TypeId;
const BlockId = root.BlockId;
const NONE = root.NONE;
const Val = root.Val;
const Loop = @import("poll.zig").Loop;
const FnLowerer = root.FnLowerer;
const pair128 = FnLowerer.pair128;
const IterSpec = @import("../state.zig").IterSpec;
const Consumer = @import("../state.zig").Consumer;
const remainingItems = @import("../adapters.zig").remainingItems;

/// The early-exit edge and the slot it initializes must travel together.
const FallibleExit = struct {
    join: BlockId,
    output: Val,
};

pub fn consumeIterator(self: *FnLowerer, spec_in: IterSpec, consumer: Consumer, hint: TypeId) anyerror!Val {
    var spec = spec_in;
    // A user FromIterator may consume just a prefix. Keep the iterator lazy
    // and bind its local handle to the generic argument in the same frame.
    if (consumer == .collect and self.tctx.nominalSubst(hint) != null) {
        const owner = self.tctx.structNameSym(hint) orelse return error.UnsupportedConstruct;
        const trait = self.ws.interner.lookup("FromIterator") orelse return error.UnsupportedConstruct;
        const name = self.ws.interner.lookup("from_iter") orelse return error.UnsupportedConstruct;
        const method = self.lookupTraitMethod(hint, owner, trait, name) orelse return error.UnsupportedConstruct;
        const handle = try self.iteratorHandle(spec);
        var args: [4]TypeId = @splat(typeck.TY_ERROR);
        args[0] = handle.ty;
        const call = try root.resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, hint, args, @splat(0), true);
        return self.inlineIteratorCall(&call, null, &.{handle});
    }
    if (consumer == .count and spec.full_span != null and spec.last == null and !spec.cycle) {
        // A complete u64 domain cannot be counted in usize. Reject that
        // overflow immediately, without walking 2^64 elements.
        const full = try self.b.readVar(spec.full_span.?, self.b.current_block);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, full, try self.b.constU64(0)));
        const n = try remainingItems(self, spec);
        try self.b.writeVar(spec.index, self.b.current_block, try self.b.readVar(spec.end, self.b.current_block));
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = n };
    }
    // Give tuple expressions their field types before the map closure chooses a layout.
    const fallible_collect = consumer == .collect and hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .result_ty;
    const destination = switch (consumer) {
        .extend => |dest| dest.ty,
        .collect => if (fallible_collect) self.tctx.types.items(.a)[hint] else hint,
        .command_args, .min, .max, .min_by_key, .max_by_key, .fold, .next, .nth, .last, .count, .sum, .product, .any, .all, .find, .for_each, .position, .rposition, .body => typeck.TY_ERROR,
    };
    if (destination < self.tctx.types.len) switch (self.tctx.types.items(.tag)[destination]) {
        .vec_ty, .set_ty => {
            const elem = self.tctx.types.items(.a)[destination];
            if (fallible_collect) {
                spec.item_hint = try self.tctx.internResult(self.gpa, elem, self.tctx.types.items(.b)[hint]);
            } else if (elem != typeck.TY_ERROR) spec.item_hint = elem;
        },
        else => {},
    };
    if (consumer == .rposition) spec.reverse = !spec.reverse;
    if (spec.set_op != null and consumer != .count) return error.UnsupportedConstruct;
    if (consumer == .collect and self.tctx.isFatSlice(hint) and self.tctx.types.items(.tag)[hint] == .box_ty) {
        const owner = if (self.tctx.types.items(.b)[hint] == 0) "Box" else "Arc";
        const inner = self.tctx.derefType(hint);
        // Reuse String UTF-8 encoding and Vec item inference, then move the allocation.
        const elem = self.tctx.sliceElemType(hint) orelse return error.UnsupportedConstruct;
        const buffer_ty = if (inner == typeck.TY_STR)
            try self.tctx.internString(self.gpa)
        else
            try self.tctx.internVec(self.gpa, elem);
        const buffer = try self.consumeIterator(spec, .collect, buffer_ty);
        return self.boxSlice(buffer, owner, if (elem == typeck.TY_ERROR) typeck.TY_ERROR else inner);
    }
    var state: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    var failure: ?FallibleExit = null;
    const has_accumulator = consumer == .fold and consumer.fold.init != null;
    if (has_accumulator) {
        const init_hint = if (!consumer.fold.fallible) hint else if (hint < self.tctx.types.len) switch (self.tctx.types.items(.tag)[hint]) {
            .option_ty, .result_ty => self.tctx.types.items(.a)[hint],
            else => typeck.TY_ERROR,
        } else typeck.TY_ERROR;
        const init = try self.lowerExprWithHint(consumer.fold.init.?, init_hint);
        const layout = self.tctx.layoutOf(init.ty);
        state = .{ .kind = .agg_ptr, .ty = init.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
        try self.emitStoreTyped(state.val, 0, state.ty, init);
    }
    const header = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const acc = try self.iteratorCounter();
    if (consumer == .nth) {
        const remaining = try self.toScalar(try self.lowerExprWithHint(consumer.nth, typeck.TY_USIZE));
        try self.b.writeVar(acc, self.b.current_block, remaining);
    }
    if (consumer == .rposition) {
        const cur_i = try self.b.readVar(spec.index, self.b.current_block);
        const cur_end = try self.b.readVar(spec.end, self.b.current_block);
        try self.b.writeVar(acc, self.b.current_block, try self.b.sub(cur_end, cur_i));
    }
    // Count the right set once, then only left-only keys for a union.
    // Intersection instead starts empty and counts matching keys.
    if (spec.set_op) |op| {
        if (op.combine) try self.b.writeVar(acc, self.b.current_block, try self.b.load64(op.other.val, 8));
    }
    const acc_hi = if (consumer == .sum or consumer == .product) try self.iteratorCounter() else NONE;
    if (consumer == .product or consumer == .all) try self.b.writeVar(acc, self.b.current_block, try self.b.constU64(1));
    var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (consumer == .collect) {
        const target = if (destination < self.tctx.types.len) destination else typeck.TY_ERROR;
        result = switch (self.tctx.types.items(.tag)[target]) {
            .map_ty, .set_ty, .string_ty => try self.newBuffer(target),
            .vec_ty => if (self.isDeque(target)) try self.newBuffer(target) else try self.newVec(typeck.TY_U8),
            else => try self.newVec(typeck.TY_U8),
        };
    }

    const pipeline: Loop = .{ .header = header, .body = body, .done = done };
    var item = switch (try pipeline.emit(self, spec, consumer, hint)) {
        .item => |value| value,
        .drained => return result,
    };
    switch (consumer) {
        .min, .max, .min_by_key, .max_by_key, .last => {
            // The first yielded item initializes the payload, even after filtering.
            const opt_ty = try self.tctx.internOption(self.gpa, item.ty);
            const layout = self.tctx.layoutOf(opt_ty);
            result = .{ .kind = .agg_ptr, .ty = opt_ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
            if (consumer != .last) {
                // Evaluate the key once per yielded item, including the first.
                const keyed = consumer == .min_by_key or consumer == .max_by_key;
                const key = if (keyed) blk: {
                    const input = self.tctx.layoutOf(item.ty);
                    const slot = try self.emitEntryAlloca(input.size, input.@"align");
                    try self.emitStoreTyped(slot, 0, item.ty, item);
                    const callable = if (consumer == .min_by_key) consumer.min_by_key else consumer.max_by_key;
                    break :blk try (try self.iterCallable(callable)).invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_ERROR);
                } else item;
                const key_layout = self.tctx.layoutOf(key.ty);
                const saved = if (keyed) try self.emitEntryAlloca(key_layout.size, key_layout.@"align") else result.val;
                const offset: u32 = if (keyed) 0 else 8;
                const compare = try self.b.createBlock();
                const replace = try self.b.createBlock();
                try self.b.branch(try self.b.readVar(acc, self.b.current_block), compare, replace);
                self.b.switchToBlock(compare);
                try self.b.sealBlock(compare);
                const best = try self.emitLoadTyped(saved, offset, key.ty);
                const less = try self.emitGenericLt(key, best);
                // min keeps the first equal item, max keeps the last.
                if (consumer == .min or consumer == .min_by_key) try self.b.branch(less, replace, header) else try self.b.branch(less, header, replace);
                self.b.switchToBlock(replace);
                try self.b.sealBlock(replace);
                if (keyed) try self.emitStoreTyped(saved, offset, key.ty, key);
            }
            try self.emitStoreTyped(result.val, 8, item.ty, item);
            try self.b.writeVar(acc, self.b.current_block, try self.b.constU64(1));
        },
        .fold => |fold| {
            var step = if (has_accumulator)
                try self.invokeInlineCallableArgs(fold.callable, &.{ try self.emitLoadTyped(state.val, 0, state.ty), item }, if (fold.fallible) hint else state.ty)
            else
                try self.invokeInlineCallable(fold.callable, item, hint);
            if (fold.fallible) {
                const some = switch (self.tctx.types.items(.tag)[step.ty]) {
                    .option_ty => true,
                    .result_ty => false,
                    else => return error.UnsupportedConstruct,
                };
                const layout = self.tctx.layoutOf(step.ty);
                result = .{ .kind = .agg_ptr, .ty = step.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
                const advance = try self.b.createBlock();
                const stop = try self.b.createBlock();
                const join = try self.b.createBlock();
                failure = .{ .join = join, .output = result };
                const tag = try self.b.load64(step.val, 0);
                try self.b.branch(try self.b.cmp(if (some) .cmp_ne else .cmp_eq, tag, try self.b.constU64(0)), advance, stop);
                self.b.switchToBlock(stop);
                try self.b.sealBlock(stop);
                try self.emitStoreTyped(result.val, 0, step.ty, step);
                try self.b.jump(join);
                self.b.switchToBlock(advance);
                try self.b.sealBlock(advance);
                const payload = self.tctx.types.items(.a)[step.ty];
                if (!has_accumulator and payload != typeck.TY_VOID) return error.UnsupportedConstruct;
                if (has_accumulator) step = try self.emitLoadTyped(step.val, 8, payload);
            }
            if (has_accumulator) {
                // A push inside the closure can determine a Vec element type
                // left open by the initial accumulator, including tuple fields.
                try self.refineAggregate(state.val, &state.ty, step.ty);
                try self.emitStoreTyped(state.val, 0, state.ty, step);
            }
        },
        .body => |loop| {
            const saved = self.locals.items.len;
            defer self.locals.shrinkRetainingCapacity(saved);
            try self.loops.append(self.gpa, .{ .label = self.loopLabel(loop.loop_tok), .continue_blk = header, .break_blk = loop.exit orelse done, .break_var = null, .break_ty = typeck.TY_VOID, .has_break_val = false });
            defer _ = self.loops.pop();
            const cleanup = self.held_locks.items.len;
            defer self.held_locks.shrinkRetainingCapacity(cleanup);
            try self.bindPattern(loop.pat, item, item.ty);
            try self.trackBindings(saved, true, .local);
            _ = try self.lowerBlock(loop.block);
            if (!self.isTerminated()) try self.releaseLocks(cleanup, 0);
        },
        .any, .all => |node| {
            const pred = try self.toScalar(try (try self.iterCallable(node)).invoke(self, item, typeck.TY_BOOL));
            try self.b.writeVar(acc, self.b.current_block, pred);
            if (consumer == .any) try self.b.branch(pred, done, header) else try self.b.branch(pred, header, done);
        },
        .product, .sum, .count => {
            const value: Val = if (spec.set_op) |op| blk: {
                const present = try self.collectionAccess(op.other, item, .contains, null, .{});
                const increment = if (op.combine) try self.b.cmp(.cmp_eq, present.val, try self.b.constU64(0)) else present.val;
                break :blk .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = increment };
            } else if (consumer == .count) .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(1) } else if (self.tctx.derefType(item.ty) != item.ty) try self.emitLoadTyped(item.val, 0, self.tctx.derefType(item.ty)) else item;
            const total = try self.b.readVar(acc, self.b.current_block);
            if (value.kind == .int128) {
                const hi = try self.b.readVar(acc_hi, self.b.current_block);
                const wide = try self.wideBinary(if (consumer == .product) .star else .plus, pair128(value.ty, total, hi), value);
                try self.b.writeVar(acc_hi, self.b.current_block, wide.len);
                try self.b.writeVar(acc, self.b.current_block, wide.val);
            } else {
                const float = consumer != .count and (self.tctx.isFloat(hint) or self.tctx.isFloat(value.ty));
                const next = if (consumer == .product and float) blk: {
                    // The adapter's output type is only known inside the loop.
                    const seen = try self.b.readVar(acc_hi, self.b.current_block);
                    const lhs = try self.b.select(.u64, seen, total, try self.b.constU64(@bitCast(@as(f64, 1.0))));
                    try self.b.writeVar(acc_hi, self.b.current_block, try self.b.constU64(1));
                    break :blk try self.b.fmul(lhs, value.val);
                } else if (consumer == .product) try self.b.mul(total, value.val) else if (float) try self.b.fadd(total, value.val) else try self.b.add(total, value.val);
                const narrow = float and (hint == typeck.TY_F32 or (hint != typeck.TY_F64 and value.ty == typeck.TY_F32));
                try self.b.writeVar(acc, self.b.current_block, if (narrow) try self.expandF32(try self.packF32(next)) else next);
            }
        },
        .extend => |dest| {
            result = dest;
            const tag = self.tctx.types.items(.tag)[dest.ty];
            var value = item;
            if (tag == .vec_ty or tag == .set_ty) {
                const elem = self.tctx.types.items(.a)[dest.ty];
                if (elem != typeck.TY_ERROR and elem != item.ty) {
                    const inner = self.tctx.derefType(item.ty);
                    if (inner != item.ty and (inner == elem or (self.tctx.isInt(inner) and self.tctx.isInt(elem))))
                        value = try self.emitLoadTyped(item.val, 0, inner);
                    if (value.ty != elem) value = if (self.tctx.isInt(value.ty) and self.tctx.isInt(elem))
                        try self.castValue(value, elem)
                    else
                        try self.coercePair(value, elem);
                    if (value.ty != elem) return error.UnsupportedConstruct;
                }
            } else if (tag == .string_ty and self.tctx.derefType(item.ty) == typeck.TY_CHAR) {
                value = try self.loadThroughRefs(item);
            }
            try self.collectItem(&result, value);
        },
        .command_args => |cmd| try self.commandArg(cmd, item),
        .for_each => |node| {
            _ = try (try self.iterCallable(node)).invoke(self, item, typeck.TY_VOID);
        },
        .collect => {
            if (fallible_collect) {
                if (self.tctx.types.items(.tag)[item.ty] != .result_ty) return error.UnsupportedConstruct;
                const ok = self.tctx.types.items(.a)[item.ty];
                const err = self.tctx.types.items(.b)[item.ty];
                if (self.tctx.types.items(.tag)[result.ty] == .vec_ty and !self.isDeque(result.ty))
                    result.ty = try self.tctx.internVec(self.gpa, ok);
                const out_ty = try self.tctx.internResult(self.gpa, result.ty, err);
                const layout = self.tctx.layoutOf(out_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                const output: Val = .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
                const failed = try self.b.createBlock();
                const advance = try self.b.createBlock();
                const join = try self.b.createBlock();
                failure = .{ .join = join, .output = output };
                try self.b.branch(try self.b.load64(item.val, 0), failed, advance);
                self.b.switchToBlock(failed);
                try self.b.sealBlock(failed);
                try self.b.store64(slot, try self.b.constU64(1), 0);
                if (err != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, err, try self.emitLoadTyped(item.val, 8, err));
                try self.dropValue(result);
                try self.b.jump(join);
                self.b.switchToBlock(advance);
                try self.b.sealBlock(advance);
                item = try self.emitLoadTyped(item.val, 8, ok);
            }
            // A map can yield another local iterator. Its marker only identifies
            // SSA state here, so move each row into a cursor before storing it.
            if (self.iterators.contains(item.val)) {
                const inner_hint = if (self.tctx.types.items(.tag)[spec.item_hint] == .vec_ty)
                    self.bufferElem(spec.item_hint)
                else
                    typeck.TY_ERROR;
                item = try self.iteratorArgument(item, inner_hint);
            }
            try self.collectItem(&result, item);
        },
        .next, .nth, .find, .position, .rposition => {
            if (consumer == .nth) {
                const remaining = try self.b.readVar(acc, self.b.current_block);
                const skip = try self.b.createBlock();
                const found = try self.b.createBlock();
                try self.b.branch(remaining, skip, found);
                self.b.switchToBlock(skip);
                try self.b.sealBlock(skip);
                try self.b.writeVar(acc, skip, try self.b.sub(remaining, try self.b.constU64(1)));
                try self.b.jump(header);
                self.b.switchToBlock(found);
                try self.b.sealBlock(found);
            }
            if (consumer == .position or consumer == .rposition) {
                const index_cur = try self.b.readVar(acc, self.b.current_block);
                const index = if (consumer == .rposition) try self.b.sub(index_cur, try self.b.constU64(1)) else index_cur;
                const pred_node = if (consumer == .rposition) consumer.rposition else consumer.position;
                const pred = try (try self.iterCallable(pred_node)).invoke(self, item, typeck.TY_BOOL);
                const next_acc = if (consumer == .rposition) index else try self.b.add(index_cur, try self.b.constU64(1));
                try self.b.writeVar(acc, self.b.current_block, next_acc);
                const found = try self.b.createBlock();
                try self.b.branch(try self.toScalar(pred), found, header);
                self.b.switchToBlock(found);
                try self.b.sealBlock(found);
                item = .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = index };
            }
            if (consumer == .find) try self.filterItem(try self.iterCallable(consumer.find), item, header);
            // A nested iterator returned by next must outlive this SSA frame.
            if (self.iterators.get(item.val)) |inner| {
                const inner_hint = self.tctx.dynIteratorItem(self.ws, spec.item_hint) orelse typeck.TY_ERROR;
                item = try self.reifyLazyIterator(inner, inner_hint) orelse return error.UnsupportedConstruct;
            }
            result = try self.emitOptionSome(item, hint);
            const join = try self.b.createBlock();
            try self.b.jump(join);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            try self.b.store64(result.val, try self.b.constU64(0), 0);
            try self.b.jump(join);
            try self.b.sealBlock(header);
            self.b.switchToBlock(join);
            try self.b.sealBlock(join);
            return result;
        },
    }
    if (!self.isTerminated()) try self.b.jump(header);
    try self.b.sealBlock(header);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (self.ownsDeque(spec) and switch (consumer) {
        .body, .collect, .count, .sum, .product, .min, .max, .min_by_key, .max_by_key, .last, .for_each, .extend, .command_args => true,
        .fold => |fold| !fold.fallible,
        .next, .nth, .find, .any, .all, .position, .rposition => false,
    }) try self.dropDequeIterator(spec);
    if (consumer == .fold) {
        result = if (has_accumulator) try self.emitLoadTyped(state.val, 0, state.ty) else state;
        if (failure == null) return result;
    }
    if (failure) |exit| {
        const out = exit.output;
        const some = self.tctx.types.items(.tag)[out.ty] == .option_ty;
        try self.b.store64(out.val, try self.b.constU64(@intFromBool(some)), 0);
        if (has_accumulator or consumer == .collect) {
            const payload = if (consumer == .collect) result.ty else self.tctx.types.items(.a)[out.ty];
            try self.emitStoreTyped(out.val, 8, payload, result);
        }
        try self.b.jump(exit.join);
        self.b.switchToBlock(exit.join);
        try self.b.sealBlock(exit.join);
        return out;
    }
    if (consumer == .min or consumer == .max or consumer == .min_by_key or consumer == .max_by_key or consumer == .last) try self.b.store64(result.val, try self.b.readVar(acc, done), 0);
    if (consumer == .any or consumer == .all) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(acc, done) };
    if (consumer == .count or consumer == .sum or consumer == .product) {
        const ty = if (consumer == .count) typeck.TY_USIZE else if (self.tctx.isFloat(hint) or self.tctx.isInt(hint)) hint else self.tctx.derefType(item.ty);
        result = .{ .kind = .scalar, .ty = ty, .val = try self.b.readVar(acc, done) };
        if (self.tctx.isInt128(ty)) result = pair128(ty, result.val, try self.b.readVar(acc_hi, done));
        if (consumer == .product and self.tctx.isFloat(ty)) result.val = try self.b.select(.u64, try self.b.readVar(acc_hi, done), result.val, try self.b.constU64(@bitCast(@as(f64, 1.0))));
    }
    return result;
}
