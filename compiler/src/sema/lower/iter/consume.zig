const root = @import("../../lower.zig");
const typeck = root.typeck;
const TypeId = root.TypeId;
const BlockId = root.BlockId;
const NONE = root.NONE;
const Val = root.Val;
const ensureBytesEqFn = root.ensureBytesEqFn;
const FnLowerer = root.FnLowerer;
const pair128 = FnLowerer.pair128;
const IterSpec = @import("state.zig").IterSpec;
const Consumer = @import("state.zig").Consumer;
const remainingItems = @import("adapters.zig").remainingItems;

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
        else => typeck.TY_ERROR,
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
    var fold_join: ?BlockId = null;
    var collected: ?Val = null;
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
    try self.b.jump(header);
    self.b.switchToBlock(header);
    // A completed take must stop before polling even a side-effecting source.
    var stage_id = spec.last;
    while (stage_id) |id| {
        const stage = self.adapters.items[id];
        stage_id = stage.previous;
        if (stage.op != .take) continue;
        const available = try self.b.readVar(stage.op.take, self.b.current_block);
        const poll = try self.b.createBlock();
        try self.b.branch(available, poll, done);
        self.b.switchToBlock(poll);
        try self.b.sealBlock(poll);
    }
    const sequence = spec.source;
    var item: Val = undefined;
    if (spec.flat_map) |flat| {
        const upstream = self.iterators.get(sequence.val) orelse return error.UnsupportedConstruct;
        // Drain a returned mapper directly into the for body. Nested adapters
        // can have arbitrary cursor state, not just a contiguous byte range.
        // A cursor created before this loop may already have a partially consumed inner buffer.
        if (consumer == .body and spec.index >= consumer.body.first_cursor and spec.last == null and !spec.reverse and
            flat.mapper != null and flat.mapper.?.producer_id != null)
        {
            const opt = try self.consumeIterator(upstream, .next, typeck.TY_ERROR);
            try self.b.branch(try self.b.load64(opt.val, 0), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const outer = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
            const inner = try flat.mapper.?.invoke(self, outer, typeck.TY_ERROR);
            var loop = consumer.body;
            loop.exit = loop.exit orelse done;
            _ = try self.consumeIterator(try self.forIterator(inner), .{ .body = loop }, hint);
            try self.b.jump(header);
            try self.b.sealBlock(header);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return result;
        }
        const refill = try self.b.createBlock();
        const mapped = try self.b.createBlock();
        const i = try self.b.readVar(spec.index, header);
        const end = try self.b.readVar(spec.end, header);
        const data = try self.b.readVar(flat.data, header);
        try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, refill);

        self.b.switchToBlock(refill);
        try self.b.sealBlock(refill);
        const opt = try self.consumeIterator(upstream, .next, typeck.TY_ERROR);
        try self.b.branch(try self.b.load64(opt.val, 0), mapped, done);
        self.b.switchToBlock(mapped);
        try self.b.sealBlock(mapped);
        const outer = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        const inner = if (flat.mapper) |mapper| try mapper.invoke(self, outer, typeck.TY_ERROR) else outer;
        const cursor = self.iterators.get(inner.val);
        if (cursor != null and cursor.?.builtin == .from_fn) {
            const generator = cursor.?;
            if (generator.last != null) return error.UnsupportedConstruct;
            // end indicates an active generator. Keep its environment across next calls.
            try self.b.writeVar(flat.data, self.b.current_block, if (generator.source.kind == .void_val) try self.b.constU64(0) else generator.source.val);
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.constU64(1));
            try self.b.jump(header);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const exhausted = try self.b.createBlock();
            var active = generator;
            active.source.val = data;
            item = try self.fromFnItem(active, self.generatorHint(spec, consumer, hint), exhausted);
            const yielded = self.b.current_block;
            self.b.switchToBlock(exhausted);
            try self.b.sealBlock(exhausted);
            try self.b.writeVar(spec.end, exhausted, try self.b.constU64(0));
            try self.b.jump(header);
            self.b.switchToBlock(yielded);
        } else {
            const inner_ty = self.tctx.derefAll(inner.ty);
            if (inner_ty >= self.tctx.types.len) return error.UnsupportedConstruct;
            const elem, const inner_data, const inner_count = if (cursor) |it| blk: {
                // Array::into_iter owns its remaining contiguous suffix. Carry
                // that suffix through the same refill loop as a bare array.
                if (it.builtin != .none or it.last != null or it.mode != .elements or it.cycle or
                    it.reverse or it.borrow or it.flat_map != null or it.next_fn != null or
                    self.tctx.types.items(.tag)[it.source.ty] != .array) return error.UnsupportedConstruct;
                const ty = self.tctx.types.items(.a)[it.source.ty];
                const start = try self.b.readVar(it.index, self.b.current_block);
                const ptr = try self.b.gep(it.source.val, start, @max(self.tctx.layoutOf(ty).size, 1));
                break :blk .{ ty, ptr, try remainingItems(self, it) };
            } else switch (self.tctx.types.items(.tag)[inner_ty]) {
                .array => .{ self.tctx.types.items(.a)[inner_ty], inner.val, try self.b.constU64(self.tctx.types.items(.b)[inner_ty]) },
                .option_ty => .{ self.tctx.types.items(.a)[inner_ty], try self.b.gep(inner.val, try self.b.constU64(8), 1), try self.b.load64(inner.val, 0) },
                else => blk: {
                    if (inner.kind != .slice and self.tctx.types.items(.tag)[inner_ty] != .vec_ty) return error.UnsupportedConstruct;
                    const slice = try self.coerceToByteSlice(inner);
                    break :blk .{ self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct, slice.val, slice.len };
                },
            };
            try self.b.writeVar(flat.data, self.b.current_block, inner_data);
            try self.b.writeVar(spec.end, self.b.current_block, inner_count);
            try self.b.writeVar(spec.index, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(header);

            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const ptr = try self.b.gep(data, i, @max(self.tctx.layoutOf(elem).size, 1));
            try self.b.writeVar(spec.index, body, try self.b.add(i, try self.b.constU64(1)));
            item = if (inner.kind == .slice or inner_ty != inner.ty)
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, self.tctx.types.items(.tag)[inner.ty] == .ref_mut), .val = ptr }
            else
                try self.emitLoadTyped(ptr, 0, elem);
        }
    } else if (spec.builtin == .path_ancestors) {
        try self.b.branch(try self.b.readVar(spec.index, header), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = sequence;
        item.len = try self.b.readVar(spec.end, body);
        const parent = try self.pathComponent(item, "parent", item.val);
        const next = try self.emitLoadTyped(parent.val, 8, item.ty);
        try self.b.writeVar(spec.index, self.b.current_block, try self.b.load64(parent.val, 0));
        try self.b.writeVar(spec.end, self.b.current_block, next.len);
    } else if (spec.builtin == .from_fn) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try self.fromFnItem(spec, self.generatorHint(spec, consumer, hint), done);
    } else if (spec.builtin == .repeat) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = sequence;
    } else if (spec.builtin == .repeat_with) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try spec.builtin.repeat_with.invoke(self, null, self.generatorHint(spec, consumer, hint));
    } else if (spec.builtin != .none or spec.next_fn != null) {
        const opt = try self.pollIterator(spec);
        if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
        try self.b.branch(try self.b.load64(opt.val, 0), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
    } else {
        const source_ty = self.tctx.derefAll(sequence.ty);
        const source_tag = self.tctx.types.items(.tag)[source_ty];
        const declared = self.tctx.sliceElemType(sequence.ty) orelse self.tctx.types.items(.a)[source_ty];
        const elem = if (source_tag == .option_ty and declared == typeck.TY_ERROR)
            self.generatorHint(spec, consumer, hint)
        else
            declared;
        const map_layout = if (source_tag == .map_ty) try self.collectionLayout(source_ty) else null;
        const elem_stride = if (map_layout) |layout| layout.stride else @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
        const slice_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), spec.mutable);
        switch (spec.mode) {
            .char_indices => {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const scalar = try self.readScalarAt(try self.b.gep(sequence.val, i, 1));
                try self.b.writeVar(spec.index, body, try self.b.add(i, scalar.width));
                item = try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i }, scalar.ch);
            },
            .elements => {
                var i = try self.b.readVar(spec.index, header);
                var end = try self.b.readVar(spec.end, header);
                if (spec.cycle) {
                    // An empty interval stays empty, so zip can terminate.
                    const exhausted = try self.b.cmp(.cmp_eq, i, end);
                    if (spec.reverse) {
                        end = try self.b.select(.u64, exhausted, spec.cycle_start, end);
                    } else {
                        i = try self.b.select(.u64, exhausted, spec.cycle_start, i);
                    }
                }
                if (spec.unbounded) {
                    try self.b.jump(body);
                } else if (spec.full_span) |id| {
                    const full = try self.b.readVar(id, header);
                    try self.b.branch(try self.b.bitOr(full, try self.b.cmp(.cmp_ne, i, end)), body, done);
                } else try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                if (spec.full_span) |id| try self.b.writeVar(id, body, try self.b.constU64(0));
                const one = try self.b.constU64(1);
                const advanced = if (spec.reverse) try self.b.sub(end, one) else try self.b.add(i, one);
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, advanced);
                const pos = if (spec.reverse) advanced else i;
                const ptr = if (source_tag == .range_ty)
                    try self.b.add(sequence.val, pos)
                else if (self.isDeque(source_ty))
                    try self.dequePtr(.{ .kind = .agg_ptr, .ty = source_ty, .val = sequence.val }, pos)
                else
                    try self.b.gep(sequence.val, pos, elem_stride);
                if (source_tag == .range_ty) {
                    item = if (elem == typeck.TY_U128 or elem == typeck.TY_I128)
                        try self.wideBinary(.plus, try self.emitLoadTyped(sequence.val, 0, elem), .{ .kind = .int128, .ty = elem, .val = pos, .len = try self.b.constU64(0) })
                    else
                        .{ .kind = .scalar, .ty = elem, .val = ptr };
                } else if (map_layout) |layout| {
                    const val_ty = self.tctx.types.items(.b)[source_ty];
                    const val_ptr = try self.b.gep(ptr, try self.b.constU64(layout.value_offset), 1);
                    const key: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                    const value: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, val_ty, spec.mutable), .val = val_ptr } else try self.emitLoadTyped(val_ptr, 0, val_ty);
                    item = switch (spec.projection) {
                        .keys => key,
                        .values => value,
                        .pairs => try self.tuplePair(key, value),
                    };
                } else {
                    item = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, spec.mutable), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                }
            },
            .chunks => |chunk| {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const rem = try self.b.sub(end, i);
                const full = try self.b.cmp(.cmp_ule, chunk.width, rem);
                const chunk_n = if (chunk.exact) chunk.width else if (spec.reverse) blk: {
                    const tail = try self.b.urem(rem, chunk.width);
                    break :blk try self.b.select(.u64, try self.b.cmp(.cmp_ne, tail, try self.b.constU64(0)), tail, chunk.width);
                } else try self.b.select(.u64, full, chunk.width, rem);
                const has = if (chunk.exact) full else try self.b.cmp(.cmp_ult, i, end);
                try self.b.branch(has, body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const pos = if (spec.reverse) try self.b.sub(end, chunk_n) else i;
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, if (spec.reverse) pos else try self.b.add(i, chunk_n));
                item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = chunk_n };
            },
            .windows => |win_n| {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const has = try self.b.cmp(.cmp_ult, i, end);
                try self.b.branch(has, body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const one = try self.b.constU64(1);
                const pos = if (spec.reverse) try self.b.sub(end, one) else i;
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, if (spec.reverse) pos else try self.b.add(i, one));
                item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = win_n };
            },
            .whitespace => {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const boundary = try self.helper(.str_boundary);
                const zero = try self.b.constU64(0);
                const skip = try self.b.call(boundary, .u64, &.{ try self.b.gep(sequence.val, i, 1), try self.b.sub(end, i), zero, zero });
                const start = try self.b.add(i, skip);
                try self.b.branch(try self.b.cmp(.cmp_ult, start, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const ptr = try self.b.gep(sequence.val, start, 1);
                const len = try self.b.call(boundary, .u64, &.{ ptr, try self.b.sub(end, start), try self.b.constU64(1), zero });
                try self.b.writeVar(spec.index, body, try self.b.add(start, len));
                item = .{ .kind = .slice, .ty = sequence.ty, .val = ptr, .len = len };
            },
            .split => |sp| {
                const yield_match = sp.kind == .match_indices or sp.kind == .matches;
                const is_done = try self.b.readVar(sp.done, header);
                const active = try self.b.cmp(.cmp_eq, is_done, try self.b.constU64(0));
                const budget = if (sp.remaining) |id| try self.b.readVar(id, header) else null;
                try self.b.branch(if (budget) |n| try self.b.bitAnd(active, try self.b.cmp(.cmp_ne, n, try self.b.constU64(0))) else active, body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const start_i = try self.b.readVar(spec.index, body);
                const end = try self.b.readVar(spec.end, body);
                const scan_hdr = try self.b.createBlock();
                const scan_body = try self.b.createBlock();
                const scan_step = try self.b.createBlock();
                const hit_sep = try self.b.createBlock();
                const hit_end = try self.b.createBlock();
                const emit_blk = try self.b.createBlock();
                const cur_v = self.allocVarId();
                const seg_end_v = self.allocVarId();
                const match_start_v = self.allocVarId();
                try self.b.writeVar(cur_v, body, start_i);
                try self.b.writeVar(match_start_v, body, start_i);
                // The last splitn item consumes the remainder without testing the pattern.
                if (budget) |n| {
                    const scan = try self.b.createBlock();
                    const one = try self.b.constU64(1);
                    try self.b.writeVar(sp.remaining.?, body, try self.b.sub(n, one));
                    try self.b.branch(try self.b.cmp(.cmp_eq, n, one), hit_end, scan);
                    self.b.switchToBlock(scan);
                    try self.b.sealBlock(scan);
                }
                // An empty pattern matches once before the first scalar, then after each scalar.
                const empty = if (sp.pattern) |pat| try self.b.cmp(.cmp_eq, pat.len, try self.b.constU64(0)) else null;
                if (sp.started) |started| {
                    const first = try self.b.cmp(.cmp_eq, try self.b.readVar(started, self.b.current_block), try self.b.constU64(0));
                    try self.b.writeVar(started, self.b.current_block, try self.b.constU64(1));
                    try self.b.writeVar(seg_end_v, self.b.current_block, start_i);
                    try self.b.branch(try self.b.bitAnd(first, empty.?), emit_blk, scan_hdr);
                } else try self.b.jump(scan_hdr);
                self.b.switchToBlock(scan_hdr);
                const cur = try self.b.readVar(cur_v, scan_hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, end), scan_body, hit_end);
                self.b.switchToBlock(scan_body);
                try self.b.sealBlock(scan_body);
                const eptr = try self.b.gep(sequence.val, cur, elem_stride);
                const scalar = if (source_ty == typeck.TY_STR and sp.kind != .lines) try self.readScalarAt(eptr) else null;
                const step = if (scalar) |sc| sc.width else try self.b.constU64(1);
                const pred_v: Val = if (sp.pattern) |pat| blk: {
                    const remaining = try self.b.sub(end, cur);
                    const n = try self.b.select(.u64, try self.b.cmp(.cmp_ult, remaining, pat.len), remaining, pat.len);
                    break :blk .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.call(try ensureBytesEqFn(self.gpa, self.out), .u64, &.{ eptr, n, pat.val, pat.len }) };
                } else if (sp.delimiter) |sep| blk: {
                    const ch = if (scalar) |sc| sc.ch.val else try self.b.load8(eptr, 0);
                    break :blk .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, ch, sep) };
                } else try sp.pred.invoke(self, if (scalar) |sc| sc.ch else .{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, elem, false),
                    .val = eptr,
                }, typeck.TY_BOOL);
                try self.b.branch(try self.toScalar(pred_v), hit_sep, scan_step);
                self.b.switchToBlock(scan_step);
                try self.b.sealBlock(scan_step);
                try self.b.writeVar(cur_v, scan_step, try self.b.add(cur, step));
                try self.b.jump(scan_hdr);
                try self.b.sealBlock(scan_hdr);
                self.b.switchToBlock(hit_sep);
                try self.b.sealBlock(hit_sep);
                const matched = if (sp.pattern) |pat| try self.b.select(.u64, empty.?, step, pat.len) else step;
                const after = try self.b.add(cur, matched);
                const match_start_i = if (empty) |zero| try self.b.select(.u64, zero, after, cur) else cur;
                // Only CR directly before LF belongs to the terminator.
                const segment_end = if (sp.kind == .lines) blk: {
                    const nonempty = try self.b.cmp(.cmp_ult, start_i, cur);
                    const offset = try self.b.select(.u64, nonempty, try self.b.constU64(1), try self.b.constU64(0));
                    const prior = try self.b.sub(cur, offset);
                    const byte = try self.b.load8(try self.b.gep(sequence.val, prior, 1), 0);
                    break :blk try self.b.select(.u64, try self.b.cmp(.cmp_eq, byte, try self.b.constU64('\r')), prior, cur);
                } else if (sp.kind == .inclusive or yield_match) after else match_start_i;
                try self.b.writeVar(match_start_v, hit_sep, match_start_i);
                try self.b.writeVar(seg_end_v, hit_sep, segment_end);
                try self.b.writeVar(spec.index, hit_sep, after);
                try self.b.jump(emit_blk);
                self.b.switchToBlock(hit_end);
                try self.b.sealBlock(hit_end);
                try self.b.writeVar(seg_end_v, hit_end, end);
                try self.b.writeVar(sp.done, hit_end, try self.b.constU64(1));
                if (yield_match)
                    try self.b.jump(done)
                else if (sp.kind != .plain)
                    try self.b.branch(try self.b.cmp(.cmp_ult, start_i, end), emit_blk, done)
                else
                    try self.b.jump(emit_blk);
                self.b.switchToBlock(emit_blk);
                try self.b.sealBlock(emit_blk);
                const seg_end = try self.b.readVar(seg_end_v, emit_blk);
                if (yield_match) {
                    const match_start = try self.b.readVar(match_start_v, emit_blk);
                    const slice = Val{ .kind = .slice, .ty = sequence.ty, .val = try self.b.gep(sequence.val, match_start, elem_stride), .len = try self.b.sub(seg_end, match_start) };
                    item = if (sp.kind == .matches) slice else try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = match_start }, slice);
                } else {
                    item = .{ .kind = .slice, .ty = if (source_ty == typeck.TY_STR) sequence.ty else slice_ty, .val = try self.b.gep(sequence.val, start_i, elem_stride), .len = try self.b.sub(seg_end, start_i) };
                    if (sp.yield_path_buf) item = try self.copyBuffer(try self.pathBufType(), item);
                }
            },
        }
    }
    item = try self.applyAdapters(spec, spec.last, item, header, done);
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
                fold_join = try self.b.createBlock();
                const tag = try self.b.load64(step.val, 0);
                try self.b.branch(try self.b.cmp(if (some) .cmp_ne else .cmp_eq, tag, try self.b.constU64(0)), advance, stop);
                self.b.switchToBlock(stop);
                try self.b.sealBlock(stop);
                try self.emitStoreTyped(result.val, 0, step.ty, step);
                try self.b.jump(fold_join.?);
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
                collected = .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
                const failed = try self.b.createBlock();
                const advance = try self.b.createBlock();
                fold_join = try self.b.createBlock();
                try self.b.branch(try self.b.load64(item.val, 0), failed, advance);
                self.b.switchToBlock(failed);
                try self.b.sealBlock(failed);
                try self.b.store64(slot, try self.b.constU64(1), 0);
                if (err != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, err, try self.emitLoadTyped(item.val, 8, err));
                try self.dropValue(result);
                try self.b.jump(fold_join.?);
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
    if (collected) |out| {
        try self.b.store64(out.val, try self.b.constU64(0), 0);
        try self.emitStoreTyped(out.val, 8, result.ty, result);
        try self.b.jump(fold_join.?);
        self.b.switchToBlock(fold_join.?);
        try self.b.sealBlock(fold_join.?);
        return out;
    }
    if (consumer == .fold) {
        const final = if (has_accumulator) try self.emitLoadTyped(state.val, 0, state.ty) else state;
        const join = fold_join orelse return final;
        const some = self.tctx.types.items(.tag)[result.ty] == .option_ty;
        try self.b.store64(result.val, try self.b.constU64(@intFromBool(some)), 0);
        if (has_accumulator) try self.emitStoreTyped(result.val, 8, self.tctx.types.items(.a)[result.ty], final);
        try self.b.jump(join);
        self.b.switchToBlock(join);
        try self.b.sealBlock(join);
        return result;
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
