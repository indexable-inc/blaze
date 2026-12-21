const root = @import("../../../lower.zig");
const typeck = root.typeck;
const TypeId = root.TypeId;
const BlockId = root.BlockId;
const ValueId = root.ValueId;
const Val = root.Val;
const ensureBytesEqFn = root.ensureBytesEqFn;
const FnLowerer = root.FnLowerer;

const IterSpec = @import("../state.zig").IterSpec;
const Consumer = @import("../state.zig").Consumer;
const remainingItems = @import("../adapters.zig").remainingItems;

pub const Loop = struct {
    header: BlockId,
    body: BlockId,
    done: BlockId,

    const Yield = union(enum) { item: Val, drained };

    fn enter(flow: Loop, self: *FnLowerer, available: ?ValueId) !void {
        if (available) |has| try self.b.branch(has, flow.body, flow.done) else try self.b.jump(flow.body);
        self.b.switchToBlock(flow.body);
        try self.b.sealBlock(flow.body);
    }

    fn unwrapItem(flow: Loop, self: *FnLowerer, opt: Val, present: BlockId) !Val {
        if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
        try self.b.branch(try self.b.load64(opt.val, 0), present, flow.done);
        self.b.switchToBlock(present);
        try self.b.sealBlock(present);
        return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
    }

    fn advance(flow: Loop, self: *FnLowerer, spec: IterSpec, i: ValueId, end: ValueId, stride: ValueId) !ValueId {
        const next = if (spec.reverse) try self.b.sub(end, stride) else try self.b.add(i, stride);
        try self.b.writeVar(if (spec.reverse) spec.end else spec.index, flow.body, next);
        return if (spec.reverse) next else i;
    }

    /// Poll once, then apply the adapter chain. A nested for body can
    /// consume a mapped producer directly without materializing its items.
    pub fn emit(flow: Loop, self: *FnLowerer, spec: IterSpec, consumer: Consumer, hint: TypeId) anyerror!Yield {
        const header = flow.header;
        const body = flow.body;
        const done = flow.done;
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
        switch (spec.producer()) {
            .flat => |flat| {
                const upstream = self.iterators.get(sequence.val) orelse return error.UnsupportedConstruct;
                // Drain a returned mapper directly into the for body. Nested adapters
                // can have arbitrary cursor state, not just a contiguous byte range.
                // A cursor created before this loop may already have a partially consumed inner buffer.
                if (consumer == .body and spec.index >= consumer.body.first_cursor and spec.last == null and !spec.reverse and
                    flat.mapper != null and flat.mapper.?.producer_id != null)
                {
                    const opt = try self.consumeIterator(upstream, .next, typeck.TY_ERROR);
                    const outer = try flow.unwrapItem(self, opt, body);
                    const inner = try flat.mapper.?.invoke(self, outer, typeck.TY_ERROR);
                    var loop = consumer.body;
                    loop.exit = loop.exit orelse done;
                    _ = try self.consumeIterator(try self.forIterator(inner), .{ .body = loop }, hint);
                    try self.b.jump(header);
                    try self.b.sealBlock(header);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return .drained;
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
                const outer = try flow.unwrapItem(self, opt, mapped);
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
                        if (!it.indexedElements() or it.last != null or it.cycle or it.reverse or it.borrow or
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
            },
            .ancestors => {
                try flow.enter(self, try self.b.readVar(spec.index, header));
                item = sequence;
                item.len = try self.b.readVar(spec.end, body);
                const parent = try self.pathComponent(item, "parent", item.val);
                const next = try self.emitLoadTyped(parent.val, 8, item.ty);
                try self.b.writeVar(spec.index, self.b.current_block, try self.b.load64(parent.val, 0));
                try self.b.writeVar(spec.end, self.b.current_block, next.len);
            },
            .repeat => {
                try flow.enter(self, null);
                item = sequence;
            },
            .from_fn => {
                try flow.enter(self, null);
                item = try self.fromFnItem(spec, self.generatorHint(spec, consumer, hint), done);
            },
            .repeat_with => |callable| {
                try flow.enter(self, null);
                item = try callable.invoke(self, null, self.generatorHint(spec, consumer, hint));
            },
            .poll => item = try flow.unwrapItem(self, try self.pollIterator(spec), body),
            .indexed => |mode| {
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
                switch (mode) {
                    .char_indices => {
                        const i = try self.b.readVar(spec.index, header);
                        const end = try self.b.readVar(spec.end, header);
                        try flow.enter(self, try self.b.cmp(.cmp_ult, i, end));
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
                        const available = if (spec.unbounded) null else if (spec.full_span) |id|
                            try self.b.bitOr(try self.b.readVar(id, header), try self.b.cmp(.cmp_ne, i, end))
                        else
                            try self.b.cmp(.cmp_ult, i, end);
                        try flow.enter(self, available);
                        if (spec.full_span) |id| try self.b.writeVar(id, body, try self.b.constU64(0));
                        const pos = try flow.advance(self, spec, i, end, try self.b.constU64(1));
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
                        try flow.enter(self, has);
                        const pos = try flow.advance(self, spec, i, end, chunk_n);
                        item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = chunk_n };
                    },
                    .windows => |win_n| {
                        const i = try self.b.readVar(spec.index, header);
                        const end = try self.b.readVar(spec.end, header);
                        const has = try self.b.cmp(.cmp_ult, i, end);
                        try flow.enter(self, has);
                        const one = try self.b.constU64(1);
                        const pos = try flow.advance(self, spec, i, end, one);
                        item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = win_n };
                    },
                    .whitespace => {
                        const i = try self.b.readVar(spec.index, header);
                        const end = try self.b.readVar(spec.end, header);
                        const boundary = try self.helper(.str_boundary);
                        const zero = try self.b.constU64(0);
                        const skip = try self.b.call(boundary, .u64, &.{ try self.b.gep(sequence.val, i, 1), try self.b.sub(end, i), zero, zero });
                        const start = try self.b.add(i, skip);
                        try flow.enter(self, try self.b.cmp(.cmp_ult, start, end));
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
                        try flow.enter(self, if (budget) |n| try self.b.bitAnd(active, try self.b.cmp(.cmp_ne, n, try self.b.constU64(0))) else active);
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
            },
        }

        return .{ .item = try self.applyAdapters(spec, spec.last, item, header, done) };
    }
};
