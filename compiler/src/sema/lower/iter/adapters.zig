const root = @import("../../lower.zig");
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const VarId = root.VarId;
const NONE = root.NONE;
const CaptureField = root.CaptureField;
const Val = root.Val;
const LocalKind = root.LocalKind;
const pairLocal = root.pairLocal;
const FnLowerer = root.FnLowerer;
const IterCallable = @import("callable.zig").IterCallable;
const IterSpec = @import("state.zig").IterSpec;
const Adapter = @import("state.zig").Adapter;
const Consumer = @import("state.zig").Consumer;

pub fn cloneCounter(self: *FnLowerer, original: VarId) !VarId {
    const copy = self.allocVarId();
    try self.b.writeVar(copy, self.b.current_block, try self.b.readVar(original, self.b.current_block));
    return copy;
}

// A moved iterator's environment field holds an opaque marker. Its type
// identifies the SSA cursor, so copying the field bytes alone aliases it.
fn cloneGenerator(self: *FnLowerer, source: Val) anyerror!Val {
    const record = self.out.closures.items[self.tctx.types.items(.a)[source.ty]];
    var env = try self.emitDeepClone(.{ .kind = .agg_ptr, .ty = record.env_struct_ty, .val = source.val }, record.env_struct_ty);
    env.ty = source.ty;
    var copy = record;
    copy.captures = .empty;
    errdefer copy.captures.deinit(self.gpa);
    for (record.captures.items, 0..) |field, i| {
        if (field.by_slot_ptr) continue;
        const cursor = @import("method.zig").recoverIterator(self, field.ty) orelse continue;
        if (copy.captures.items.len == 0) copy.captures = try record.captures.clone(self.gpa);
        const handle = try self.iteratorHandle(try self.cloneIterator(cursor));
        copy.captures.items[i].ty = handle.ty;
    }
    if (copy.captures.items.len == 0) return env;
    copy.use_aliases = try record.use_aliases.clone(self.gpa);
    errdefer copy.use_aliases.deinit(self.gpa);
    copy.local_glob_enums = try record.local_glob_enums.clone(self.gpa);
    errdefer copy.local_glob_enums.deinit(self.gpa);
    copy.closure_ty = try self.tctx.internClosure(self.gpa, @intCast(self.out.closures.items.len), record.env_struct_ty);
    try self.out.closures.append(self.gpa, copy);
    env.ty = copy.closure_ty;
    return env;
}

// Share immutable inputs, but snapshot every cursor at the clone expression.
pub fn cloneIterator(self: *FnLowerer, original: IterSpec) anyerror!IterSpec {
    var spec = original;
    if (original.full_span) |id| spec.full_span = try self.cloneCounter(id);
    spec.index = try self.cloneCounter(original.index);
    const stored = switch (original.builtin) {
        .dyn_iter, .directory, .argv, .buf_lines => return error.UnsupportedConstruct,
        .chars, .char_indices, .peekable => true,
        .none => original.next_fn != null,
        .local_peek, .chain, .repeat, .repeat_with, .from_fn, .causes, .path_ancestors => false,
    };
    if (stored) {
        spec.source = try self.emitDeepClone(original.source, original.source.ty);
    } else {
        spec.end = try self.cloneCounter(original.end);
        if (original.builtin == .from_fn and original.source.kind != .void_val)
            spec.source = try cloneGenerator(self, original.source);
    }
    if (spec.mode == .split) {
        spec.mode.split.done = try self.cloneCounter(spec.mode.split.done);
        if (spec.mode.split.remaining) |remaining| spec.mode.split.remaining = try self.cloneCounter(remaining);
        if (spec.mode.split.started) |started| spec.mode.split.started = try self.cloneCounter(started);
    }
    if (spec.flat_map) |*flat| flat.data = try self.cloneCounter(flat.data);
    if (spec.flat_map != null or spec.builtin == .chain or spec.builtin == .local_peek) {
        const upstream = self.iterators.get(spec.source.val) orelse return error.UnsupportedConstruct;
        var copy = try self.cloneIterator(upstream);
        if (upstream.peek_slot) |slot| {
            const active = try self.b.createBlock();
            const done = try self.b.createBlock();
            try self.b.branch(try self.b.readVar(spec.index, self.b.current_block), active, done);
            self.b.switchToBlock(active);
            try self.b.sealBlock(active);
            copy.peek_slot = try self.emitDeepClone(slot, slot.ty);
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
        }
        spec.source = try self.iteratorHandle(copy);
    }
    if (spec.builtin == .chain) {
        const rhs = self.iterators.get(spec.builtin.chain) orelse return error.UnsupportedConstruct;
        spec.builtin.chain = (try self.iteratorHandle(try self.cloneIterator(rhs))).val;
    }
    spec.last = try self.cloneAdapters(original.last);
    return spec;
}

pub fn cloneAdapters(self: *FnLowerer, last: ?usize) anyerror!?usize {
    const id = last orelse return null;
    var stage = self.adapters.items[id];
    stage.previous = try self.cloneAdapters(stage.previous);
    switch (stage.op) {
        .step => |state| stage.op.step.skip = try self.cloneCounter(state.skip),
        .take => |n| stage.op.take = try self.cloneCounter(n),
        .skip => |n| stage.op.skip = try self.cloneCounter(n),
        .skip_while => |sw| stage.op.skip_while.active = try self.cloneCounter(sw.active),
        .enumerate => |e| stage.op.enumerate.counter = try self.cloneCounter(e.counter),
        .zip => |rhs| stage.op.zip = try self.cloneIterator(rhs),
        .map, .filter, .filter_map, .take_while, .copy => if (stage.previous == self.adapters.items[id].previous) return id,
    }
    try self.adapters.append(self.gpa, stage);
    return self.adapters.items.len - 1;
}

pub fn iteratorHandle(self: *FnLowerer, spec: IterSpec) !Val {
    // A local iterator carries its cursor in Braun variables. Its unique handle
    // identifies the source and immutable adapter chain during lowering.
    const marker = try self.emitEntryAlloca(8, 8);
    try self.b.store64(marker, try self.b.constU64(0), 0);
    // Tuple destructuring creates fresh field addresses. Carry the local
    // descriptor identity through those copies in the opaque handle type.
    const token = try self.tctx.internArray(self.gpa, typeck.TY_VOID, marker);
    const ty = try self.tctx.internTuple(self.gpa, &.{try self.tctx.internPtr(self.gpa, token, false)});
    var local = spec;
    local.handle_ty = ty;
    try self.iterators.put(self.gpa, marker, local);
    return Val{ .kind = .agg_ptr, .ty = ty, .val = marker };
}

pub fn tuplePair(self: *FnLowerer, left: Val, right: Val) !Val {
    const ty = try self.tctx.internTuple(self.gpa, &.{ left.ty, right.ty });
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const second = self.tupleField(ty, 1) orelse return error.UnsupportedConstruct;
    try self.emitStoreTyped(slot, 0, left.ty, left);
    try self.emitStoreTyped(slot, second.offset, right.ty, right);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn filterItem(self: *FnLowerer, node: IterCallable, item: Val, header: BlockId) anyerror!void {
    const layout = self.tctx.layoutOf(item.ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.emitStoreTyped(slot, 0, item.ty, item);
    const pred = try node.invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
    const accepted = try self.b.createBlock();
    try self.b.branch(try self.toScalar(pred), accepted, header);
    self.b.switchToBlock(accepted);
    try self.b.sealBlock(accepted);
}

// Only advertise exact bounds when all sources and adapters have known
// cardinality. Inspect the whole chain before emitting any cursor reads.
fn hasExactLength(self: *FnLowerer, spec: IterSpec) bool {
    if (spec.builtin != .none or spec.next_fn != null or spec.cycle or spec.flat_map != null or
        spec.set_op != null or spec.unbounded or spec.full_span != null or
        (spec.mode != .elements and spec.mode != .chunks and spec.mode != .windows)) return false;
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) switch (self.adapters.items[id].op) {
        .copy, .map, .enumerate, .step, .take, .skip => {},
        .zip => |rhs| if (!hasExactLength(self, rhs)) return false,
        .filter, .filter_map, .take_while, .skip_while => return false,
    };
    return true;
}

pub fn exactLength(self: *FnLowerer, spec: IterSpec) !?ValueId {
    if (!hasExactLength(self, spec)) return null;
    return try remainingAt(self, spec, spec.last);
}

// A reversed enumerate or step_by counts outputs of its immediate input,
// including earlier strides.
fn remainingAt(self: *FnLowerer, spec: IterSpec, last: ?usize) anyerror!ValueId {
    const stage = self.adapters.items[last orelse return remainingItems(self, spec)];
    const n = try remainingAt(self, spec, stage.previous);
    const b = &self.b;
    switch (stage.op) {
        .zip, .take, .skip => {
            const limit = if (stage.op == .zip)
                try remainingAt(self, stage.op.zip, stage.op.zip.last)
            else
                try b.readVar(if (stage.op == .take) stage.op.take else stage.op.skip, b.current_block);
            const clipped = try b.select(.u64, try b.cmp(.cmp_ult, n, limit), n, limit);
            return if (stage.op == .skip) b.sub(n, clipped) else clipped;
        },
        .step => {},
        .copy, .map, .enumerate, .filter, .filter_map, .take_while, .skip_while => return n,
    }
    const stride = stage.op.step;
    const skip = try b.readVar(stride.skip, b.current_block);
    const tail = try b.cmp(.cmp_ult, skip, try b.urem(n, stride.width));
    return b.add(try b.udiv(n, stride.width), tail);
}

pub fn remainingItems(self: *FnLowerer, spec: IterSpec) !ValueId {
    if (spec.builtin != .none or spec.next_fn != null) return error.UnsupportedConstruct;
    const b = &self.b;
    const n = try b.sub(try b.readVar(spec.end, b.current_block), try b.readVar(spec.index, b.current_block));
    if (spec.mode != .chunks) return n;
    const width = spec.mode.chunks.width;
    const full = try b.udiv(n, width);
    if (spec.mode.chunks.exact) return full;
    return b.add(full, try b.cmp(.cmp_ne, try b.urem(n, width), try b.constU64(0)));
}

fn preservesItem(stage: Adapter) bool {
    return switch (stage.op) {
        .step, .take, .skip, .filter, .take_while, .skip_while => true,
        .zip, .map, .filter_map, .copy, .enumerate => false,
    };
}

pub fn applyAdapters(self: *FnLowerer, spec: IterSpec, last: ?usize, input: Val, header: BlockId, done: BlockId) anyerror!Val {
    const stage = self.adapters.items[last orelse return input];
    var upstream = spec;
    if (!preservesItem(stage)) upstream.item_hint = typeck.TY_ERROR;
    const item = try self.applyAdapters(upstream, stage.previous, input, header, done);
    switch (stage.op) {
        .step => |state| {
            const b = &self.b;
            const skip = try b.readVar(state.skip, b.current_block);
            const zero = try b.constU64(0);
            const take = if (spec.reverse == state.reverse) blk: {
                const ready = try b.cmp(.cmp_eq, skip, zero);
                const next = try b.sub(try b.select(.u64, ready, state.width, skip), try b.constU64(1));
                try b.writeVar(state.skip, b.current_block, next);
                break :blk ready;
            } else blk: {
                const n = try remainingAt(self, spec, stage.previous);
                break :blk try b.cmp(.cmp_eq, try b.urem(n, state.width), skip);
            };
            const accepted = try b.createBlock();
            try b.branch(take, accepted, header);
            b.switchToBlock(accepted);
            try b.sealBlock(accepted);
            return item;
        },
        .take, .skip => |remaining| {
            const n = try self.b.readVar(remaining, self.b.current_block);
            const one = try self.b.constU64(1);
            if (stage.op == .take) {
                try self.b.writeVar(remaining, self.b.current_block, try self.b.sub(n, one));
            } else {
                const zero = try self.b.constU64(0);
                const keep = try self.b.cmp(.cmp_eq, n, zero);
                try self.b.writeVar(remaining, self.b.current_block, try self.b.select(.u64, keep, zero, try self.b.sub(n, one)));
                const accepted = try self.b.createBlock();
                try self.b.branch(keep, accepted, header);
                self.b.switchToBlock(accepted);
                try self.b.sealBlock(accepted);
            }
            return item;
        },
        .filter_map => |node| {
            const opt = try node.invoke(self, item, typeck.TY_ERROR);
            if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
            const accepted = try self.b.createBlock();
            try self.b.branch(try self.b.load64(opt.val, 0), accepted, header);
            self.b.switchToBlock(accepted);
            try self.b.sealBlock(accepted);
            return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        },
        .zip => |rhs| {
            var side = rhs;
            if (rhs.zip_reverse != spec.reverse) side.reverse = !side.reverse;
            const opt = try self.consumeIterator(side, .next, typeck.TY_ERROR);
            const some = try self.b.createBlock();
            try self.b.branch(try self.b.load64(opt.val, 0), some, done);
            self.b.switchToBlock(some);
            try self.b.sealBlock(some);
            return self.tuplePair(item, try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]));
        },
        .map => |node| return node.invoke(self, item, spec.item_hint),
        .copy => |clone| {
            const ty = self.tctx.derefType(item.ty);
            const value = try self.emitLoadTyped(item.val, 0, ty);
            if (clone) return self.emitDeepClone(value, ty);
            return value;
        },
        .filter => |node| {
            try self.filterItem(node, item, header);
            return item;
        },
        .take_while => |node| {
            try self.filterItem(node, item, done);
            return item;
        },
        .skip_while => |sw| {
            const skipping = try self.b.readVar(sw.active, self.b.current_block);
            const check_blk = try self.b.createBlock();
            const pass_blk = try self.b.createBlock();
            try self.b.branch(skipping, check_blk, pass_blk);
            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const layout = self.tctx.layoutOf(item.ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(slot, 0, item.ty, item);
            const pred = try sw.pred.invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
            const stop_blk = try self.b.createBlock();
            try self.b.branch(try self.toScalar(pred), header, stop_blk);
            self.b.switchToBlock(stop_blk);
            try self.b.sealBlock(stop_blk);
            try self.b.writeVar(sw.active, stop_blk, try self.b.constU64(0));
            try self.b.jump(pass_blk);
            self.b.switchToBlock(pass_blk);
            try self.b.sealBlock(pass_blk);
            return item;
        },
        .enumerate => |state| {
            var i = try self.b.readVar(state.counter, self.b.current_block);
            if (state.reverse == spec.reverse) {
                try self.b.writeVar(state.counter, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
            } else {
                i = try self.b.add(i, try remainingAt(self, spec, stage.previous));
            }
            return self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i }, item);
        },
    }
}

pub fn collectItem(self: *FnLowerer, result: *Val, item: Val) anyerror!void {
    switch (self.tctx.types.items(.tag)[result.ty]) {
        .map_ty => {
            const k = self.tupleField(item.ty, 0) orelse return error.UnsupportedConstruct;
            const v = self.tupleField(item.ty, 1) orelse return error.UnsupportedConstruct;
            _ = try self.collectionInsert(result.*, try self.emitLoadTyped(item.val, k.offset, k.ty), try self.emitLoadTyped(item.val, v.offset, v.ty));
            if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR and self.tctx.types.items(.b)[result.ty] == typeck.TY_ERROR)
                result.ty = try self.tctx.internMap(self.gpa, k.ty, v.ty);
        },
        .set_ty => {
            _ = try self.collectionInsert(result.*, item, null);
            if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR)
                result.ty = try self.tctx.internSet(self.gpa, item.ty);
        },
        .string_ty => switch (item.ty) {
            typeck.TY_U8 => try self.pushVec(result.*, item),
            typeck.TY_CHAR => try self.pushChar(result.*, try self.toScalar(item)),
            else => try self.extendVec(result.*, item),
        },
        .vec_ty => {
            if (self.isDeque(result.ty)) {
                result.ty = try self.tctx.internDeque(self.gpa, item.ty);
                try self.pushDeque(result.*, item, false);
            } else {
                result.ty = try self.tctx.internVec(self.gpa, item.ty);
                try self.pushVec(result.*, item);
            }
        },
        else => return error.UnsupportedConstruct,
    }
}

pub const IterCmp = enum { cmp, partial_cmp, eq, ne, lt, le, gt, ge };

pub fn compareIterators(self: *FnLowerer, lhs: IterSpec, rhs: IterSpec, op: IterCmp) anyerror!Val {
    const b = &self.b;
    const header = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const left = try self.consumeIterator(lhs, .next, typeck.TY_ERROR);
    const right = try self.consumeIterator(rhs, .next, typeck.TY_ERROR);
    // Option orders None before Some and compares only live payloads.
    // Equal Some pairs advance, while two exhausted cursors finish equal.
    const order: FnLowerer.KeyOrder = if (op == .eq or op == .ne)
        .{ .equal = try self.emitGenericEq(left, right), .less = NONE }
    else
        try self.compareKeys(left, right);
    const same = order.equal;
    try b.branch(try b.bitAnd(same, try b.load64(left.val, 0)), header, done);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const result = switch (op) {
        .cmp => return self.orderingValue(order),
        .partial_cmp => return self.emitOptionSome(try self.orderingValue(order), typeck.TY_ERROR),
        .eq => same,
        .ne => try b.cmp(.cmp_eq, same, try b.constU64(0)),
        .lt => order.less,
        .le => try b.bitOr(order.less, same),
        .gt => try b.cmp(.cmp_eq, try b.bitOr(order.less, same), try b.constU64(0)),
        .ge => try b.cmp(.cmp_eq, order.less, try b.constU64(0)),
    };
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
}

pub fn chainRangeHint(self: *FnLowerer, spec: IterSpec) !TypeId {
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) {
        if (!preservesItem(self.adapters.items[id])) return typeck.TY_ERROR;
    }
    if (spec.flat_map != null) return typeck.TY_ERROR;
    if (spec.builtin == .chain) {
        const left = self.iterators.get(spec.source.val) orelse return typeck.TY_ERROR;
        return chainRangeHint(self, left);
    }
    const ty = self.tctx.derefAll(spec.source.ty);
    if (ty >= self.tctx.types.len or spec.builtin != .none or spec.mode != .elements) return typeck.TY_ERROR;
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .range_ty) return ty;
    if (spec.borrow or (tag != .array and tag != .vec_ty)) return typeck.TY_ERROR;
    const elem = self.tctx.types.items(.a)[ty];
    if (!self.tctx.isInt(elem)) return typeck.TY_ERROR;
    return self.tctx.internRangeKind(self.gpa, elem, .exclusive);
}

pub fn chainNext(self: *FnLowerer, spec: IterSpec, rhs: ValueId) anyerror!Val {
    // Each child owns its adapters. Fuse the left cursor on its first None.
    const left = try self.b.createBlock();
    const right = try self.b.createBlock();
    const join = try self.b.createBlock();
    const selected = self.allocVarId();
    const fused = if (spec.reverse) spec.end else spec.index;
    try self.b.branch(try self.b.readVar(fused, self.b.current_block), right, left);
    self.b.switchToBlock(left);
    try self.b.sealBlock(left);
    var first = self.iterators.get(if (spec.reverse) rhs else spec.source.val) orelse return error.UnsupportedConstruct;
    if (spec.reverse) first.reverse = !first.reverse;
    const a = try self.consumeIterator(first, .next, typeck.TY_ERROR);
    try self.b.writeVar(selected, self.b.current_block, a.val);
    try self.b.branch(try self.b.load64(a.val, 0), join, right);

    self.b.switchToBlock(right);
    try self.b.sealBlock(right);
    try self.b.writeVar(fused, right, try self.b.constU64(1));
    var other = self.iterators.get(if (spec.reverse) spec.source.val else rhs) orelse return error.UnsupportedConstruct;
    if (spec.reverse) other.reverse = !other.reverse;
    other.item_hint = self.tctx.types.items(.a)[a.ty];
    const b = try self.consumeIterator(other, .next, typeck.TY_ERROR);
    if (a.ty != b.ty) return error.UnsupportedConstruct;
    try self.b.writeVar(selected, self.b.current_block, b.val);
    try self.b.jump(join);
    self.b.switchToBlock(join);
    try self.b.sealBlock(join);
    return .{ .kind = .agg_ptr, .ty = a.ty, .val = try self.b.readVar(selected, join) };
}

pub fn bindCaptures(self: *FnLowerer, env_ptr: ValueId, captures: []const CaptureField) !void {
    for (captures) |cf| {
        // FnMut calls must update the same capture storage on every invocation.
        const slot_ptr = if (cf.by_slot_ptr)
            try self.b.load64(env_ptr, cf.field_offset)
        else
            try self.b.gep(env_ptr, try self.b.constU64(cf.field_offset), 1);
        const kind: LocalKind = if (cf.is_pair) pairLocal(self.tctx, cf.ty, true) else if (self.tctx.isAggregate(cf.ty)) .agg_slot else .scalar_slot;
        try self.locals.append(self.gpa, .{ .name = cf.name, .kind = kind, .ty = cf.ty, .slot_a = slot_ptr });
    }
}

pub fn generatorHint(self: *FnLowerer, spec: IterSpec, consumer: Consumer, hint: TypeId) TypeId {
    var cursor = spec.last;
    while (cursor) |id| {
        const stage = self.adapters.items[id];
        if (!preservesItem(stage)) return typeck.TY_ERROR;
        cursor = stage.previous;
    }
    if (hint < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[hint];
        if ((consumer == .collect and tag == .vec_ty) or (consumer == .next and tag == .option_ty))
            return self.tctx.types.items(.a)[hint];
    }
    return spec.item_hint;
}

pub fn fromFnItem(self: *FnLowerer, spec: IterSpec, elem: TypeId, exhausted: BlockId) anyerror!Val {
    const hint = if (elem == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internOption(self.gpa, elem);
    const env = if (spec.source.kind == .void_val) null else spec.source;
    const opt = try spec.builtin.from_fn.invokeWithEnv(self, null, hint, env);
    if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
    const some = try self.b.createBlock();
    try self.b.branch(try self.b.load64(opt.val, 0), some, exhausted);
    self.b.switchToBlock(some);
    try self.b.sealBlock(some);
    return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
}

pub fn ownsDeque(self: *FnLowerer, spec: IterSpec) bool {
    return spec.builtin == .none and spec.flat_map == null and !spec.borrow and self.isDeque(spec.source.ty);
}

// Both forward and reverse consumers leave a single logical interval.
pub fn dropDequeIterator(self: *FnLowerer, spec: IterSpec) anyerror!void {
    const sequence = spec.source;
    const b = &self.b;
    const first = try b.readVar(spec.index, b.current_block);
    const end = try b.readVar(spec.end, b.current_block);
    try b.store64(sequence.val, try self.dequeIndex(sequence, first), 24);
    try b.store64(sequence.val, try b.sub(end, first), 8);
    try self.dropValue(sequence);
}
