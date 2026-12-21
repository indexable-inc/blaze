const lowerOwnedArgument = @import("../call/construct.zig").lowerOwnedArgument;
const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const ssa = root.ssa;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const emitSwapBytes = @import("ordering.zig").emitSwapBytes;

pub fn newVec(self: *FnLowerer, elem: TypeId) !Val {
    return self.newBuffer(try self.tctx.internVec(self.gpa, elem));
}

pub fn newDeque(self: *FnLowerer, elem: TypeId) !Val {
    return self.newBuffer(try self.tctx.internDeque(self.gpa, elem));
}

// Both push and assignment can fill the element hole of Vec<...Vec<_>>.
// The already emitted outer vector headers have a fixed layout.
pub fn refinesVecElem(self: *FnLowerer, expected: TypeId, inferred: TypeId) bool {
    var target = expected;
    var actual = inferred;
    while (target != actual and self.tctx.types.items(.tag)[target] == .vec_ty and
        self.tctx.types.items(.tag)[actual] == .vec_ty and
        self.tctx.types.items(.b)[target] != 1 and self.tctx.types.items(.b)[target] == self.tctx.types.items(.b)[actual])
    {
        target = self.bufferElem(target);
        actual = self.bufferElem(actual);
    }
    if (self.tctx.types.items(.tag)[target] == .tuple and self.tctx.types.items(.tag)[actual] == .tuple)
        return FnLowerer.typeHasUnknown(self.tctx, target) and !FnLowerer.typeHasUnknown(self.tctx, actual);
    return target == typeck.TY_ERROR and actual != typeck.TY_ERROR;
}

pub fn inferVecReceiver(self: *FnLowerer, node: NodeIndex, recv: Val, elem: TypeId) !Val {
    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const ty = if (self.isDeque(recv.ty)) try self.tctx.internDeque(self.gpa, elem) else try self.tctx.internVec(self.gpa, elem);
    var pending = recv.pending_stride;
    const name = try self.localPathSym(node);
    if (name != .empty) {
        const i = self.localIndex(name) orelse return error.UnknownVariable;
        const local = &self.locals.items[i];
        const borrowed = self.tctx.types.items(.tag)[local.ty] == .ref_mut;
        const base = if (borrowed) self.tctx.derefType(local.ty) else local.ty;
        if ((recv.ty != local.ty and recv.ty != base) or self.tctx.types.items(.tag)[base] != .vec_ty)
            return error.UnsupportedConstruct;
        local.ty = if (borrowed) try self.tctx.internRef(self.gpa, ty, true) else ty;
        pending = local.pending_stride;
        local.pending_stride = null;
    } else if (node != parser.null_node) {
        // A Vec header has a fixed layout. Refining a borrowed empty
        // vector can therefore update its owning map without moving entries.
        const a = self.ast();
        const lhs = a.nodes.items(.lhs);
        const main = a.nodes.items(.main_tok);
        var base = node;
        for ([_][]const u8{ "unwrap", "get_mut" }) |method| {
            if (a.nodes.items(.tag)[base] != .expr_method_call or
                !std.mem.eql(u8, self.tokSlice(main[base]), method)) break;
            base = lhs[base];
        } else {
            if (self.localIndex(try self.localPathSym(base))) |i| {
                const local = &self.locals.items[i];
                const types = &self.tctx.types;
                if (types.items(.tag)[local.ty] == .map_ty and types.items(.b)[local.ty] == self.tctx.derefAll(recv.ty))
                    local.ty = try self.tctx.internMap(self.gpa, types.items(.a)[local.ty], ty);
            }
        }
    }
    if (pending) |fixup| {
        const stride = switch (fixup) {
            .reserve => |id| id,
            // Aggregate elements need deep cloning, not a byte copy.
            .clone => |id| if (self.tctx.isAggregate(elem)) return error.UnsupportedConstruct else id,
        };
        self.b.insts.set(stride, ssa.Inst.makeConst(.u64, @max(1, self.tctx.layoutOf(elem).size)));
    }
    return .{ .kind = .agg_ptr, .val = recv.val, .ty = ty };
}

pub fn truncateVec(self: *FnLowerer, vec: Val, elem: TypeId, len: ValueId, keep: ValueId) !void {
    const b = &self.b;
    try b.store64(vec.val, keep, 8);
    if (self.mayNeedDrop(elem)) {
        const tail = try b.gep(try b.load64(vec.val, 0), keep, @max(1, self.tctx.layoutOf(elem).size));
        try self.dropSequence(tail, try b.sub(len, keep), null, elem);
    }
}

pub fn resizeVec(self: *FnLowerer, vec: Val, elem: TypeId, n: ValueId, arg: NodeIndex, input: ?Val) anyerror!void {
    const b = &self.b;
    // Evaluate the seed even on shrink and detach it before reallocation.
    const seed: ?Val = if (input) |raw| blk: {
        const v = try self.coercePair(raw, elem);
        break :blk if (v.kind == .agg_ptr) try self.emitSnapshot(v.val, elem) else v;
    } else null;
    const len = try b.load64(vec.val, 8);
    const grow = try b.createBlock();
    const shrink = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, n), grow, shrink);
    b.switchToBlock(shrink);
    try b.sealBlock(shrink);
    try self.truncateVec(vec, elem, len, n);
    if (seed) |value| try self.dropValue(value);
    try b.jump(done);

    b.switchToBlock(grow);
    try b.sealBlock(grow);
    _ = try self.reserveVec(vec, elem, try b.sub(n, len));
    const ptr = try b.load64(vec.val, 0);
    try self.fillRange(ptr, elem, len, n, if (seed) |value| .{ .value = value } else .{ .generator = arg }, vec.val);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub const FillSource = union(enum) { value: Val, generator: NodeIndex };

// A Vec grows into uninitialized storage. A slice replaces live elements.
pub fn fillRange(self: *FnLowerer, ptr: ValueId, elem: TypeId, len: ValueId, n: ValueId, source: FillSource, header: ?ValueId) anyerror!void {
    const b = &self.b;
    const drop_old = header == null and self.mayNeedDrop(elem);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const one = try b.constU64(1);
    // Rust moves the original value into the last slot.
    const end = if (source == .value) try b.sub(n, one) else n;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const finish = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, len);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, end), body, finish);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const item = switch (source) {
        .value => |value| try self.emitDeepClone(value, elem),
        .generator => |node| try self.invokeInlineCallableZero(node, elem),
    };
    if (!self.isTerminated()) {
        const slot = try b.gep(ptr, i, stride);
        if (drop_old) try self.visitField(null, slot, 0, elem);
        try self.emitStoreTyped(slot, 0, elem, item);
        const next = try b.add(i, one);
        if (header) |vec| try b.store64(vec, next, 8);
        try b.writeVar(index, b.current_block, next);
        try b.jump(check);
    }
    try b.sealBlock(check);
    b.switchToBlock(finish);
    try b.sealBlock(finish);
    if (source == .value) {
        const last = try b.gep(ptr, end, stride);
        if (drop_old) try self.visitField(null, last, 0, elem);
        try self.emitStoreTyped(last, 0, elem, source.value);
        if (header) |vec| try b.store64(vec, n, 8);
    }
}

pub fn changeVecCapacity(self: *FnLowerer, vec: Val, amount: ValueId, grow: bool) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const len = try b.load64(vec.val, 8);
    const cap = try b.load64(vec.val, 16);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const target = if (grow) blk: {
        const needed = try b.add(len, amount);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, len, needed));
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, needed, try b.constU64(@as(u64, std.math.maxInt(i64)) / stride)));
        break :blk needed;
    } else try b.select(.u64, try b.cmp(.cmp_ult, amount, len), len, amount);
    const needed_change = if (grow) try b.cmp(.cmp_ult, cap, target) else try b.cmp(.cmp_ult, target, cap);
    try replaceStorage(self, vec, cap, target, needed_change);
}

fn linearizeDeque(self: *FnLowerer, vec: Val) !void {
    const b = &self.b;
    const cap = try b.load64(vec.val, 16);
    try replaceStorage(self, vec, cap, cap, try b.load64(vec.val, 24));
}

fn replaceStorage(self: *FnLowerer, vec: Val, cap: ValueId, target: ValueId, needed: ValueId) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const replace = try b.createBlock();
    const allocate = try b.createBlock();
    const commit = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(needed, replace, done);
    b.switchToBlock(replace);
    try b.sealBlock(replace);
    const next = try self.newBuffer(self.tctx.derefAll(vec.ty));
    try b.branch(target, allocate, commit);
    b.switchToBlock(allocate);
    try b.sealBlock(allocate);
    const bytes = try b.mul(target, try b.constU64(stride));
    try b.store64(next.val, try b.call(try self.helper(.box_alloc), .ptr, &.{bytes}), 0);
    try b.store64(next.val, target, 16);
    if (self.isDeque(vec.ty)) {
        for (try self.dequeSlices(vec)) |run| try self.extendBuffer(next, run, .move);
    } else try self.extendBuffer(next, vec, .move);
    try b.jump(commit);
    b.switchToBlock(commit);
    try b.sealBlock(commit);
    // The new mapping owns all live elements. Release only the old storage.
    try self.dropSequence(try b.load64(vec.val, 0), try b.constU64(0), cap, elem);
    try self.emitCopyBytes(vec.val, next.val, if (self.isDeque(vec.ty)) 32 else 24);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn reserveVec(self: *FnLowerer, vec: Val, elem: TypeId, count: ValueId) !ValueId {
    const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
    _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ vec.val, stride, count });
    return stride;
}

pub fn isDeque(self: *FnLowerer, ty: TypeId) bool {
    const base = self.tctx.derefAll(ty);
    return base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .vec_ty and self.tctx.types.items(.b)[base] == 2;
}

// Logical offsets through len cross the allocation boundary at most once.
pub fn dequeIndex(self: *FnLowerer, vec: Val, index: ValueId) !ValueId {
    const b = &self.b;
    const head = try b.load64(vec.val, 24);
    const room = try b.sub(try b.load64(vec.val, 16), head);
    return b.select(.u64, try b.cmp(.cmp_ult, index, room), try b.add(head, index), try b.sub(index, room));
}

pub fn dequePtr(self: *FnLowerer, vec: Val, index: ValueId) !ValueId {
    const stride = @max(1, self.tctx.layoutOf(self.bufferElem(vec.ty)).size);
    return self.b.gep(try self.b.load64(vec.val, 0), try self.dequeIndex(vec, index), stride);
}

fn growFullDeque(self: *FnLowerer, vec: Val, len: ValueId) !void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const cap = try b.load64(vec.val, 16);
    const head = try b.load64(vec.val, 24);
    const one = try b.constU64(1);
    const grow = try b.createBlock();
    const insert = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, len, cap), grow, insert);
    b.switchToBlock(grow);
    try b.sealBlock(grow);
    // Only grow a full ring. Vec reserve copies every physical slot and
    // at least doubles capacity, so [0, head) fits past the old end.
    const stride = try self.reserveVec(vec, elem, one);
    const data = try b.load64(vec.val, 0);
    const tail = try b.gep(data, cap, @max(1, self.tctx.layoutOf(elem).size));
    try self.moveBytes(tail, data, try b.mul(head, stride), null);
    try b.jump(insert);
    b.switchToBlock(insert);
    try b.sealBlock(insert);
}

pub fn pushDeque(self: *FnLowerer, vec: Val, input: Val, front: bool) !void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, elem) else input;
    const len = try b.load64(vec.val, 8);
    try growFullDeque(self, vec, len);
    const head = try b.load64(vec.val, 24);
    const one = try b.constU64(1);
    const zero = try b.constU64(0);
    if (front) {
        const end = try b.select(.u64, try b.cmp(.cmp_eq, head, zero), try b.load64(vec.val, 16), head);
        try b.store64(vec.val, try b.sub(end, one), 24);
    }
    try self.emitStoreTyped(try self.dequePtr(vec, if (front) zero else len), 0, elem, value);
    try b.store64(vec.val, try b.add(len, one), 8);
}

// Traverse the affected logical suffix in overlap-safe order, even across head.
fn editDequeTail(self: *FnLowerer, vec: Val, start: ValueId, end: ValueId, action: enum { insert, remove, drop }) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const cursor = self.allocVarId();
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const reverse = action == .insert;
    const one = try b.constU64(1);
    try b.writeVar(cursor, b.current_block, if (reverse) end else start);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(cursor, check);
    try b.branch(try b.cmp(.cmp_ult, if (reverse) start else i, if (reverse) i else end), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try self.dequePtr(vec, i);
    if (action == .drop) {
        try self.visitField(null, ptr, 0, elem);
    } else {
        const other = try self.dequePtr(vec, try b.sub(i, one));
        try self.emitCopyBytes(if (reverse) ptr else other, if (reverse) other else ptr, self.tctx.layoutOf(elem).size);
    }
    try b.writeVar(cursor, b.current_block, if (reverse) try b.sub(i, one) else try b.add(i, one));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dequeMethod(self: *FnLowerer, node: NodeIndex, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const eq = std.mem.eql;
    const elem = self.bufferElem(recv.ty);
    const b = &self.b;
    if (args.len == 1 and (eq(u8, name, "push_front") or eq(u8, name, "push_back"))) {
        const value = try self.lowerExprWithHint(args[0], elem);
        try self.consumeLocal(args[0], .move);
        const dest = if (self.refinesVecElem(elem, value.ty)) try self.inferVecReceiver(node, recv, value.ty) else recv;
        try self.pushDeque(dest, value, eq(u8, name, "push_front"));
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const operation = @import("../call/registry.zig").operation(name);
    if (operation == .iter or operation == .iter_mut or operation == .into_iter) return null;
    const unit = Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    if (args.len == 0) {
        if (eq(u8, name, "len") or eq(u8, name, "capacity"))
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.load64(recv.val, if (eq(u8, name, "len")) 8 else 16) };
        if (eq(u8, name, "is_empty"))
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.load64(recv.val, 8), zero) };
        if (eq(u8, name, "as_slices")) {
            var runs = try self.dequeSlices(recv);
            const view = try self.tctx.internRef(self.gpa, runs[0].ty, false);
            runs[0].ty = view;
            runs[1].ty = view;
            return try self.tuplePair(runs[0], runs[1]);
        }
        if (eq(u8, name, "make_contiguous")) {
            try linearizeDeque(self, recv);
            const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), true);
            return .{ .kind = .slice, .ty = ty, .val = try b.load64(recv.val, 0), .len = try b.load64(recv.val, 8) };
        }
    }
    if ((args.len == 0 and eq(u8, name, "clear")) or (args.len == 1 and eq(u8, name, "truncate"))) {
        const n = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const old = try b.load64(recv.val, 8);
        const kept = try b.select(.u64, try b.cmp(.cmp_ult, n, old), n, old);
        try b.store64(recv.val, kept, 8);
        if (self.mayNeedDrop(elem)) try editDequeTail(self, recv, kept, old, .drop);
        try b.store64(recv.val, try b.select(.u64, kept, try b.load64(recv.val, 24), zero), 24);
        return unit;
    }
    if (args.len == 1 and eq(u8, name, "contains")) {
        const target = try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, elem, false)) orelse return try self.poisonVal();
        const runs = try self.dequeSlices(recv);
        const first = try self.sequenceContains(runs[0], elem, target);
        const check_second = try b.createBlock();
        const done = try b.createBlock();
        const found = self.allocVarId();
        try b.writeVar(found, b.current_block, first.val);
        try b.branch(first.val, done, check_second);
        b.switchToBlock(check_second);
        try b.sealBlock(check_second);
        const second = try self.sequenceContains(runs[1], elem, target);
        try b.writeVar(found, b.current_block, second.val);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(found, done) };
    }
    if (args.len == 2 and eq(u8, name, "swap")) {
        const i = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const j = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
        const count = try b.load64(recv.val, 8);
        try self.emitBoundsCheck(try b.cmp(.cmp_ult, i, count));
        try self.emitBoundsCheck(try b.cmp(.cmp_ult, j, count));
        const layout = self.tctx.layoutOf(elem);
        if (layout.size != 0) {
            const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
            try emitSwapBytes(self, try self.dequePtr(recv, i), try self.dequePtr(recv, j), tmp, layout.size);
        }
        return unit;
    }
    if (args.len == 2 and eq(u8, name, "insert")) {
        const i = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const input = try lowerOwnedArgument(self, args[1], elem) orelse return try self.poisonVal();
        const dest = if (self.refinesVecElem(elem, input.ty)) try self.inferVecReceiver(node, recv, input.ty) else recv;
        const item = self.bufferElem(dest.ty);
        const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, item) else input;
        const count = try b.load64(dest.val, 8);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, i, count));
        try growFullDeque(self, dest, count);
        try editDequeTail(self, dest, i, count, .insert);
        try self.emitStoreTyped(try self.dequePtr(dest, i), 0, item, value);
        try b.store64(dest.val, try b.add(count, one), 8);
        return unit;
    }
    if (args.len == 1 and eq(u8, name, "append")) {
        const hint = try self.tctx.internRef(self.gpa, self.tctx.derefAll(recv.ty), true);
        const other = try lowerArgument(self, args[0], hint) orelse return try self.poisonVal();
        if (!self.isDeque(other.ty)) return error.UnsupportedConstruct;
        const item = self.bufferElem(other.ty);
        const dest = if (self.refinesVecElem(elem, item)) try self.inferVecReceiver(node, recv, item) else recv;
        if (self.bufferElem(dest.ty) != item) return error.UnsupportedConstruct;
        try linearizeDeque(self, dest);
        for (try self.dequeSlices(other)) |run| try self.extendBuffer(dest, run, .move);
        try b.store64(other.val, zero, 8);
        try b.store64(other.val, zero, 24);
        return unit;
    }
    const fallible = eq(u8, name, "try_reserve") or eq(u8, name, "try_reserve_exact");
    const reserve = fallible or eq(u8, name, "reserve") or eq(u8, name, "reserve_exact");
    if ((args.len == 1 and (reserve or eq(u8, name, "shrink_to"))) or (args.len == 0 and eq(u8, name, "shrink_to_fit"))) {
        const amount = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        if (elem == typeck.TY_ERROR) {
            if (reserve) {
                const i = self.localIndex(try self.localPathSym(node)) orelse return error.UnsupportedConstruct;
                if (self.locals.items[i].pending_stride != null) return error.UnsupportedConstruct;
                self.locals.items[i].pending_stride = .{ .reserve = try self.reserveVec(recv, elem, amount) };
            }
        } else try self.changeVecCapacity(recv, amount, reserve);
        if (fallible) return try self.emitResultOk(unit, try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_VOID));
        return unit;
    }
    const remove = eq(u8, name, "remove");
    const pop = remove or eq(u8, name, "pop_front") or eq(u8, name, "pop_back");
    const back = eq(u8, name, "back") or eq(u8, name, "back_mut") or eq(u8, name, "pop_back");
    const get = remove or eq(u8, name, "get") or eq(u8, name, "get_mut");
    if (get) {
        if (args.len != 1) return error.UnsupportedConstruct;
    } else if (args.len != 0 or !(pop or back or eq(u8, name, "front") or eq(u8, name, "front_mut"))) return null;

    const offset = if (get) try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE)) else zero;
    const len = try b.load64(recv.val, 8);
    const present = try b.cmp(.cmp_ult, offset, len);
    const last = try b.sub(len, one);
    const ptr = try self.dequePtr(recv, try b.select(.u64, present, if (back) last else offset, zero));
    if (!pop) {
        const ref = try self.tctx.internRef(self.gpa, elem, std.mem.endsWith(u8, name, "_mut"));
        return try self.emitTaggedOption(.{ .kind = .scalar, .ty = ref, .val = ptr }, ref, present);
    }
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, elem));
    const some = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(present, some, done);
    b.switchToBlock(some);
    try b.sealBlock(some);
    try b.store64(result.val, one, 0);
    try self.emitStoreTyped(result.val, 8, elem, try self.emitLoadTyped(ptr, 0, elem));
    if (remove) {
        try editDequeTail(self, recv, try b.add(offset, one), len, .remove);
    } else if (!back) try b.store64(recv.val, try self.dequeIndex(recv, one), 24);
    try b.store64(recv.val, last, 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

/// Split the live range at the allocation boundary. The second run
/// always starts at the allocation base, even when its length is zero.
pub fn dequeSlices(self: *FnLowerer, vec: Val) ![2]Val {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const slice = try self.tctx.internSlice(self.gpa, elem);
    const ptr = try b.load64(vec.val, 0);
    const len = try b.load64(vec.val, 8);
    const cap = try b.load64(vec.val, 16);
    const head = try b.load64(vec.val, 24);
    const room = try b.sub(cap, head);
    const first = try b.select(.u64, try b.cmp(.cmp_ult, len, room), len, room);
    const start = try b.gep(ptr, head, @max(1, self.tctx.layoutOf(elem).size));
    return .{
        .{ .kind = .slice, .ty = slice, .val = start, .len = first },
        .{ .kind = .slice, .ty = slice, .val = ptr, .len = try b.sub(len, first) },
    };
}

// A first typed use can constrain an unsuffixed vec! initializer. Reject
// annotated vectors and previous uses that already depend on its layout.
pub fn refineIntegerBuffer(self: *FnLowerer, node: NodeIndex, recv: Val, elem: TypeId, use: enum { pointer, slice }) !Val {
    const tc = self.tctx;
    if (tc.types.items(.tag)[recv.ty] != .vec_ty or self.bufferElem(recv.ty) != typeck.TY_U64) return recv;
    if (!tc.isInt(elem) or tc.layoutOf(elem).size > 8 or elem == typeck.TY_U64) return recv;
    const name = try self.localPathSym(node);
    if (name == .empty or self.macro_ast != null) return recv;
    const tree = self.ast();
    const tags = tree.nodes.items(.tag);
    var prev = node;
    while (prev > 0) {
        prev -= 1;
        if (tags[prev] == .expr_path and try self.localPathSym(prev) == name) return recv;
        if (tags[prev] != .stmt_let) continue;
        const info = tree.letInfo(prev);
        if (info.pat == parser.null_node or try typeck.extractPatNameInAst(tree, self.gpa, self.ws, self.file_id, info.pat) != name) continue;
        if (info.ty != parser.null_node or info.init_expr == parser.null_node or tags[info.init_expr] != .expr_macro_call) return recv;
        const start = tree.nodes.items(.main_tok)[info.init_expr];
        const end = tree.nodes.items(.rhs)[info.init_expr];
        const tokens = self.lexed().tokens.items(.tag);
        if (start + 3 >= end or !std.mem.eql(u8, self.tokSlice(start), "vec") or tokens[start + 1] != .bang or tokens[start + 3] != .int_lit) return recv;
        const first = self.tokSlice(start + 3);
        if (root.intLiteralSuffix(first) != null) return recv;
        const zeroed = start + 5 < end and tokens[start + 4] == .semi and std.mem.eql(u8, first, "0");
        if (!zeroed and use == .pointer) return recv;
        const stride = tc.layoutOf(elem).size;
        const old_stride = tc.layoutOf(self.bufferElem(recv.ty)).size;
        if (!zeroed and stride < old_stride) {
            // A loop could run the conversion again on already packed storage.
            if (self.loops.items.len != 0) return error.UnsupportedConstruct;
            // Existing slots were initialized at the default width. Packing
            // forward never clobbers an unread slot, even in place.
            const prefix = try self.coerceToByteSlice(recv);
            try self.transferElements(prefix.val, prefix, elem, .narrow);
            const capacity = try self.b.load64(recv.val, 16);
            try self.b.store64(recv.val, try self.b.mul(capacity, try self.b.constU64(old_stride / stride)), 16);
        }
        return self.inferVecReceiver(node, recv, elem);
    }
    return recv;
}
