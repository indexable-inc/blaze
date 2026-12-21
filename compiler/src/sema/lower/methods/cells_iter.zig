const lowerOwnedArgument = @import("../call/construct.zig").lowerOwnedArgument;
const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const ReaderAdapterOp = FnLowerer.ReaderAdapterOp;
const poisonErrorType = @import("resolve_method.zig").poisonErrorType;
const conversionHint = @import("sequence.zig").conversionHint;
const SequenceComparison = @import("ordering.zig").SequenceComparison;
const Search = @import("ordering.zig").Search;
const formatBuilderField = @import("hash_format.zig").formatBuilderField;
const yieldAndRetry = @import("io.zig").yieldAndRetry;

pub fn dispatch(self: *FnLowerer, context: @import("dispatch.zig").Call, recv: Val) anyerror!Val {
    const call_node = context.call_node;
    const recv_node = context.recv_node;
    const meth_name = context.meth_name;
    const hint_ty = context.hint_ty;
    const recv_lv = context.recv_lv;
    const args = context.args;

    const cell_ty = self.tctx.derefAll(recv.ty);
    if (args.len == 0 and std.mem.eql(u8, meth_name, "get") and
        (self.tctx.types.items(.tag)[cell_ty] == .generic_param or self.tctx.isInt(cell_ty) or cell_ty == typeck.TY_CHAR or cell_ty == typeck.TY_ERROR))
    {
        if (try nonZeroParam(self, recv_node)) |primitive| {
            const raw = try self.loadThroughRefs(recv);
            if (raw.kind == .agg_ptr) return self.emitLoadTyped(raw.val, 0, primitive);
            return self.castValue(raw, primitive);
        }
    }
    if (args.len == 0) {
        if (self.tctx.structNameSym(cell_ty)) |sym| {
            const name = self.ws.interner.get(sym);
            if (std.mem.eql(u8, meth_name, "get")) {
                if (nonZeroField(self, cell_ty, name)) |field|
                    return self.emitLoadTyped((try self.loadThroughRefs(recv)).val, field.offset, field.ty);
            }
            if (std.mem.eql(u8, name, "PoisonError") or std.mem.eql(u8, name, "$sync::PoisonError")) {
                if (std.mem.eql(u8, meth_name, "to_string"))
                    return self.copyBuffer(try self.tctx.internString(self.gpa), try self.literalBytes("poisoned lock", typeck.TY_SLICE_U8));
                const taking = std.mem.eql(u8, meth_name, "into_inner");
                const mutable = std.mem.eql(u8, meth_name, "get_mut");
                if (taking or mutable or std.mem.eql(u8, meth_name, "get_ref")) {
                    const field = self.tctx.lookupStructFieldByIndex(cell_ty, 0) orelse return error.UnsupportedConstruct;
                    const base = if (recv.ty == cell_ty and recv.kind == .scalar)
                        if (recv_lv) |lv| lv.ptr else (try self.referenceValue(recv, mutable)).val
                    else
                        (try self.loadThroughRefs(recv)).val;
                    if (taking) {
                        try self.consumeLocal(recv_node, .move);
                        return self.emitLoadTyped(base, field.offset, field.ty);
                    }
                    return .{
                        .kind = .scalar,
                        .ty = try self.tctx.internRef(self.gpa, field.ty, mutable),
                        .val = try self.b.gep(base, try self.b.constU64(field.offset), 1),
                    };
                }
            }
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .weak_ty and args.len == 0) {
        const weak = try self.loadThroughRefs(recv);
        if (std.mem.eql(u8, meth_name, "clone")) return self.emitDeepClone(weak, weak.ty);
        if (std.mem.eql(u8, meth_name, "upgrade")) {
            const shared = try self.tctx.internArc(self.gpa, self.tctx.types.items(.a)[cell_ty]);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = shared, .val = weak.val }, typeck.TY_ERROR);
            const b = &self.b;
            const retry = try b.createBlock();
            const retain = try b.createBlock();
            const success = try b.createBlock();
            const done = try b.createBlock();
            const zero = try b.constU64(0);
            try b.store64(result.val, zero, 0);
            try b.branch(try b.cmp(.cmp_ne, weak.val, zero), retry, done);
            b.switchToBlock(retry);
            const strong = try b.sub(weak.val, try b.constU64(16));
            const count = try b.atomicLoad(.u64, strong);
            try b.branch(try b.cmp(.cmp_ne, count, zero), retain, done);
            b.switchToBlock(retain);
            try b.sealBlock(retain);
            const one = try b.constU64(1);
            const old = try b.atomicCas(.u64, strong, count, try b.add(count, one));
            try b.branch(try b.cmp(.cmp_eq, old, count), success, retry);
            try b.sealBlock(retry);
            b.switchToBlock(success);
            try b.sealBlock(success);
            try b.store64(result.val, one, 0);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return result;
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .mutex_ty) {
        const ref_cell = self.tctx.types.items(.b)[cell_ty] == 2;
        const rw = self.tctx.types.items(.b)[cell_ty] == 1;
        const replacing = ref_cell and args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const resetting = ref_cell and args.len == 0 and std.mem.eql(u8, meth_name, "take");
        const reading = if (ref_cell)
            std.mem.eql(u8, meth_name, "borrow") or std.mem.eql(u8, meth_name, "try_borrow")
        else
            rw and (std.mem.eql(u8, meth_name, "read") or std.mem.eql(u8, meth_name, "try_read"));
        const writing = if (ref_cell)
            std.mem.eql(u8, meth_name, "borrow_mut") or std.mem.eql(u8, meth_name, "try_borrow_mut")
        else if (rw)
            std.mem.eql(u8, meth_name, "write") or std.mem.eql(u8, meth_name, "try_write")
        else
            std.mem.eql(u8, meth_name, "lock") or std.mem.eql(u8, meth_name, "try_lock");
        const taking = std.mem.eql(u8, meth_name, "into_inner");
        const direct = taking or std.mem.eql(u8, meth_name, "get_mut");
        if (replacing or resetting or (args.len == 0 and (reading or writing or direct))) {
            const cell = try self.loadThroughRefs(recv);
            const inner = self.tctx.types.items(.a)[cell_ty];
            if (taking) try self.consumeLocal(recv_node, .move);
            const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
            if (replacing or resetting) {
                const replacement = if (replacing) (try lowerOwnedArgument(self, args[0], inner) orelse return self.poisonVal()) else try self.emitDefaultValue(inner);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(cell.val, 0), try self.b.constU64(0)));
                var old = try self.emitLoadTyped(ptr, 0, inner);
                if (old.kind == .agg_ptr) {
                    const layout = self.tctx.layoutOf(inner);
                    old.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
                    try self.emitCopyBytes(old.val, ptr, layout.size);
                }
                try self.emitStoreTyped(ptr, 0, inner, replacement);
                return old;
            }
            // Zero is free, positive counts are readers, all ones is a writer.
            const zero = try self.b.constU64(0);
            const writer = try self.b.constU64(std.math.maxInt(u64));
            const nonblocking = std.mem.startsWith(u8, meth_name, "try_");
            const atomic = !ref_cell and !direct;
            const retry = if (atomic and !nonblocking) try self.b.createBlock() else null;
            if (retry) |loop| {
                try self.b.jump(loop);
                self.b.switchToBlock(loop);
            }
            const prior = if (!atomic) try self.b.load64(cell.val, 0) else if (reading) try self.b.atomicLoad(.u64, cell.val) else zero;
            const free = if (reading) try self.b.cmp(.cmp_ult, prior, try self.b.constU64(std.math.maxInt(u64) - 1)) else try self.b.cmp(.cmp_eq, prior, zero);
            const increment = if (reading) try self.b.constU64(1) else writer;
            const available = if (atomic) blk: {
                // A saturated reader count or active writer must remain unchanged.
                const desired = try self.b.add(prior, try self.b.select(.u64, free, increment, zero));
                const observed = try self.b.atomicCas(.u64, cell.val, prior, desired);
                break :blk try self.b.bitAnd(free, try self.b.cmp(.cmp_eq, observed, prior));
            } else free;
            if (retry) |loop| {
                const wait = try self.b.createBlock();
                const acquired = try self.b.createBlock();
                try self.b.branch(available, acquired, wait);
                self.b.switchToBlock(wait);
                try self.b.sealBlock(wait);
                try yieldAndRetry(self, loop);
                self.b.switchToBlock(acquired);
                try self.b.sealBlock(acquired);
            } else if (!nonblocking) try self.emitBoundsCheck(available);
            if (taking) {
                const payload = try self.emitLoadTyped(ptr, 0, inner);
                return if (ref_cell) payload else self.emitResultOk(payload, try self.tctx.internResult(self.gpa, inner, try poisonErrorType(self, inner)));
            }
            const guard = try self.tctx.internRef(self.gpa, inner, !reading);
            const change = try self.b.select(.u64, available, increment, zero);
            if (atomic and self.lock_probe == call_node) {
                _ = try self.b.atomicRmwSub(.u64, cell.val, change);
            } else if (!direct and self.lock_probe != call_node) {
                const bound = self.lock_binding == call_node;
                const delta = try self.emitEntryAlloca(8, 8);
                try self.b.store64(delta, change, 0);
                if (!atomic) try self.b.store64(cell.val, try self.b.add(prior, change), 0);
                try self.held_locks.append(self.gpa, .{
                    .slot = cell.val,
                    .atomic = atomic,
                    .delta = delta,
                    .depth = self.loops.items.len,
                    .binding = if (bound) self.locals.items.len else null,
                    .guard_ty = guard,
                });
            }
            const reference = Val{ .kind = .scalar, .ty = guard, .val = ptr };
            if (ref_cell and !nonblocking) return reference;
            // A failed try-lock has no guard to recover.
            const err_ty = if (nonblocking) typeck.TY_ERROR else try poisonErrorType(self, guard);
            const result = try self.emitResultOk(reference, try self.tctx.internResult(self.gpa, guard, err_ty));
            if (nonblocking) try self.b.store64(result.val, try self.b.cmp(.cmp_eq, available, zero), 0);
            return result;
        }
    }
    if (self.tctx.structNameSym(cell_ty)) |once_sym| {
        if (std.mem.eql(u8, self.ws.interner.get(once_sym), "$std::sync::Once")) {
            const once = try self.loadThroughRefs(recv);
            if (args.len == 0 and std.mem.eql(u8, meth_name, "is_completed")) {
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.atomicLoad(.u64, once.val), try self.b.constU64(1)) };
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "call_once")) {
                const init_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const wait = try self.b.createBlock();
                const zero = try self.b.constU64(0);
                try self.b.jump(retry);
                self.b.switchToBlock(retry);
                const observed = try self.b.atomicCas(.u64, once.val, zero, try self.b.constU64(2));
                try self.b.branch(try self.b.cmp(.cmp_eq, observed, zero), init_blk, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, observed, try self.b.constU64(1)), done_blk, wait);
                self.b.switchToBlock(wait);
                try self.b.sealBlock(wait);
                try yieldAndRetry(self, retry);
                self.b.switchToBlock(init_blk);
                try self.b.sealBlock(init_blk);
                const cb = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                _ = switch (self.tctx.types.items(.tag)[cb.ty]) {
                    .closure_ty => try self.emitClosureCall(cb.ty, cb, &.{}, typeck.TY_VOID),
                    .fn_ptr => try self.emitFnPointerCall(cb, &.{}),
                    else => return error.UnsupportedConstruct,
                };
                if (!self.isTerminated()) {
                    try self.b.atomicStore(.u64, once.val, try self.b.constU64(1));
                    try self.b.jump(done_blk);
                }
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .once_lock_ty)
        return self.onceLockMethod(try self.loadThroughRefs(recv), meth_name, args);
    if (self.tctx.types.items(.tag)[cell_ty] == .atomic_ty)
        return self.atomicMethod(try self.loadThroughRefs(recv), meth_name, args);
    if (args.len == 2 and (std.mem.eql(u8, meth_name, "fetch_add") or std.mem.eql(u8, meth_name, "fetch_sub"))) {
        if (try nominalAtomic(self, cell_ty)) |atomic_ty| {
            var cell = try self.loadThroughRefs(recv);
            cell.ty = atomic_ty;
            return self.atomicMethod(cell, meth_name, args);
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .cell_ty) {
        const cell = try self.loadThroughRefs(recv);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "into_inner")) try self.consumeLocal(recv_node, .move);
        const inner = self.tctx.types.items(.a)[cell_ty];
        if (self.tctx.isMaybeUninit(cell_ty)) {
            if (args.len == 0 and (std.mem.eql(u8, meth_name, "assume_init") or std.mem.eql(u8, meth_name, "assume_init_read"))) {
                if (self.tctx.isAggregate(inner)) return self.emitSnapshot(cell.val, inner);
                return self.emitLoadTyped(cell.val, 0, inner);
            }
            const mut_ref = std.mem.eql(u8, meth_name, "assume_init_mut");
            if (args.len == 0 and (mut_ref or std.mem.eql(u8, meth_name, "assume_init_ref"))) {
                const ref_ty = try self.tctx.internRef(self.gpa, inner, mut_ref);
                return .{ .kind = .scalar, .ty = ref_ty, .val = cell.val };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "assume_init_drop")) {
                try self.dropValue(try self.emitLoadTyped(cell.val, 0, inner));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const mutable = std.mem.eql(u8, meth_name, "as_mut_ptr");
            if (args.len == 0 and (mutable or std.mem.eql(u8, meth_name, "as_ptr")))
                return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, inner, mutable), .val = cell.val };
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
                try self.emitStoreTyped(cell.val, 0, inner, (try lowerOwnedArgument(self, args[0], inner) orelse return self.poisonVal()));
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
            }
            return error.UnsupportedConstruct;
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "into_inner"))
            return self.emitLoadTyped(cell.val, 0, inner);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "get_mut"))
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
        const unsafe_cell = self.tctx.types.items(.b)[cell_ty] == 2;
        if (args.len == 0 and std.mem.eql(u8, meth_name, if (unsafe_cell) "get" else "as_ptr"))
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, inner, true), .val = cell.val };
        if (unsafe_cell) return error.UnsupportedConstruct;

        const replace = args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const take = args.len == 0 and std.mem.eql(u8, meth_name, "take");
        const set = args.len == 1 and std.mem.eql(u8, meth_name, "set");
        const get = args.len == 0 and std.mem.eql(u8, meth_name, "get");
        if (get) {
            if (!try self.isCopyPayload(inner)) return error.UnsupportedConstruct;
            return self.emitSnapshot(cell.val, inner);
        }
        if (set or replace or take) {
            // Evaluate first, since the argument can itself mutate this Cell.
            const next = if (take) try self.emitDefaultValue(inner) else (try lowerOwnedArgument(self, args[0], inner) orelse return self.poisonVal());
            // set is replace followed by dropping the displaced value. A
            // destructor observing this Cell must see the new payload.
            const old = if (set and try self.isCopyPayload(inner)) null else try self.emitSnapshot(cell.val, inner);
            try self.emitStoreTyped(cell.val, 0, inner, next);
            if (old) |value| {
                if (!set) return value;
                try self.dropValue(value);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
    }
    if (self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
        if (args.len == 1 and (std.mem.eql(u8, meth_name, "write_str") or std.mem.eql(u8, meth_name, "write_fmt") or std.mem.eql(u8, meth_name, "pad"))) {
            try self.extendVec(try self.loadThroughRefs(recv), (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return self.formatOk();
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_char")) {
            const ch = (try lowerArgument(self, args[0], typeck.TY_CHAR) orelse return self.poisonVal());
            try self.pushChar(try self.loadThroughRefs(recv), try self.toScalar(ch));
            return self.formatOk();
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "debug_struct")) {
            try self.extendVec(recv, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            try self.formatLiteral(recv, " { ");
            return recv;
        }
        if (args.len == 2 and std.mem.eql(u8, meth_name, "field")) {
            const key = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const value = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal());
            try self.extendVec(recv, key);
            try self.formatLiteral(recv, ": ");
            try formatBuilderField(self, recv, value);
            try self.formatLiteral(recv, ", ");
            return recv;
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "finish")) {
            try self.formatLiteral(recv, "}");
            return self.formatOk();
        }
    }
    if (self.tctx.isInt(recv.ty)) {
        if (try self.integerMethod(recv, meth_name, args)) |result| return result;
    }
    // Auto-deref `&int` receiver for methods like `w.to_le_bytes()` inside `.iter().flat_map(|w| w.to_le_bytes())`!
    const deref_int_ty = self.tctx.derefAll(recv.ty);
    if (deref_int_ty == typeck.TY_BOOL and args.len == 1 and
        (std.mem.eql(u8, meth_name, "then") or std.mem.eql(u8, meth_name, "then_some")))
    {
        const flag = try self.toScalar(try self.loadThroughRefs(recv));
        if (std.mem.eql(u8, meth_name, "then"))
            return self.lowerConditionalOption(flag, .{ .lazy = args[0] }, hint_ty);
        return self.lowerConditionalOption(flag, .{ .eager = args[0] }, hint_ty);
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "try_into") and deref_int_ty < self.tctx.types.len) {
        if (self.tctx.isInt(recv.ty)) {
            const inferred = try conversionHint(self, call_node, hint_ty, recv.ty);
            const target = if (self.tctx.types.items(.tag)[inferred] == .result_ty) self.tctx.types.items(.a)[inferred] else inferred;
            if (self.tctx.isInt(target)) return self.tryFromInteger(recv, target);
        }
        const tag = self.tctx.types.items(.tag)[deref_int_ty];
        if (recv.kind == .slice or tag == .array or tag == .vec_ty)
            return self.tryIntoArray(recv, try conversionHint(self, call_node, hint_ty, recv.ty));
    }
    if (self.tctx.isFloat(deref_int_ty)) {
        if (try self.floatMethod(recv, deref_int_ty, meth_name, args)) |result| return result;
    }
    if (deref_int_ty != recv.ty and self.tctx.isInt(deref_int_ty)) {
        const loaded_int = try self.emitLoadTyped(try self.toScalar(recv), 0, deref_int_ty);
        if (try self.integerMethod(loaded_int, meth_name, args)) |result| return result;
    }

    if (args.len == 1 and std.mem.eql(u8, meth_name, "map") and
        deref_int_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_int_ty] == .array and
        !self.iterators.contains(recv.val))
        return self.lowerArrayTransform(recv, args[0], hint_ty);
    const retain_mut = std.mem.eql(u8, meth_name, "retain_mut");
    if (args.len == 1 and (retain_mut or std.mem.eql(u8, meth_name, "retain")) and deref_int_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_int_ty];
        if (tag == .vec_ty or (!retain_mut and (tag == .map_ty or tag == .set_ty))) {
            const base = try self.loadThroughRefs(recv);
            const key = self.tctx.types.items(.a)[deref_int_ty];
            const elem = if (tag == .map_ty) try self.tctx.internTuple(self.gpa, &.{ key, self.tctx.types.items(.b)[deref_int_ty] }) else key;
            // A deque retains its head and addresses both cursors in logical order.
            const seq = Val{
                .kind = .slice,
                .ty = deref_int_ty,
                .val = if (self.isDeque(deref_int_ty)) base.val else try self.b.load64(base.val, 0),
                .len = try self.b.load64(base.val, 8),
            };
            return self.compactSequence(seq, elem, base.val, .{ .retain = .{ .predicate = args[0], .mutable = retain_mut } });
        }
    }
    const dedup: ?SequenceComparison = if (args.len == 0 and std.mem.eql(u8, meth_name, "dedup"))
        .natural
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "dedup_by_key"))
        .{ .key = args[0] }
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "dedup_by"))
        .{ .comparator = args[0] }
    else
        null;
    const sort_order: ?SequenceComparison = if (args.len == 0 and (std.mem.eql(u8, meth_name, "sort") or std.mem.eql(u8, meth_name, "sort_unstable")))
        .natural
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "sort_by_key") or std.mem.eql(u8, meth_name, "sort_unstable_by_key")))
        .{ .key = args[0] }
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "sort_by") or std.mem.eql(u8, meth_name, "sort_unstable_by")))
        .{ .comparator = args[0] }
    else
        null;
    const sorted_search = Search.parse(meth_name, args.len);
    if (dedup != null or sort_order != null or sorted_search != null) {
        const base = self.tctx.derefAll(recv.ty);
        if (recv.kind == .slice or (base < self.tctx.types.len and
            (self.tctx.types.items(.tag)[base] == .vec_ty or self.tctx.types.items(.tag)[base] == .array)))
        {
            const seq = try self.coerceToByteSlice(recv);
            const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
            if (dedup) |comparison| {
                const is_vec = base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .vec_ty;
                return self.compactSequence(seq, elem, if (is_vec) recv.val else null, .{ .dedup = comparison });
            }
            if (sort_order) |order| return self.insertionSort(seq, elem, order);
            return self.searchSorted(seq, elem, sorted_search.?, args);
        }
    }
    if (recv.kind == .scalar and recv.ty == self.tctx.derefAll(recv.ty) and args.len == 1 and
        (std.mem.eql(u8, meth_name, "set_ip") or std.mem.eql(u8, meth_name, "set_port")))
    {
        const owner = @import("../stdlib.zig").netOwner(self, recv.ty);
        if (owner == .SocketAddr or owner == .SocketAddrV4) {
            // A packed address must be written back after mutating either field.
            const slot = if (recv_lv) |lv| lv.ptr else try self.emitEntryAlloca(8, 8);
            if (recv_lv == null) try self.b.store64(slot, recv.val, 0);
            const result = try self.fsMethod(.{ .kind = .agg_ptr, .ty = recv.ty, .val = slot }, meth_name, args) orelse return error.UnsupportedConstruct;
            if (recv_lv == null) {
                if (self.lookupLocal(try self.localPathSym(recv_node))) |local| {
                    if (local.kind != .scalar_var) return error.UnsupportedConstruct;
                    try self.b.writeVar(local.slot_a, self.b.current_block, try self.b.load64(slot, 0));
                }
            }
            return result;
        }
    }
    if (try self.fsMethod(recv, meth_name, args)) |result| return result;
    if (self.isDeque(recv.ty)) {
        if (try self.dequeMethod(recv_node, recv, meth_name, args)) |result| return result;
    }
    // A computed receiver can reach dispatch with an already materialized Entry.
    const eager = args.len == 1 and std.mem.eql(u8, meth_name, "or_insert");
    if ((eager or (args.len == 0 and std.mem.eql(u8, meth_name, "or_default"))) and self.tctx.types.items(.tag)[recv.ty] == .enum_ty) {
        if (self.tctx.lookupEnumVariant(recv.ty, try self.ws.interner.intern(self.gpa, "Occupied"))) |variant| {
            if (variant.payload_tys.len == 1) {
                const slot = variant.payload_tys[0];
                if (self.tctx.structNameSym(slot) == self.ws.interner.lookup("$map::EntrySlot") and self.tctx.structNameSym(slot) != null) {
                    const reference = self.tctx.lookupStructFieldByIndex(slot, 0) orelse return error.UnsupportedConstruct;
                    const field = self.tctx.lookupStructFieldByIndex(slot, 1) orelse return error.UnsupportedConstruct;
                    const off = @max(8, self.tctx.layoutOf(slot).@"align");
                    const map = Val{ .kind = .agg_ptr, .ty = self.tctx.derefType(reference.ty), .val = try self.b.load64(recv.val, off) };
                    const key = try self.emitLoadTyped(recv.val, off + field.offset, field.ty);
                    try self.consumeLocal(recv_node, .move);
                    const value = if (eager) try lowerOwnedArgument(self, args[0], self.tctx.types.items(.b)[map.ty]) orelse return self.poisonVal() else null;
                    return self.collectionAccess(map, key, if (eager) .or_insert else .or_default, value, .{});
                }
            }
        }
    }
    if (args.len == 0 and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .map_ty) {
        const first = std.mem.eql(u8, meth_name, "first_key_value");
        if (first or std.mem.eql(u8, meth_name, "last_key_value"))
            return mapEndpoint(self, try self.loadThroughRefs(recv), first);
    }
    if (try self.collectionMethod(recv_node, recv, meth_name, args)) |result| return result;
    var iterator_hint = hint_ty;
    if (std.mem.eql(u8, meth_name, "collect") or std.mem.eql(u8, meth_name, "sum") or std.mem.eql(u8, meth_name, "product")) {
        if (self.ast().method_turbofish.get(call_node)) |span| {
            const end = span[1] + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[span[1]] == .shr));
            const explicit = try self.resolveTypeSpan(span[0], end);
            if (explicit != typeck.TY_ERROR) iterator_hint = explicit;
        }
    }
    if (std.meta.stringToEnum(ReaderAdapterOp, meth_name) != null) {
        if (try self.readerMethod(recv, recv_lv, meth_name, args)) |value| return value;
    }
    if (try self.iteratorMethod(recv, meth_name, args, iterator_hint)) |result| {
        if (std.mem.eql(u8, meth_name, "into_iter") or std.mem.eql(u8, meth_name, "into_values")) try self.consumeLocal(recv_node, .move);
        return result;
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "by_ref")) {
        const ty = self.tctx.derefAll(recv.ty);
        if (self.tctx.structNameSym(ty)) |owner| {
            if (self.ws.interner.lookup("next")) |next| {
                if (self.iteratorNextMethod(ty) != null or self.lookupReceiverMethod(ty, owner, next) != null)
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = recv.val };
            }
        }
    }
    return @import("io_slice.zig").dispatch(self, context, recv);
}

fn nonZeroField(self: *FnLowerer, ty: typeck.TypeId, name: []const u8) ?typeck.FieldLoc {
    const leaf = if (std.mem.lastIndexOfScalar(u8, name, ':')) |i| name[i + 1 ..] else name;
    if (!std.mem.startsWith(u8, leaf, "NonZero")) return null;
    const field = self.tctx.lookupStructFieldByIndex(ty, 0) orelse return null;
    if (self.tctx.lookupStructFieldByIndex(ty, 1) != null) return null;

    // Core stores T::NonZeroInner, a transparent niche wrapper. get returns
    // T, whereas the synthetic constructor already stores the primitive.
    const suffix = leaf["NonZero".len..];
    if (suffix.len == 0) {
        const subst = self.tctx.nominalSubst(ty) orelse return null;
        const primitive = if (subst.len == 1) subst.args[0] else field.ty;
        if (!self.tctx.isInt(primitive) and primitive != typeck.TY_CHAR) return null;
        if (field.ty != primitive and self.tctx.layoutOf(ty).size != self.tctx.layoutOf(primitive).size) return null;
        return .{ .index = field.index, .offset = field.offset, .ty = primitive };
    }
    if (!self.tctx.isInt(field.ty)) return null;
    const int_name = self.tctx.builtinOwner(field.ty) orelse return null;
    if (suffix[0] != std.ascii.toUpper(int_name[0]) or !std.mem.eql(u8, suffix[1..], int_name[1..])) return null;
    return field;
}

// An imported NonZero<T> can lose its name during argument substitution.
// Require a direct, unshadowed NonZero parameter even for a scalar receiver.
fn nonZeroParam(self: *FnLowerer, node: root.NodeIndex) !?typeck.TypeId {
    if (self.macro_ast != null or self.item_id == root.NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return null;
    const binding = try self.localPathSym(node);
    if (binding == .empty) return null;
    var matches: usize = 0;
    for (self.locals.items) |local| {
        if (local.name == binding) matches += 1;
    }
    if (matches != 1) return null;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    for (a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).params) |param| {
        if (try self.bindingSym(lhs[param]) != binding) continue;
        var ty = rhs[param];
        while (ty != root.parser.null_node and tags[ty] == .ty_ref) ty = lhs[ty];
        if (ty == root.parser.null_node or tags[ty] != .ty_path) return null;
        const start = lhs[ty];
        if (rhs[ty] != start + 4 or !std.mem.eql(u8, self.tokSlice(start), "NonZero") or self.lexed().tokens.items(.tag)[start + 1] != .lt) return null;
        const primitive = try self.resolveTypeSpan(start + 2, start + 3);
        if (!self.tctx.isInt(primitive) and primitive != typeck.TY_CHAR) return null;
        if (self.tctx.layoutOf(primitive).size > 8) return null;
        return primitive;
    }
    return null;
}

// The dense collection is unsorted. Keep a pointer to the extremal record
// so both returned borrows refer to the original entry, even for large keys.
fn mapEndpoint(self: *FnLowerer, map: Val, first: bool) !Val {
    const tc = self.tctx;
    const key = tc.types.items(.a)[map.ty];
    const value = tc.types.items(.b)[map.ty];
    const kr = try tc.internRef(self.gpa, key, false);
    const vr = try tc.internRef(self.gpa, value, false);
    const pair = try tc.internTuple(self.gpa, &.{ kr, vr });
    const result = try self.emitOptionNone(try tc.internOption(self.gpa, pair));
    const layout = try self.collectionLayout(map.ty);
    const b = &self.b;
    const data = try b.load64(map.val, 0);
    const len = try b.load64(map.val, 8);
    const one = try b.constU64(1);
    const head = try b.createBlock();
    const scan = try b.createBlock();
    const found = try b.createBlock();
    const done = try b.createBlock();
    const cursor = self.allocVarId();
    const best = self.allocVarId();
    try b.writeVar(cursor, b.current_block, one);
    try b.writeVar(best, b.current_block, data);
    try b.branch(try b.cmp(.cmp_eq, len, try b.constU64(0)), done, head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    const ptr = try b.readVar(best, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), scan, found);
    b.switchToBlock(scan);
    try b.sealBlock(scan);
    const next = try b.gep(data, i, layout.stride);
    const candidate = try self.emitLoadTyped(next, 0, key);
    const current = try self.emitLoadTyped(ptr, 0, key);
    const order = if (first) try self.compareKeys(candidate, current) else try self.compareKeys(current, candidate);
    try b.writeVar(best, b.current_block, try b.select(.u64, order.less, next, ptr));
    try b.writeVar(cursor, b.current_block, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(found);
    try b.sealBlock(found);
    const refs = try self.tuplePair(.{ .kind = .scalar, .ty = kr, .val = ptr }, .{ .kind = .scalar, .ty = vr, .val = try b.gep(ptr, try b.constU64(layout.value_offset), 1) });
    try b.store64(result.val, one, 0);
    try self.emitStoreTyped(result.val, 8, pair, refs);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

// When compiling core itself, AtomicUsize and its siblings are aliases for
// Atomic<T>. Only use the builtin RMW for core's transparent integer storage.
fn nominalAtomic(self: *FnLowerer, ty: root.TypeId) !?root.TypeId {
    const tc = self.tctx;
    if (tc.types.items(.tag)[ty] != .struct_ty) return null;
    const index = tc.types.items(.a)[ty];
    const name = self.ws.interner.get(tc.structs.items(.name)[index]);
    if (!std.mem.eql(u8, name, "Atomic")) return null;
    const item = tc.structs.items(.item_id)[index];
    if (item >= self.res.items.len) return null;
    const file = self.res.items.items(.file_id)[item];
    const owner = self.ws.files.items(.crate_id)[file];
    if (owner >= self.ws.crates.len or !std.mem.eql(u8, self.ws.interner.get(self.ws.crates.items(.name)[owner]), "core")) return null;
    const subst = tc.structs.items(.subst)[index];
    if (subst.len != 1) return null;
    const inner = try tc.substituteType(self.gpa, subst.args[0], &self.subst);
    if (!tc.isInt(inner)) return null;
    const layout = tc.layoutOf(ty);
    const size = tc.layoutOf(inner).size;
    if (layout.size != size or layout.@"align" < size) return null;
    return try tc.internAtomic(self.gpa, inner);
}
