const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const IrType = root.IrType;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn newLock(self: *FnLowerer, value: Val, ty: TypeId) !Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, try self.b.constU64(0), 0);
    try self.emitStoreTyped(slot, 8, value.ty, value);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

// State 0 is empty, 1 published, 2 initializing. A reentrant get sees None.
pub fn onceLockMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    if (args.len == 0) {
        const inner = self.tctx.types.items(.a)[cell.ty];
        const state = try self.b.load64(cell.val, 0);
        const ready = try self.b.constU64(1);
        const mutable = std.mem.eql(u8, name, "get_mut");
        if (mutable or std.mem.eql(u8, name, "get")) {
            _ = try self.b.callIndirect(try self.b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier")), .void, &.{});
            const ref = try self.tctx.internRef(self.gpa, inner, mutable);
            const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = ref, .val = ptr }, typeck.TY_ERROR);
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, state, ready), 0);
            return result;
        }
        if (std.mem.eql(u8, name, "take") or std.mem.eql(u8, name, "into_inner")) {
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, state, ready));
            const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, inner));
            // Empty and published cells share Option's tag and payload offsets.
            try self.emitCopyBytes(result.val, cell.val, self.tctx.layoutOf(cell.ty).size);
            try self.b.store64(cell.val, try self.b.constU64(0), 0);
            return result;
        }
        return error.UnsupportedConstruct;
    }
    const set = std.mem.eql(u8, name, "set");
    if (args.len != 1 or (!set and !std.mem.eql(u8, name, "get_or_init"))) return error.UnsupportedConstruct;
    const hint = if (set) self.tctx.types.items(.a)[cell.ty] else typeck.TY_ERROR;
    const value = try self.lowerExprWithHint(args[0], hint);
    try self.consumeLocal(args[0], .move);
    return self.initOnce(cell, value, set);
}

pub fn initOnce(self: *FnLowerer, cell: Val, arg: Val, set: bool) anyerror!Val {
    const inner = self.tctx.types.items(.a)[cell.ty];
    const ref = try self.tctx.internRef(self.gpa, inner, false);
    const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
    const value = Val{ .kind = .scalar, .ty = ref, .val = ptr };
    const ready = try self.b.constU64(1);

    const result = if (set) try self.emitResultErr(arg, try self.tctx.internResult(self.gpa, typeck.TY_VOID, inner)) else value;
    const b = &self.b;
    const zero = try b.constU64(0);
    const busy = try b.constU64(2);
    const barrier = try b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier"));
    const slow = try b.createBlock();
    const retry = try b.createBlock();
    const published = try b.createBlock();
    const check = try b.createBlock();
    const wait = try b.createBlock();
    const init = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load64(cell.val, 0), ready), done, slow);
    b.switchToBlock(slow);
    try b.sealBlock(slow);
    const lock = try b.externAddr(try self.out.module.internExternSym(self.gpa, "os_unfair_lock_lock"));
    const unlock = try b.externAddr(try self.out.module.internExternSym(self.gpa, "os_unfair_lock_unlock"));
    const mutex = try b.globalAddr(runtime_helpers.ONCE_LOCK_OFF);
    const owner = try b.globalAddr(runtime_helpers.ONCE_OWNER_OFF);
    const owner_cell = try b.globalAddr(runtime_helpers.ONCE_OWNER_OFF + 8);
    const tid = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_self")), .ptr, &.{});
    try b.jump(retry);
    b.switchToBlock(retry);
    _ = try b.callIndirect(lock, .void, &.{mutex});
    const state = try b.load64(cell.val, 0);
    try b.branch(try b.cmp(.cmp_eq, state, ready), published, check);
    b.switchToBlock(published);
    try b.sealBlock(published);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    try b.jump(done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    try b.branch(try b.cmp(.cmp_eq, state, busy), wait, init);
    b.switchToBlock(wait);
    try b.sealBlock(wait);
    const other = try b.bitOr(
        try b.cmp(.cmp_ne, try b.load64(owner, 0), tid),
        try b.cmp(.cmp_ne, try b.load64(owner_cell, 0), cell.val),
    );
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    try self.emitBoundsCheck(other);
    _ = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "sched_yield")), .u64, &.{});
    try b.jump(retry);
    try b.sealBlock(retry);
    b.switchToBlock(init);
    try b.sealBlock(init);
    try b.store64(cell.val, busy, 0);
    try b.store64(owner, tid, 0);
    try b.store64(owner_cell, cell.val, 0);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    const payload = if (set) arg else switch (self.tctx.types.items(.tag)[arg.ty]) {
        .closure_ty => try self.emitClosureCall(arg.ty, arg, &.{}, inner),
        .fn_ptr => try self.emitFnPointerCall(arg, &.{}),
        else => return error.UnsupportedConstruct,
    };
    if (!set and payload.ty != inner) return error.UnsupportedConstruct;
    try self.emitStoreTyped(ptr, 0, inner, payload);
    _ = try b.callIndirect(lock, .void, &.{mutex});
    try b.store64(owner, zero, 0);
    try b.store64(owner_cell, zero, 0);
    _ = try b.callIndirect(barrier, .void, &.{});
    try self.b.store64(cell.val, ready, 0);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    if (set) try self.b.store64(result.val, try self.b.constU64(0), 0);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    _ = try b.callIndirect(barrier, .void, &.{});
    return result;
}

// Evaluate operands before
// the read/modify/write sequence, with no calls or suspension inside it.
pub const AtomicOrdering = enum(u8) { Relaxed, Release, Acquire, AcqRel, SeqCst };

pub fn checkAtomicOrder(self: *FnLowerer, node: NodeIndex, op: enum { load, store, update, fence }) !void {
    const order = try self.lowerExpr(node);
    if (order.ty != typeck.TY_ATOMIC_ORDERING) return error.UnsupportedConstruct;
    const b = &self.b;
    const forbidden: AtomicOrdering = switch (op) {
        .load => .Release,
        .store => .Acquire,
        .fence => .Relaxed,
        .update => return,
    };
    const value = try self.toScalar(order);
    // Diagnose literal misuse, but a local that happens to fold to a
    // constant must still panic only if execution reaches this call.
    if (self.ast().nodes.items(.tag)[node] == .expr_path and
        self.ast().nodes.items(.rhs)[node] >= self.ast().nodes.items(.lhs)[node] + 3 and
        value < b.insts.len and b.insts.get(value).op == .const_u64)
    {
        const code = b.insts.get(value).constVal();
        if (code == @backingInt(forbidden) or (op != .fence and code == @backingInt(AtomicOrdering.AcqRel)))
            return error.UnsupportedConstruct;
        return;
    }
    const valid = try b.cmp(.cmp_ne, value, try b.constU64(@backingInt(forbidden)));
    try self.emitBoundsCheck(if (op == .fence) valid else try b.bitAnd(valid, try b.cmp(.cmp_ne, value, try b.constU64(@backingInt(AtomicOrdering.AcqRel)))));
}

pub fn atomicMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const inner = self.tctx.types.items(.a)[cell.ty];
    if (args.len == 0 and std.mem.eql(u8, name, "get_mut"))
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
    if (args.len == 0 and std.mem.eql(u8, name, "into_inner"))
        return self.emitLoadTyped(cell.val, 0, inner);
    const load = args.len == 1 and std.mem.eql(u8, name, "load");
    const store = args.len == 2 and std.mem.eql(u8, name, "store");
    const swap = args.len == 2 and std.mem.eql(u8, name, "swap");
    const Fetch = enum { add, sub, @"and", @"or", xor };
    const fetch = if (args.len == 2 and std.mem.startsWith(u8, name, "fetch_") and self.tctx.types.items(.tag)[inner] != .ptr_mut)
        std.meta.stringToEnum(Fetch, name["fetch_".len..])
    else
        null;
    const exchange = args.len == 4 and (std.mem.eql(u8, name, "compare_exchange") or
        std.mem.eql(u8, name, "compare_exchange_weak"));
    if (!load and !store and !swap and fetch == null and !exchange) return error.UnsupportedConstruct;
    if (inner == typeck.TY_BOOL and (fetch == .add or fetch == .sub)) return error.UnsupportedConstruct;
    const b = &self.b;
    // The SSA backend has no halfword atomic instructions.
    const width: IrType = switch (self.tctx.layoutOf(inner).size) {
        1 => .u8,
        2 => return atomicHalfword(self, cell, inner, name, args),
        4 => .u32,
        8 => .u64,
        else => return error.UnsupportedConstruct,
    };
    if (load) {
        try self.checkAtomicOrder(args[0], .load);
        const raw = try b.atomicLoad(width, cell.val);
        return .{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
    }
    const operand = try self.toScalar(try self.lowerExprWithHint(args[0], inner));
    if (exchange) {
        // A strong CAS is also a valid implementation of compare_exchange_weak.
        const replacement = try self.toScalar(try self.lowerExprWithHint(args[1], inner));
        try self.checkAtomicOrder(args[2], .update);
        try self.checkAtomicOrder(args[3], .load);
        const raw = try b.atomicCas(width, cell.val, operand, replacement);
        const observed = Val{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
        const failed = try b.cmp(.cmp_ne, observed.val, operand);
        const result = try self.emitResultOk(observed, try self.tctx.internResult(self.gpa, inner, inner));
        try b.store64(result.val, failed, 0);
        return result;
    }
    try self.checkAtomicOrder(args[1], if (store) .store else .update);
    if (store) {
        try b.atomicStore(width, cell.val, operand);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const raw = if (fetch) |op| switch (op) {
        .add => try b.atomicRmwAdd(width, cell.val, operand),
        .sub => try b.atomicRmwSub(width, cell.val, operand),
        .@"and" => try b.atomicRmwAnd(width, cell.val, operand),
        .@"or" => try b.atomicRmwOr(width, cell.val, operand),
        .xor => try b.atomicRmwXor(width, cell.val, operand),
    } else try b.atomicRmwXchg(width, cell.val, operand);
    return .{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
}

fn atomicHalfword(self: *FnLowerer, cell: Val, inner: TypeId, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const load = args.len == 1;
    const store = std.mem.eql(u8, name, "store");
    const exchange = args.len == 4;
    const Fetch = enum { add, sub, @"and", @"or", xor };
    const fetch = if (std.mem.startsWith(u8, name, "fetch_")) std.meta.stringToEnum(Fetch, name["fetch_".len..]) else null;
    if (load) {
        try self.checkAtomicOrder(args[0], .load);
        return self.emitLoadTyped(cell.val, 0, inner);
    }
    var next = try self.lowerExprWithHint(args[0], inner);
    if (exchange) {
        // Weak exchanges are allowed to succeed whenever strong ones do.
        const expected = try self.toScalar(next);
        const replacement = try self.lowerExprWithHint(args[1], inner);
        try self.checkAtomicOrder(args[2], .update);
        try self.checkAtomicOrder(args[3], .load);
        const observed = try self.emitLoadTyped(cell.val, 0, inner);
        const b = &self.b;
        const failed = try b.cmp(.cmp_ne, observed.val, expected);
        const update = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(failed, done, update);
        b.switchToBlock(update);
        try b.sealBlock(update);
        try self.emitStoreTyped(cell.val, 0, inner, replacement);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        const result = try self.emitResultOk(observed, try self.tctx.internResult(self.gpa, inner, inner));
        try b.store64(result.val, failed, 0);
        return result;
    }
    try self.checkAtomicOrder(args[1], if (store) .store else .update);
    if (store) {
        try self.emitStoreTyped(cell.val, 0, inner, next);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const old = try self.emitLoadTyped(cell.val, 0, inner);
    if (fetch) |op| {
        const operand = try self.toScalar(next);
        // A typed store truncates wrapping arithmetic to the atomic width.
        next = .{ .kind = .scalar, .ty = inner, .val = switch (op) {
            .add => try self.b.add(old.val, operand),
            .sub => try self.b.sub(old.val, operand),
            .@"and" => try self.b.bitAnd(old.val, operand),
            .@"or" => try self.b.bitOr(old.val, operand),
            .xor => try self.b.bitXor(old.val, operand),
        } };
    }
    try self.emitStoreTyped(cell.val, 0, inner, next);
    return old;
}
