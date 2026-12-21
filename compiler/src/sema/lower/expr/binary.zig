const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const isRawPointer = root.isRawPointer;
const FnLowerer = root.FnLowerer;

// Integer operators forward through references. Keep address-valued scalars
// intact for casts, argument passing, raw pointers and ordinary assignment.
pub fn integerOperand(self: *FnLowerer, value: Val) !Val {
    if (value.ty >= self.tctx.types.len) return value;
    switch (self.tctx.types.items(.tag)[value.ty]) {
        .ref_imm, .ref_mut => {
            const inner = self.tctx.derefType(value.ty);
            if (self.tctx.isInt(inner)) return self.emitLoadTyped(value.val, 0, inner);
        },
        else => {},
    }
    return value;
}

pub fn lowerBinary(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];

    // Short-circuit `&&` and `||` with proper CFG branching.
    if (op_tag == .amp_amp or op_tag == .pipe_pipe) {
        // Each lazy boolean operand has its own temporary scope. Release its
        // guards on the path that created them, before joining control flow.
        const guard_start = self.held_locks.items.len;
        defer self.held_locks.shrinkRetainingCapacity(guard_start);
        const lv = try self.lowerExpr(lhs_node);
        if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
        const lc = try self.toScalar(lv);
        try self.releaseLocks(guard_start, 0);
        self.held_locks.shrinkRetainingCapacity(guard_start);
        const rhs_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();

        const short_val = try self.b.constU64(if (op_tag == .pipe_pipe) 1 else 0);
        try self.b.writeVar(res_var, self.b.current_block, short_val);
        if (op_tag == .amp_amp) {
            try self.b.branch(lc, rhs_blk, merge_blk);
        } else {
            try self.b.branch(lc, merge_blk, rhs_blk);
        }

        self.b.switchToBlock(rhs_blk);
        try self.b.sealBlock(rhs_blk);
        const rv = try self.lowerExpr(rhs_node);
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (!self.isTerminated()) {
            try self.releaseLocks(guard_start, 0);
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(rv));
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_var, merge_blk) };
    }

    var lhs_hint = if (self.tctx.isInt128(hint_ty) or self.tctx.wrappingInner(hint_ty) != null) hint_ty else typeck.TY_ERROR;
    // For Wrapping(1) + typed_rhs, inspect types without evaluating rhs first.
    const tree = self.ast();
    if (lhs_hint == typeck.TY_ERROR and tree.nodes.items(.tag)[lhs_node] == .expr_call and op_tag != .shl and op_tag != .shr) {
        const callee = tree.nodes.items(.lhs)[lhs_node];
        if (tree.nodes.items(.tag)[callee] == .expr_path) {
            const path = self.collectPathSegments(tree.nodes.items(.lhs)[callee], tree.nodes.items(.rhs)[callee]);
            if (path.len > 0 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Wrapping")) {
                if (try self.hintReceiverType(rhs_node, &.{}, rhs_node)) |ty| {
                    if (self.tctx.wrappingInner(ty) != null) lhs_hint = ty;
                }
            }
        }
    }
    const lv = try integerOperand(self, try self.lowerExprWithHint(lhs_node, lhs_hint));
    if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.tctx.wrappingInner(lv.ty)) |inner| {
        // Snapshot the left operand before the right operand can mutate it.
        const x = try self.emitLoadTyped(lv.val, 0, inner);
        const rhs = try self.lowerExprWithHint(rhs_node, wrappingRhsHint(op_tag, lv.ty));
        if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
        const result = try self.wrappingBinary(op_tag, x, rhs);
        if (result.ty == typeck.TY_BOOL) return result;
        return self.wrappingValue(lv.ty, result);
    }
    if (self.tctx.structNameSym(lv.ty)) |owner| {
        const names: ?[2][]const u8 = switch (op_tag) {
            .pipe => .{ "BitOr", "bitor" },
            .amp => .{ "BitAnd", "bitand" },
            .caret => .{ "BitXor", "bitxor" },
            else => null,
        };
        if (names) |pair| dispatch: {
            const trait = self.ws.interner.lookup(pair[0]) orelse break :dispatch;
            const name = self.ws.interner.lookup(pair[1]) orelse break :dispatch;
            const item = self.lookupTraitMethod(lv.ty, owner, trait, name) orelse break :dispatch;
            return self.emitGenericItemCall(item, lv.ty, lv, &.{rhs_node}, null, hint_ty);
        }
    }
    const ordering = op_tag == .lt or op_tag == .gt or op_tag == .lt_eq or op_tag == .gt_eq;
    const rhs = try self.lowerExprWithHint(rhs_node, lv.ty);
    if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
    if (ordering) {
        if (try partialOrder(self, op_tag, lv, rhs)) |result| return result;
    }
    const rv = try integerOperand(self, rhs);
    if (lv.kind == .int128 or (rv.kind == .int128 and op_tag != .shl and op_tag != .shr))
        return self.wideBinary(op_tag, lv, rv);

    const equality = op_tag == .eq_eq or op_tag == .bang_eq;
    if ((equality or ordering) and (isRawPointer(self.tctx, lv.ty) or isRawPointer(self.tctx, rv.ty))) {
        // Raw pointers compare unsigned addresses. Metadata breaks address ties.
        var result = try self.integerBinary(op_tag, typeck.TY_USIZE, lv.val, rv.val);
        if (lv.kind == .slice or rv.kind == .slice) {
            if (lv.kind != .slice or rv.kind != .slice) return error.UnsupportedConstruct;
            const same = try self.b.cmp(.cmp_eq, lv.val, rv.val);
            const metadata = try self.integerBinary(op_tag, typeck.TY_USIZE, lv.len, rv.len);
            result.val = try self.b.select(.u64, same, metadata.val, result.val);
        }
        return result;
    }

    if (equality) {
        const base_ty = self.tctx.derefAll(lv.ty);
        if (lv.kind == .slice or rv.kind == .slice or lv.kind == .agg_ptr or rv.kind == .agg_ptr or
            @import("../stdlib.zig").netOwner(self, base_ty) == .SocketAddr or
            self.tctx.derefType(lv.ty) != lv.ty or self.tctx.derefType(rv.ty) != rv.ty)
        {
            var eq_v = try equalityValue(self, lv, rv);
            if (op_tag == .bang_eq) {
                const z = try self.b.constU64(0);
                eq_v = try self.b.cmp(.cmp_eq, eq_v, z);
            }
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = eq_v };
        }
    }

    if (ordering and (lv.kind == .agg_ptr or lv.kind == .slice or self.tctx.derefType(lv.ty) != lv.ty)) {
        const reverse = op_tag == .gt or op_tag == .gt_eq;
        const x = if (reverse) rv else lv;
        const y = if (reverse) lv else rv;
        const result = if (op_tag == .lt_eq or op_tag == .gt_eq) blk: {
            const order = try self.compareKeys(x, y);
            break :blk try self.b.bitOr(order.less, order.equal);
        } else try self.emitGenericLt(x, y);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
    }

    const a_val = try self.toScalar(lv);
    const b_val = try self.toScalar(rv);
    const res_ty = if (lv.ty != typeck.TY_ERROR) lv.ty else rv.ty;
    if (self.tctx.isFloat(res_ty) or self.tctx.isFloat(rv.ty)) {
        return switch (op_tag) {
            .plus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fadd(a_val, b_val) },
            .minus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fsub(a_val, b_val) },
            .star => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fmul(a_val, b_val) },
            .slash => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fdiv(a_val, b_val) },
            .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_eq, a_val, b_val) },
            .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_ne, a_val, b_val) },
            .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, a_val, b_val) },
            .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, a_val, b_val) },
            .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, b_val, a_val) },
            .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, b_val, a_val) },
            else => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = a_val },
        };
    }
    return self.integerBinary(op_tag, res_ty, a_val, b_val);
}

pub fn equalityValue(self: *FnLowerer, lhs: Val, rhs: Val) anyerror!ValueId {
    // Structural equality assumes both addresses have the left layout.
    // In particular a bool RHS must be borrowed, never used as an address.
    if (try comparisonCall(self, lhs, rhs, "PartialEq", "eq")) |result| return result.val;
    // Inferred tuples can differ in padding. Loading a reference at the
    // opposite tuple's offset can turn integer fields into a pointer.
    const tags = self.tctx.types.items(.tag);
    if (lhs.ty != rhs.ty and lhs.ty < tags.len and rhs.ty < tags.len and
        tags[lhs.ty] == .tuple and tags[rhs.ty] == .tuple)
    {
        const count = self.tctx.types.items(.b)[lhs.ty];
        if (count != self.tctx.types.items(.b)[rhs.ty]) return error.UnsupportedConstruct;
        var equal = try self.b.constU64(1);
        for (0..count) |i| {
            const l = self.tupleField(lhs.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            const r = self.tupleField(rhs.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            const left = try self.emitLoadTyped(lhs.val, l.offset, l.ty);
            const right = try self.emitLoadTyped(rhs.val, r.offset, r.ty);
            equal = try self.b.bitAnd(equal, try equalityValue(self, left, right));
        }
        return equal;
    }
    return self.emitGenericEq(lhs, rhs);
}

fn comparisonCall(self: *FnLowerer, lhs: Val, rhs: Val, trait_name: []const u8, method: []const u8) anyerror!?Val {
    const ty = self.tctx.derefAll(lhs.ty);
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const trait = self.ws.interner.lookup(trait_name) orelse return null;
    const name = self.ws.interner.lookup(method) orelse return null;
    var next = self.lookupTraitMethod(ty, owner, trait, name);
    while (next) |item| : (next = self.res.next_method.get(item)) {
        if (self.res.items.items(.trait_name)[item] != trait) continue;
        const sig = self.tctx.fn_sigs.get(item) orelse continue;
        const params = self.tctx.fnSigParams(sig);
        if (params.len != 2 or !params[0].is_self) continue;
        const expected = self.tctx.derefType(params[1].ty);
        if (expected != rhs.ty) continue;
        const id = try root.ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        return try self.emitPreEvaluatedCall(id, lhs, &.{try self.referenceValue(rhs, false)});
    }
    return null;
}

// PartialOrd<Rhs> is directional. Resolve the original pair before swapping
// operands for structural greater-than or forwarding integer references.
fn partialOrder(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val) anyerror!?Val {
    const predicate: []const u8 = switch (op) {
        .lt => "lt",
        .lt_eq => "le",
        .gt => "gt",
        .gt_eq => "ge",
        else => unreachable,
    };
    for ([_][]const u8{ predicate, "partial_cmp" }, 0..) |method, index| {
        const result = try comparisonCall(self, lhs, rhs, "PartialOrd", method) orelse continue;
        if (index == 0) return result;

        // None is unordered, so all four predicates must be false.
        const code = (try self.emitLoadTyped(result.val, 8, typeck.TY_ORDERING)).val;
        const zero = try self.b.constU64(0);
        const cmp: root.Op = if (op == .lt_eq or op == .gt_eq) .cmp_le else .cmp_lt;
        const yes = if (op == .lt or op == .lt_eq) try self.b.cmp(cmp, code, zero) else try self.b.cmp(cmp, zero, code);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.bitAnd(yes, try self.b.load64(result.val, 0)) };
    }
    return null;
}

pub fn wrappingValue(self: *FnLowerer, ty: TypeId, inner: Val) anyerror!Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
    try self.emitStoreTyped(slot, 0, self.tctx.wrappingInner(ty) orelse return error.UnsupportedConstruct, inner);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn isShift(op: lexer.TokenTag) bool {
    return op == .shl or op == .shr or op == .shl_eq or op == .shr_eq;
}

pub fn wrappingRhsHint(op: lexer.TokenTag, ty: TypeId) TypeId {
    return if (isShift(op)) typeck.TY_USIZE else ty;
}

pub fn wrappingBinary(self: *FnLowerer, op: lexer.TokenTag, x: Val, rhs: Val) anyerror!Val {
    const shift = isShift(op);
    const y = if (shift) rhs else blk: {
        const inner = self.tctx.wrappingInner(rhs.ty) orelse return error.UnsupportedConstruct;
        if (inner != x.ty) return error.UnsupportedConstruct;
        break :blk try self.emitLoadTyped(rhs.val, 0, inner);
    };
    if (x.kind == .int128) return self.wideBinaryMode(op, x, y, true);
    if (x.kind != .scalar or y.kind != .scalar) return error.UnsupportedConstruct;
    const b = &self.b;
    var operand = y.val;
    if (shift) {
        const bits = self.tctx.layoutOf(x.ty).size * 8;
        operand = try b.bitAnd(y.val, try b.constU64(bits - 1));
    } else if (op == .slash or op == .slash_eq or op == .percent or op == .percent_eq) {
        try self.emitBoundsCheck(try b.cmp(.cmp_ne, y.val, try b.constU64(0)));
        if (self.tctx.isSigned(x.ty) and self.tctx.layoutOf(x.ty).size == 8) {
            // MIN / -1 wraps to MIN and MIN % -1 is zero. Avoid a hardware trap.
            const min = try b.cmp(.cmp_eq, x.val, try b.constU64(1 << 63));
            const neg_one = try b.cmp(.cmp_eq, y.val, try b.constU64(std.math.maxInt(u64)));
            operand = try b.select(.u64, try b.bitAnd(min, neg_one), try b.constU64(1), y.val);
        }
    }
    return self.integerBinary(op, x.ty, x.val, operand);
}

pub fn assignWrapping(self: *FnLowerer, op: lexer.TokenTag, ptr: ValueId, inner: TypeId, rhs: Val) anyerror!Val {
    if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
    const x = try self.emitLoadTyped(ptr, 0, inner);
    try self.emitStoreTyped(ptr, 0, inner, try self.wrappingBinary(op, x, rhs));
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn integerBinary(self: *FnLowerer, op_tag: lexer.TokenTag, res_ty: TypeId, a_val: ValueId, b_val: ValueId) anyerror!Val {
    const signed = self.tctx.isSigned(res_ty);

    return switch (op_tag) {
        .plus, .plus_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.add(a_val, b_val) },
        .minus, .minus_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.sub(a_val, b_val) },
        .star, .star_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.mul(a_val, b_val) },
        .slash, .slash_eq => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.sdiv(a_val, b_val) else try self.b.udiv(a_val, b_val) },
        .percent, .percent_eq => .{
            .kind = .scalar,
            .ty = res_ty,
            .val = if (signed) blk: {
                const q = try self.b.sdiv(a_val, b_val);
                const prod = try self.b.mul(q, b_val);
                break :blk try self.b.sub(a_val, prod);
            } else try self.b.urem(a_val, b_val),
        },
        .amp, .amp_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitAnd(a_val, b_val) },
        .pipe, .pipe_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitOr(a_val, b_val) },
        .caret, .caret_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitXor(a_val, b_val) },
        .shl, .shl_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.maskToWidth(try self.b.shl(a_val, b_val), res_ty) },
        .shr, .shr_eq => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.asr(a_val, b_val) else try self.b.lsr(a_val, b_val) },
        .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, a_val, b_val) },
        .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, a_val, b_val) },
        .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, a_val, b_val) },
        .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, a_val, b_val) },
        .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, b_val, a_val) },
        .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, b_val, a_val) },
        else => return error.UnsupportedConstruct,
    };
}
