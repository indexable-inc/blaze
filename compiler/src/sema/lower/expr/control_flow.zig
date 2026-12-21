const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const NONE = root.NONE;
const ValKind = root.ValKind;
const Val = root.Val;
const isPairKind = root.isPairKind;
const pairKind = root.pairKind;
const FnLowerer = root.FnLowerer;
const typeHasUnknown = FnLowerer.typeHasUnknown;
const addressPattern = @import("patterns.zig").addressPattern;
const ownership = @import("../traits/ownership.zig");

// =========================================================================
// Control Flow (`if` / `if let` / `match` / `while` / `for` / `loop`)
// =========================================================================

// Walk both associativities without recursing down a long left spine.
pub const ConditionClauses = struct {
    next_node: NodeIndex,
    pending: std.ArrayListUnmanaged(NodeIndex) = .empty,

    pub fn next(it: *ConditionClauses, gpa: Allocator, a: *const parser.Ast, l: *const lexer.LexResult) Allocator.Error!?NodeIndex {
        var n = it.next_node;
        if (n == parser.null_node) return null;
        while (a.nodes.items(.tag)[n] == .expr_binary and
            l.tokens.items(.tag)[a.nodes.items(.main_tok)[n]] == .amp_amp)
        {
            try it.pending.append(gpa, a.nodes.items(.rhs)[n]);
            n = a.nodes.items(.lhs)[n];
        }
        it.next_node = it.pending.pop() orelse parser.null_node;
        return n;
    }
};

// Leave the builder on the success edge with all pattern bindings live.
pub fn lowerCondition(self: *FnLowerer, root_node: NodeIndex, failure: BlockId) anyerror!bool {
    const a = self.ast();
    var clauses: ConditionClauses = .{ .next_node = root_node };
    defer clauses.pending.deinit(self.gpa);
    while (try clauses.next(self.gpa, a, self.lexed())) |n| {
        const is_let = a.nodes.items(.tag)[n] == .expr_let_cond;
        const pat = if (is_let) a.nodes.items(.lhs)[n] else parser.null_node;
        const value = try self.lowerExpr(if (is_let) a.nodes.items(.rhs)[n] else n);
        if (self.recovering and value.ty == typeck.TY_ERROR) return false;
        const passed: ?ValueId = if (is_let) try self.emitPatCondition(pat, value) else try self.toScalar(value);
        const success = try self.b.createBlock();
        if (passed) |test_val| {
            try self.b.branch(test_val, success, failure);
        } else {
            try self.b.jump(success);
        }
        self.b.switchToBlock(success);
        try self.b.sealBlock(success);
        if (is_let and ownership.movesByValue(self.tctx, value.ty) and ownership.patternMovesValue(self, pat)) {
            try self.consumeLocal(a.nodes.items(.rhs)[n], .move);
        }
        if (is_let) try self.bindPattern(pat, value, value.ty);
    }
    return true;
}

pub fn lowerIfExpr(self: *FnLowerer, span_s: u32, span_e: u32, expected_ty: TypeId) anyerror!Val {
    const elems = self.ast().extra_data.items[span_s..span_e];
    const cond_node = elems[0];
    const then_node = elems[1];
    const else_node = elems[2];

    const else_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const saved_then_locals = self.locals.items.len;
    errdefer self.locals.shrinkRetainingCapacity(saved_then_locals);
    if (!try self.lowerCondition(cond_node, else_blk)) {
        self.locals.shrinkRetainingCapacity(saved_then_locals);
        return self.poisonVal();
    }
    const hint_ty = try self.inferBranchHint(elems, expected_ty, .{ .expr_if = saved_then_locals });
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    var result_ty: TypeId = typeck.TY_VOID;
    var result_kind: ValKind = .void_val;
    var any_reaches_merge = false;

    if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
        const layout = self.tctx.layoutOf(hint_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        result_ty = hint_ty;
        result_kind = .agg_ptr;
    }

    const then_v = try self.coercePair(try self.lowerExprWithHint(then_node, hint_ty), hint_ty);
    try self.consumeLocal(then_node, .move);
    self.locals.shrinkRetainingCapacity(saved_then_locals);
    if (self.recovering and then_v.ty == typeck.TY_ERROR) return self.poisonVal();
    if (!self.isTerminated()) {
        any_reaches_merge = true;
        if (then_v.kind == .agg_ptr) {
            try self.refineAggregate(agg_slot, &result_ty, then_v.ty);
            if (agg_slot == NONE) {
                const layout = self.tctx.layoutOf(then_v.ty);
                agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                result_ty = then_v.ty;
                result_kind = .agg_ptr;
            }
            try self.emitStoreTyped(agg_slot, 0, result_ty, then_v);
        } else if (isPairKind(then_v.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, then_v.val);
            try self.b.writeVar(res_len_var, self.b.current_block, then_v.len);
            result_ty = then_v.ty;
            result_kind = then_v.kind;
        } else if (then_v.kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, then_v.val);
            result_ty = then_v.ty;
            result_kind = .scalar;
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(else_blk);
    try self.b.sealBlock(else_blk);
    if (else_node != parser.null_node) {
        // An empty Vec leaves its element unconstrained. Infer the other
        // arm independently; both arms share the same fixed-size header.
        const infer_elem = self.tctx.types.items(.tag)[result_ty] == .vec_ty and
            self.tctx.types.items(.a)[result_ty] == typeck.TY_ERROR;
        const else_hint: TypeId = if (infer_elem)
            typeck.TY_ERROR
        else if (expected_ty != typeck.TY_ERROR and !typeHasUnknown(self.tctx, expected_ty))
            expected_ty
        else if (result_ty != typeck.TY_VOID and result_ty != typeck.TY_U64 and !typeHasUnknown(self.tctx, result_ty))
            result_ty
        else if (hint_ty != typeck.TY_ERROR)
            hint_ty
        else if (result_ty != typeck.TY_VOID and result_ty != typeck.TY_U64)
            result_ty
        else
            typeck.TY_ERROR;
        const else_v = try self.coercePair(try self.lowerExprWithHint(else_node, else_hint), else_hint);
        try self.consumeLocal(else_node, .move);
        if (self.recovering and else_v.ty == typeck.TY_ERROR) return self.poisonVal();
        if (!self.isTerminated()) {
            any_reaches_merge = true;
            if (else_v.kind == .agg_ptr) {
                try self.refineAggregate(agg_slot, &result_ty, else_v.ty);
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(else_v.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    result_ty = else_v.ty;
                    result_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, result_ty, else_v);
            } else if (isPairKind(else_v.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                try self.b.writeVar(res_len_var, self.b.current_block, else_v.len);
                if (result_kind == .void_val) {
                    result_ty = else_v.ty;
                    result_kind = else_v.kind;
                }
            } else if (else_v.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                if (result_kind == .void_val) {
                    result_ty = else_v.ty;
                    result_kind = .scalar;
                } else if (result_ty == typeck.TY_U64 and else_v.ty != typeck.TY_U64 and self.tctx.isInt(else_v.ty)) {
                    result_ty = else_v.ty;
                }
            }
            try self.b.jump(merge_blk);
        }
    } else {
        any_reaches_merge = true;
        if (result_kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, try self.b.constU64(0));
        } else if (isPairKind(result_kind)) {
            const z = try self.b.constU64(0);
            try self.b.writeVar(res_var, self.b.current_block, z);
            try self.b.writeVar(res_len_var, self.b.current_block, z);
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);

    if (!any_reaches_merge) {
        try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (result_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = result_ty, .val = agg_slot };
    if (isPairKind(result_kind)) {
        return .{ .kind = pairKind(self.tctx, result_ty), .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (result_kind == .scalar) return .{ .kind = .scalar, .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerMatchExpr(self: *FnLowerer, span_s: u32, span_e: u32, expected_ty: TypeId) anyerror!Val {
    const a = self.ast();
    const items = a.extra_data.items[span_s..span_e];
    if (items.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const scrutinee_hint: TypeId = for (items[1..]) |arm| {
        if (a.cfg_disabled_nodes.contains(arm)) continue;
        const ty = try self.patternHint(a.nodes.items(.lhs)[arm]);
        if (ty != typeck.TY_ERROR) break ty;
    } else typeck.TY_ERROR;
    var scrut = try self.lowerExprWithHint(items[0], scrutinee_hint);
    // Without its enum type a bare variant looks like an irrefutable binding.
    if (!self.recovering and scrut.ty == typeck.TY_ERROR and scrut.kind == .scalar and
        self.tctx.types.items(.tag)[scrutinee_hint] == .enum_ty and !self.tctx.enumHasPayload(scrutinee_hint))
        scrut.ty = scrutinee_hint;
    if (self.recovering and scrut.ty == typeck.TY_ERROR) return self.poisonVal();
    var arms = items[1..];
    while (arms.len != 0 and a.cfg_disabled_nodes.contains(arms[arms.len - 1])) arms = arms[0 .. arms.len - 1];
    if (arms.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const merge_blk = try self.b.createBlock();
    const inferred = try self.inferMatchResultHint(arms, scrut.ty, expected_ty);
    // A slice pattern supplies a length, but no element stride. Wait for a
    // concrete arm before allocating the result or copying any array bytes.
    const hint_ty = if (self.tctx.types.items(.tag)[inferred] == .array and self.tctx.types.items(.a)[inferred] == typeck.TY_ERROR) typeck.TY_ERROR else inferred;
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    var res_ty: TypeId = typeck.TY_VOID;
    var res_kind: ValKind = .void_val;
    var any_merged = false;

    if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
        const layout = self.tctx.layoutOf(hint_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        res_ty = hint_ty;
        res_kind = .agg_ptr;
    }

    for (arms, 0..) |arm_node, arm_idx| {
        if (a.cfg_disabled_nodes.contains(arm_node)) continue;
        const pat_node = a.nodes.items(.lhs)[arm_node];
        if (addressPattern(self, pat_node, scrut.ty) == false) continue;
        const body_node = a.nodes.items(.rhs)[arm_node];
        const guard_opt = a.match_arm_guards.get(arm_node);
        const is_last = (arm_idx + 1 == arms.len);

        const arm_blk = try self.b.createBlock();
        const next_blk = if (!is_last or guard_opt != null) try self.b.createBlock() else merge_blk;

        var is_unconditional = (is_last and guard_opt == null);
        const pat_cond: ?ValueId = if (is_unconditional) null else try self.emitPatCondition(pat_node, scrut);
        if (guard_opt) |guard_expr| {
            const guard_blk = try self.b.createBlock();
            if (pat_cond) |cond_v| {
                try self.b.branch(cond_v, guard_blk, next_blk);
            } else {
                try self.b.jump(guard_blk);
            }
            self.b.switchToBlock(guard_blk);
            try self.b.sealBlock(guard_blk);
            const saved_g = self.locals.items.len;
            try self.bindPattern(pat_node, scrut, scrut.ty);
            const guard = try self.lowerExprWithHint(guard_expr, typeck.TY_BOOL);
            self.locals.shrinkRetainingCapacity(saved_g);
            if (self.recovering and guard.ty == typeck.TY_ERROR) return self.poisonVal();
            const gv = try self.toScalar(guard);
            if (!self.isTerminated()) {
                try self.b.branch(gv, arm_blk, next_blk);
            }
        } else if (pat_cond) |cond_v| {
            try self.b.branch(cond_v, arm_blk, next_blk);
        } else {
            is_unconditional = true;
            try self.b.jump(arm_blk);
        }

        self.b.switchToBlock(arm_blk);
        try self.b.sealBlock(arm_blk);
        const saved_locals = self.locals.items.len;
        const arm_locks = self.held_locks.items.len;
        defer self.held_locks.shrinkRetainingCapacity(arm_locks);
        // Resolve the moved place before an arm binding can shadow its name.
        if (ownership.movesByValue(self.tctx, scrut.ty) and ownership.patternMovesValue(self, pat_node)) {
            try self.consumeLocal(items[0], .move);
        }
        try self.bindPattern(pat_node, scrut, scrut.ty);
        const bv = try self.coercePair(try self.lowerExprWithHint(body_node, if (res_ty != typeck.TY_VOID) res_ty else hint_ty), if (res_ty != typeck.TY_VOID) res_ty else hint_ty);
        try self.consumeLocal(body_node, .move);
        self.locals.shrinkRetainingCapacity(saved_locals);
        if (self.recovering and bv.ty == typeck.TY_ERROR) return self.poisonVal();

        if (!self.isTerminated()) {
            any_merged = true;
            if (bv.kind == .agg_ptr) {
                try self.refineAggregate(agg_slot, &res_ty, bv.ty);
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(bv.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    res_ty = bv.ty;
                    res_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, res_ty, bv);
            } else if (isPairKind(bv.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, bv.val);
                try self.b.writeVar(res_len_var, self.b.current_block, bv.len);
                res_ty = bv.ty;
                res_kind = bv.kind;
            } else if (bv.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, bv.val);
                res_ty = bv.ty;
                res_kind = .scalar;
            }
            try self.releaseLocks(arm_locks, 0);
            try self.b.jump(merge_blk);
        }

        if (is_unconditional) {
            if (!is_last) {
                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
                try self.b.jump(merge_blk);
            }
            break;
        }
        if (!is_last or guard_opt != null) {
            self.b.switchToBlock(next_blk);
            try self.b.sealBlock(next_blk);
            if (is_last) {
                try self.b.jump(merge_blk);
            }
        }
    }

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (!any_merged) {
        try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (res_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
    if (isPairKind(res_kind)) {
        return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn loopLabel(self: *FnLowerer, tok: u32) []const u8 {
    const tags = self.lexed().tokens.items(.tag);
    return if (tok >= 2 and tags[tok - 2] == .lifetime and tags[tok - 1] == .colon) self.tokSlice(tok - 2) else "";
}

pub fn lowerWhileExpr(self: *FnLowerer, loop_tok: u32, cond_node: NodeIndex, body_node: NodeIndex) anyerror!Val {
    const hdr_blk = try self.b.createBlock();
    const exit_blk = try self.b.createBlock();

    try self.b.jump(hdr_blk);
    self.b.switchToBlock(hdr_blk);
    const saved = self.locals.items.len;
    defer self.locals.shrinkRetainingCapacity(saved);
    if (!try self.lowerCondition(cond_node, exit_blk)) return self.poisonVal();
    try self.loops.append(self.gpa, .{
        .label = self.loopLabel(loop_tok),
        .continue_blk = hdr_blk,
        .break_blk = exit_blk,
        .break_var = null,
        .break_ty = typeck.TY_VOID,
        .has_break_val = false,
    });
    _ = try self.lowerBlock(body_node);
    _ = self.loops.pop();
    if (!self.isTerminated()) {
        try self.b.jump(hdr_blk);
    }

    try self.b.sealBlock(hdr_blk);
    self.b.switchToBlock(exit_blk);
    try self.b.sealBlock(exit_blk);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerLoopExpr(self: *FnLowerer, loop_tok: u32, body_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    _ = hint_ty;
    const hdr_blk = try self.b.createBlock();
    const exit_blk = try self.b.createBlock();
    const bvar = self.allocVarId();

    try self.b.jump(hdr_blk);

    self.b.switchToBlock(hdr_blk);
    try self.loops.append(self.gpa, .{
        .label = self.loopLabel(loop_tok),
        .continue_blk = hdr_blk,
        .break_blk = exit_blk,
        .break_var = bvar,
        .break_ty = typeck.TY_VOID,
        .has_break_val = false,
    });
    _ = try self.lowerBlock(body_node);
    const lctx = self.loops.pop().?;
    if (!self.isTerminated()) {
        try self.b.jump(hdr_blk);
    }

    try self.b.sealBlock(hdr_blk);
    self.b.switchToBlock(exit_blk);
    try self.b.sealBlock(exit_blk);
    if (lctx.has_break_val and lctx.break_kind != .void_val) {
        return .{
            .kind = lctx.break_kind,
            .ty = lctx.break_ty,
            .val = try self.b.readVar(bvar, exit_blk),
            .len = if (lctx.break_len_var) |len| try self.b.readVar(len, exit_blk) else NONE,
        };
    }
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}
