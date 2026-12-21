const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const FnLowerer = root.FnLowerer;
const typeHasUnknown = FnLowerer.typeHasUnknown;
const namedVariant = @import("paths.zig").namedVariant;
const lowerBorrowDeref = @import("unary.zig").lowerBorrowDeref;

// =========================================================================
// Expression Lowering
// =========================================================================

pub fn lowerExpr(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    return self.lowerExprWithHint(node, typeck.TY_ERROR);
}

pub fn lowerExprWithHint(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    // Nested expressions must not consume the outer receiver.
    const saved_place = @import("places.zig").method_recv_place;
    @import("places.zig").method_recv_place = .{};
    defer @import("places.zig").method_recv_place = saved_place;
    const before = self.out.diagnostics.items.len;
    return lowerExprWithHintImpl(self, node, hint_ty) catch |err| {
        @branchHint(.unlikely);
        // A recovered child can leave its caller without a usable type or
        // layout. Only suppress an unnamed cascade in this expression tree.
        if (err == error.UnsupportedConstruct and self.last_err_kind == null and
            self.out.diagnostics.items.len > before) return self.poisonVal();
        self.reportLocation(node);
        if (try self.recordRecoveredError(err, node)) return self.poisonVal();
        return err;
    };
}

// Tuple constructors have a field type but no function signature for mapInputHint.
fn mapConstructorInput(self: *FnLowerer, node: NodeIndex, recv: NodeIndex, hint: TypeId) !?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    if (tags[recv] != .expr_call and tags[recv] != .expr_method_call) return null;
    const args = a.methodCallArgs(node);
    if (args.len != 1 or tags[args[0]] != .expr_path) return null;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[args[0]], a.nodes.items(.rhs)[args[0]]);
    if (path.len == 0) return null;
    const tc = self.tctx;
    const output = if (hint < tc.types.len and tc.types.items(.tag)[hint] == .result_ty) tc.types.items(.a)[hint] else typeck.TY_ERROR;
    const leaf = self.tokSlice(path.toks[path.len - 1]);
    const ty = if (path.len == 1) blk: {
        if (self.lookupLocal(try self.ws.interner.intern(self.gpa, leaf)) != null) return null;
        break :blk try self.tupleConstructorType(leaf, output);
    } else blk: {
        const scope = try self.moduleScope(path.toks[0 .. path.len - 1]) orelse return null;
        const item = self.res.scopedType(scope, try self.ws.interner.intern(self.gpa, leaf)) orelse return null;
        break :blk self.constructorType(item, output);
    };
    if (ty >= tc.types.len or tc.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = tc.types.items(.a)[ty];
    if (!tc.structs.items(.is_tuple)[sid] or tc.structs.items(.field_len)[sid] != 1) return null;
    const field = tc.lookupStructFieldByIndex(ty, 0) orelse return null;
    if (field.ty == typeck.TY_ERROR or field.ty >= tc.types.len or tc.types.items(.tag)[field.ty] != .array) return null;
    return field.ty;
}

fn lowerExprWithHintImpl(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    if (node == parser.null_node or self.isTerminated()) {
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const a = self.ast();
    const tag = a.nodes.items(.tag)[node];
    const main_tok = a.nodes.items(.main_tok)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];

    switch (tag) {
        .expr_block => return self.lowerBlockWithHint(node, hint_ty),
        .expr_unsafe_block, .expr_const_block, .expr_try_block => return self.lowerBlockWithHint(lhs, hint_ty),
        .expr_paren => return self.lowerExprWithHint(lhs, hint_ty),
        .expr_literal => return @import("literals.zig").lower(self, node, main_tok, hint_ty),
        .expr_path => {
            if (self.parsePathTarget(node, hint_ty)) |target| {
                try self.out.prepareClosure(self.gpa);
                // Function items carry their identity in the monomorphized callable type.
                const id: u32 = @intCast(self.out.closures.items.len);
                const ty = try self.tctx.internClosure(self.gpa, id, typeck.TY_VOID);
                try self.out.closures.append(self.gpa, .{
                    .parse_target = target,
                    .file_id = self.file_id,
                    .node = node,
                    .self_ty = self.self_ty,
                    .subst = self.subst,
                    .env_struct_ty = typeck.TY_VOID,
                    .closure_ty = ty,
                });
                return .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
            }
            return self.lowerPathExpr(node, lhs, rhs, hint_ty);
        },
        .expr_unary => return self.lowerUnary(main_tok, lhs, rhs, hint_ty),
        .expr_binary => return self.lowerBinary(main_tok, lhs, rhs, hint_ty),
        .expr_assign => return self.lowerAssign(main_tok, lhs, rhs),
        .expr_cast => return self.lowerCast(lhs, rhs, hint_ty),
        .expr_try => return self.lowerTryExpr(lhs, hint_ty),
        .expr_closure => return self.lowerClosureExpr(node),
        .expr_call => {
            const sym = try self.localPathSym(lhs);
            if (sym != .empty and self.lookupLocal(sym) == null) {
                if (@import("paths.zig").importedBound(self, sym)) |bound_tag| {
                    const args = a.callArgs(node);
                    if (args.len != 1 or bound_tag == .Unbounded) return error.UnsupportedConstruct;
                    const elem = self.tctx.boundElem(hint_ty) orelse typeck.TY_ERROR;
                    const value = try @import("../call/construct.zig").lowerArgument(self, args[0], elem) orelse return self.poisonVal();
                    return self.emitBound(if (elem == typeck.TY_ERROR) value.ty else elem, bound_tag, value);
                }
                if (namedVariant(self, sym)) |found|
                    return self.lowerVariantCall(found.enum_ty, found.vloc, a.callArgs(node));
            }
            return self.lowerCall(node, lhs, hint_ty);
        },
        .expr_method_call => {
            if (a.methodCallArgs(node).len == 0) {
                if (try @import("slices.zig").lowerSliceConversion(self, lhs, self.tokSlice(main_tok), hint_ty)) |v| return v;
                if (try @import("literals.zig").lowerCStrMethod(self, lhs, self.tokSlice(main_tok))) |v| return v;
            }
            if (try @import("../call.zig").threadBuilderSpawn(self, node)) |spawned| return spawned;
            if (std.mem.eql(u8, self.tokSlice(main_tok), "extend")) {
                if (try lowerVecExtend(self, lhs, a.methodCallArgs(node))) |result| return result;
            }
            if (std.mem.eql(u8, self.tokSlice(main_tok), "then")) {
                const args = a.methodCallArgs(node);
                if (args.len == 1 and a.nodes.items(.tag)[args[0]] == .expr_path) {
                    const path = self.collectPathSegments(a.nodes.items(.lhs)[args[0]], a.nodes.items(.rhs)[args[0]]);
                    if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Instant") and
                        std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "now") and try self.scopedOwner(path) == null)
                    {
                        // The intrinsic has no function body. Read the clock only on Some.
                        const flag = try self.loadThroughRefs(try self.lowerExpr(lhs));
                        if (flag.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
                        const option = try self.emitOptionNone(try self.tctx.internOption(self.gpa, typeck.TY_INSTANT));
                        const present = try self.b.createBlock();
                        const done = try self.b.createBlock();
                        try self.b.branch(try self.toScalar(flag), present, done);
                        self.b.switchToBlock(present);
                        try self.b.sealBlock(present);
                        try self.b.store64(option.val, try self.nowNanos(), 8);
                        try self.b.store64(option.val, try self.b.constU64(1), 0);
                        try self.b.jump(done);
                        self.b.switchToBlock(done);
                        try self.b.sealBlock(done);
                        return option;
                    }
                }
            }
            if (std.mem.eql(u8, self.tokSlice(main_tok), "map")) {
                if (try mapConstructorInput(self, node, lhs, hint_ty)) |input| {
                    const recv_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
                        try self.tctx.internOption(self.gpa, input)
                    else
                        try self.tctx.internResult(self.gpa, input, typeck.TY_ERROR);
                    const recv = try self.lowerExprWithHint(lhs, recv_hint);
                    if (self.recovering and recv.ty == typeck.TY_ERROR) return self.poisonVal();
                    return self.dispatchMethod(node, lhs, "map", hint_ty, recv, null, 0);
                }
            }
            if (std.mem.eql(u8, self.tokSlice(main_tok), "push")) try @import("hints.zig").refinePushReceiver(self, node, lhs);
            const res = try self.lowerMethodCall(node, main_tok, lhs, hint_ty);
            if (a.methodCallArgs(node).len == 0 and std.mem.eql(u8, self.tokSlice(main_tok), "borrow"))
                return lowerBorrowDeref(self, res, hint_ty);
            return res;
        },
        .expr_field => return self.lowerFieldExpr(main_tok, lhs),
        .expr_index => return self.lowerIndexExpr(lhs, rhs),
        .expr_struct_lit => return self.lowerStructLit(main_tok, lhs, rhs, hint_ty),
        .expr_array => return self.lowerArrayLit(lhs, rhs, hint_ty),
        .expr_array_repeat => return self.lowerArrayRepeat(lhs, rhs, hint_ty),
        .expr_tuple => {
            if (lhs == rhs) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            const elems = a.extra_data.items[lhs..rhs];
            const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .tuple and
                self.tctx.types.items(.b)[hint_ty] == elems.len;
            const vals = try self.gpa.alloc(Val, elems.len);
            defer self.gpa.free(vals);
            const tys = try self.gpa.alloc(TypeId, elems.len);
            defer self.gpa.free(tys);
            for (elems, 0..) |node_idx, i| {
                const field = if (hinted) self.tupleField(hint_ty, @intCast(i)) else null;
                vals[i] = try self.lowerExprWithHint(node_idx, if (field) |f| f.ty else typeck.TY_ERROR);
                if (self.recovering and vals[i].ty == typeck.TY_ERROR) {
                    tys[i] = typeck.TY_ERROR;
                    continue;
                }
                if (field) |f| {
                    if (isPairType(self.tctx, f.ty) and !typeHasUnknown(self.tctx, f.ty)) vals[i] = try self.coercePair(vals[i], f.ty);
                    if (self.tctx.isInt(f.ty) and self.tctx.isInt(vals[i].ty) and f.ty != vals[i].ty) {
                        const s = try self.toScalar(vals[i]);
                        vals[i] = .{
                            .kind = .scalar,
                            .ty = f.ty,
                            .val = if (self.tctx.isSigned(vals[i].ty)) try self.signExtendFromType(s, vals[i].ty) else try self.maskToWidth(s, vals[i].ty),
                        };
                    }
                }
                tys[i] = vals[i].ty;
            }
            if (self.recovering and std.mem.indexOfScalar(TypeId, tys, typeck.TY_ERROR) != null) return self.poisonVal();
            const ty = try self.tctx.internTuple(self.gpa, tys);
            const layout = self.tctx.layoutOf(ty);
            const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
            for (vals, 0..) |v, i| {
                const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.emitStoreTyped(ptr, field.offset, field.ty, v);
                try self.consumeLocal(elems[i], .move);
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = ptr };
        },
        .expr_range => {
            const inclusive = self.lexed().tokens.items(.tag)[main_tok] == .dot_dot_eq;
            if (inclusive and rhs == parser.null_node) return error.UnsupportedConstruct;
            const shape: typeck.RangeKind = if (lhs == parser.null_node)
                (if (rhs == parser.null_node) .full else if (inclusive) .to_inclusive else .to)
            else if (rhs == parser.null_node) .from else if (inclusive) .inclusive else .exclusive;
            const hint_elem = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .range_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            const lo: ?Val = if (shape.hasStart()) try self.lowerExprWithHint(lhs, hint_elem) else null;
            const hi_hint = if (hint_elem == typeck.TY_ERROR and lo != null) lo.?.ty else hint_elem;
            const hi: ?Val = if (shape.hasEnd()) try self.lowerExprWithHint(rhs, hi_hint) else null;
            const elem = if ((hi_hint == typeck.TY_ERROR or (hint_elem == typeck.TY_ERROR and hi_hint == typeck.TY_I64)) and hi != null)
                hi.?.ty
            else
                hi_hint;
            const range = try self.tctx.internRangeKind(self.gpa, elem, shape);
            const layout = self.tctx.layoutOf(range);
            const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
            for ([_]?Val{ lo, hi }, [_]u32{ 0, self.tctx.rangeStride(range) }) |endpoint, offset| {
                if (endpoint) |v| {
                    if (v.kind == .scalar and layout.size == 16 and elem != typeck.TY_F32)
                        try self.b.store64(ptr, v.val, offset)
                    else
                        try self.emitStoreTyped(ptr, offset, elem, v);
                } else try self.b.store64(ptr, try self.b.constU64(0), offset);
            }
            if (lo != null) try self.consumeLocal(lhs, .move);
            if (hi != null) try self.consumeLocal(rhs, .move);
            return .{ .kind = .agg_ptr, .ty = range, .val = ptr };
        },
        .expr_if => return self.lowerIfExpr(lhs, rhs, hint_ty),
        .expr_match => return self.lowerMatchExpr(lhs, rhs, hint_ty),
        .expr_while => return self.lowerWhileExpr(main_tok, lhs, rhs),
        .expr_for => {
            const lbl = self.loopLabel(main_tok);
            if (lbl.len == 0 or rhs <= lhs + 2) return self.lowerForExpr(main_tok, lhs, rhs);
            const saved = @import("blocks.zig").pending_for_label;
            defer @import("blocks.zig").pending_for_label = saved;
            @import("blocks.zig").pending_for_label = .{
                .body_node = a.extra_data.items[lhs + 2],
                .label = lbl,
                .loop_depth = self.loops.items.len,
            };
            return self.lowerForExpr(main_tok, lhs, rhs);
        },
        .expr_loop => return self.lowerLoopExpr(main_tok, lhs, hint_ty),
        .expr_return => {
            const ret_ty = if (self.inline_exit) |exit| exit.ty else self.abi.ret_ty;
            var rv: Val = if (lhs != parser.null_node)
                try self.lowerExprWithHint(lhs, ret_ty)
            else
                .{ .kind = .void_val, .ty = typeck.TY_VOID };
            if (rv.kind == .scalar and self.tctx.isInt(ret_ty) and self.tctx.types.items(.tag)[rv.ty] == .ref_imm and self.tctx.derefType(rv.ty) == ret_ty)
                rv = try self.emitLoadTyped(rv.val, 0, ret_ty);
            try self.consumeLocal(lhs, .move);
            if (self.inline_exit) |exit| {
                if (!self.isTerminated()) try self.finishInlineReturn(exit, rv);
            } else try self.emitReturnVal(try self.coercePair(rv, ret_ty));
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        },
        .expr_break, .expr_continue => {
            if (self.loops.items.len > 0) {
                var loop_idx = self.loops.items.len - 1;
                if (main_tok + 1 < self.lexed().tokens.len and self.lexed().tokens.items(.tag)[main_tok + 1] == .lifetime) {
                    const target = self.tokSlice(main_tok + 1);
                    while (!std.mem.eql(u8, self.loops.items[loop_idx].label, target)) {
                        if (loop_idx == 0) return error.UnsupportedConstruct;
                        loop_idx -= 1;
                    }
                }
                if (tag == .expr_break and lhs != parser.null_node) {
                    const bv = try self.moveFileTail(try self.lowerExpr(lhs), 0);
                    try self.consumeLocal(lhs, .move);
                    const lctx = &self.loops.items[loop_idx];
                    if (lctx.break_var) |bvar| {
                        if (bv.kind == .void_val) {
                            if (self.isTerminated()) return bv;
                        } else {
                            try self.b.writeVar(bvar, self.b.current_block, bv.val);
                            if (isPairKind(bv.kind)) {
                                if (lctx.break_len_var == null) lctx.break_len_var = self.allocVarId();
                                try self.b.writeVar(lctx.break_len_var.?, self.b.current_block, bv.len);
                            }
                        }
                        lctx.break_kind = bv.kind;
                        lctx.break_ty = bv.ty;
                        lctx.has_break_val = true;
                    }
                }
                if (!self.isTerminated()) {
                    const lctx = self.loops.items[loop_idx];
                    const target_blk = if (tag == .expr_break) lctx.break_blk else lctx.continue_blk;
                    try self.releaseLocks(0, loop_idx + 1);
                    try self.b.jump(target_blk);
                }
            }
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        },
        .expr_macro_call => return self.lowerMacroExpr(node, main_tok, rhs, hint_ty),
        else => return .{ .kind = .void_val, .ty = typeck.TY_VOID },
    }
}

// Vec<T> constrains the source item through a type-preserving take adapter.
// Supply that hint before the producer defaults unsuffixed literals to i32.
fn lowerVecExtend(self: *FnLowerer, receiver: NodeIndex, args: []const NodeIndex) anyerror!?Val {
    if (args.len != 1) return null;
    const a = self.ast();
    const adapter = args[0];
    if (a.nodes.items(.tag)[adapter] != .expr_method_call or
        !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[adapter]), "take") or
        a.methodCallArgs(adapter).len != 1) return null;
    const source = a.nodes.items(.lhs)[adapter];
    if (a.nodes.items(.tag)[source] != .expr_call) return null;
    const callee = a.nodes.items(.lhs)[source];
    if (a.nodes.items(.tag)[callee] != .expr_path) return null;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
    const calls = @import("../call/dispatch.zig");
    const registry = @import("../call/registry.zig");
    if (path.len < 2) return null;
    const op = registry.operation(self.tokSlice(path.toks[path.len - 1]));
    if (op != .repeat and op != .once) return null;
    if (try @import("../call/construct.zig").scopedFunction(self, path) != null) return null;
    const alias = self.importedOwner(path);
    const owner = if (alias) |binding| self.ws.interner.get(binding.name) else self.tokSlice(path.toks[path.len - 2]);
    if (calls.resolveModule(self, path, try self.scopedOwner(path), null, alias, calls.namespaceOwner(owner)) != .iter) return null;
    const ty = self.tctx.derefAll(try self.hintReceiverType(receiver, &.{}, adapter) orelse return null);
    if (self.tctx.types.items(.tag)[ty] != .vec_ty or self.bufferElem(ty) == typeck.TY_ERROR) return null;
    const place = try self.lowerPlaceAddr(receiver, .receiver) orelse return error.UnsupportedConstruct;
    const dest = if (place.ty == ty)
        Val{ .kind = .agg_ptr, .ty = ty, .val = place.ptr }
    else
        try self.loadThroughRefs(try self.emitLoadTyped(place.ptr, 0, place.ty));
    const input = try self.lowerExprWithHint(source, ty);
    const taken = try self.iteratorMethod(input, .take, a.methodCallArgs(adapter), ty) orelse return error.UnsupportedConstruct;
    _ = try self.consumeIterator(try self.forIterator(taken), .{ .extend = dest }, typeck.TY_VOID);
    return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
}
