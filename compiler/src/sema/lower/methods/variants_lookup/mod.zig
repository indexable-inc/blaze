const lowerOwnedArgument = @import("../../call/construct.zig").lowerOwnedArgument;
const lowerArgument = @import("../../call.zig").lowerArgument;
const root = @import("../../../lower.zig");
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const transpose = @import("../option_result.zig").transpose;
const OptionBinary = @import("../option_result.zig").OptionBinary;
const invokeCombinatorCallable = @import("../option_result.zig").invokeCombinatorCallable;
const ResultOp = @import("../option_result.zig").ResultOp;

pub fn dispatch(self: *FnLowerer, method_call: @import("../dispatch.zig").Call, recv: Val, deref_ty: TypeId, string: bool) anyerror!Val {
    const call_node = method_call.call_node;
    const recv_node = method_call.recv_node;
    const hint_ty = method_call.hint_ty;
    const initial = method_call.initial;
    const depth = method_call.depth;
    const args = method_call.args;
    const unwrap_unchecked = args.len == 0 and method_call.op == .unwrap_unchecked;

    if (args.len == 0 and method_call.op == .transpose and deref_ty < self.tctx.types.len) {
        const outer = self.tctx.types.items(.tag)[deref_ty];
        if (outer == .option_ty or outer == .result_ty) {
            const inner = self.tctx.types.items(.a)[deref_ty];
            const tag = self.tctx.types.items(.tag)[inner];
            if ((outer == .option_ty and tag == .result_ty) or (outer == .result_ty and tag == .option_ty)) {
                try self.consumeLocal(recv_node, .move);
                return transpose(self, (try self.loadThroughRefs(recv)).val, deref_ty, outer == .option_ty);
            }
        }
    }

    // 5. Built-in `Option<T>` methods & combinators: `.is_some()`, `.is_none()`, `.unwrap()`, `.expect()`, `.unwrap_or()`, `.map()`, `.map_or()`, `.and_then()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .option_ty) {
        const inner_ty = self.tctx.types.items(.a)[deref_ty];
        const opt_ptr = (try self.loadThroughRefs(recv)).val;
        if (args.len == 0 and method_call.op == .flatten and self.tctx.types.items(.tag)[inner_ty] == .option_ty) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .default);
        }
        if (args.len == 1) {
            if (@import("../../call/registry.zig").narrow(OptionBinary, method_call.op)) |op| {
                try self.consumeLocal(recv_node, .move);
                return self.lowerOptionBinary(op, opt_ptr, deref_ty, args[0], hint_ty);
            }
        }
        const some = method_call.op == .is_some;
        if (some or method_call.op == .is_none) {
            // Predicates borrow the option. Keep an owned call result alive
            // until the end of this statement, including nested arguments.
            const source = self.ast().nodes.items(.tag)[recv_node];
            if (depth == 0 and initial.ty == deref_ty and (source == .expr_call or source == .expr_method_call) and
                @import("../../traits.zig").needsScopeDrop(self, deref_ty))
                try @import("../../core/memory_drops.zig").trackDrop(self, opt_ptr, null, deref_ty, 0, true);
            const tag_v = try self.b.load64(opt_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (some) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked) {
            try self.consumeLocal(recv_node, .move);
            if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(opt_ptr, 8, inner_ty);
        }
        if (method_call.op == .unwrap or method_call.op == .expect)
            return checkedUnwrap(self, method_call, .some, opt_ptr, inner_ty);
        if ((method_call.op == .copied or method_call.op == .cloned) and args.len == 0) {
            const inner_tag = self.tctx.types.items(.tag)[inner_ty];
            const fat = inner_ty == typeck.TY_STR or self.tctx.isFatSlice(inner_ty) or self.tctx.isFatDyn(inner_ty);
            if (!fat and inner_tag != .ref_imm and inner_tag != .ref_mut) return error.UnsupportedConstruct;
            const val_ty = if (fat) inner_ty else self.tctx.types.items(.a)[inner_ty];
            const out_ty = if (fat) deref_ty else try self.tctx.internOption(self.gpa, val_ty);
            const layout = self.tctx.layoutOf(out_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const tag_v = try self.b.load64(opt_ptr, 0);
            try self.b.store64(slot, tag_v, 0);
            const some_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, done_blk);
            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            const loaded = if (fat)
                try self.emitLoadTyped(opt_ptr, 8, inner_ty)
            else
                try self.emitLoadTyped(try self.b.load64(opt_ptr, 8), 0, val_ty);
            const payload = if (!fat and method_call.op == .cloned) try self.emitDeepClone(loaded, val_ty) else loaded;
            try self.emitStoreTyped(slot, 8, val_ty, payload);
            try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
        }
        if (method_call.op == .map and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerConditionalOption(try self.b.load64(opt_ptr, 0), .{
                .map = .{ .ptr = opt_ptr, .ty = inner_ty, .func = args[0] },
            }, hint_ty);
        }
        if (method_call.op == .map_or and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            // Evaluate the default eagerly, before branching on the tag.
            const on_none = (try lowerOwnedArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[1], hint_ty);
        }
        if (method_call.op == .map_or_else and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            return @import("../option_result.zig").lowerPayloadMapOrWith(self, .some, opt_ptr, inner_ty, .{ .lazy_zero = args[0] }, args[1], hint_ty);
        }
        const is_none_or = method_call.op == .is_none_or;
        if (args.len == 1 and (is_none_or or method_call.op == .is_some_and)) {
            try self.consumeLocal(recv_node, .move);
            const on_none = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(is_none_or)) };
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[0], typeck.TY_BOOL);
        }
        if (method_call.op == .and_then and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerOptionAndThen(opt_ptr, inner_ty, args[0], hint_ty);
        }
        if (method_call.op == .or_else and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .{ .or_else = args[0] });
        }
        const insert = args.len == 1 and method_call.op == .insert;
        const replace = args.len == 1 and method_call.op == .replace;
        const get_value = args.len == 1 and method_call.op == .get_or_insert;
        const get_with = args.len == 1 and method_call.op == .get_or_insert_with;
        const get_default = args.len == 0 and method_call.op == .get_or_insert_default;
        if (insert or replace or get_value or get_with or get_default) {
            const eager = if (insert or replace or get_value) (try lowerOwnedArgument(self, args[0], inner_ty) orelse return self.poisonVal()) else null;
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };

            var old: ValueId = NONE;
            const done = if (insert or replace) null else try self.b.createBlock();
            if (done) |join| {
                const present = try self.b.createBlock();
                const vacant = try self.b.createBlock();
                try self.b.branch(try self.b.load64(opt_ptr, 0), present, vacant);
                self.b.switchToBlock(present);
                try self.b.sealBlock(present);
                if (eager) |unused| try self.dropValue(unused);
                try self.b.jump(join);
                self.b.switchToBlock(vacant);
                try self.b.sealBlock(vacant);
            } else if (replace) {
                old = (try self.emitSnapshot(opt_ptr, deref_ty)).val;
            } else {
                try self.dropValue(.{ .kind = .agg_ptr, .ty = deref_ty, .val = opt_ptr });
            }

            const new_value = eager orelse if (get_with)
                try self.invokeInlineCallableZero(args[0], inner_ty)
            else
                try self.emitDefaultValue(inner_ty);
            if (!self.isTerminated()) {
                if (inner_ty != typeck.TY_VOID) try self.emitStoreTyped(opt_ptr, 8, inner_ty, new_value);
                try self.b.store64(opt_ptr, try self.b.constU64(1), 0);
                if (done) |join| try self.b.jump(join);
            }
            if (done) |join| {
                self.b.switchToBlock(join);
                try self.b.sealBlock(join);
            }
            if (replace) return .{ .kind = .agg_ptr, .ty = deref_ty, .val = old };
            const payload = try self.b.gep(opt_ptr, try self.b.constU64(8), 1);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner_ty, true), .val = payload };
        }
        if (method_call.op == .take and args.len == 0) {
            const layout = self.tctx.layoutOf(deref_ty);
            const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitCopyBytes(copy_slot, opt_ptr, layout.size);
            try self.b.store64(opt_ptr, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = copy_slot };
        }
        if ((method_call.op == .ok_or or method_call.op == .ok_or_else) and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            const is_else = method_call.op == .ok_or_else;
            const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.b)[hint_ty]
            else
                typeck.TY_ERROR;
            const eager_err: ?Val = if (!is_else) (try lowerOwnedArgument(self, args[0], err_hint) orelse return self.poisonVal()) else null;
            const tag_v = try self.b.load64(opt_ptr, 0);
            const some_blk = try self.b.createBlock();
            const none_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, none_blk);

            self.b.switchToBlock(none_blk);
            try self.b.sealBlock(none_blk);
            const ev = if (eager_err) |e| e else try self.invokeInlineCallableZero(args[0], err_hint);
            // A directly enclosing ? can require error conversion even
            // when the success expression has no expected type.
            const ast = self.ast();
            const parent = call_node + 1;
            const ret = self.abi.ret_ty;
            const propagate = parent < ast.nodes.len and ast.nodes.items(.tag)[parent] == .expr_try and
                ast.nodes.items(.lhs)[parent] == call_node and ret < self.tctx.types.len and
                self.tctx.types.items(.tag)[ret] == .result_ty;
            const target = if (propagate) self.tctx.types.items(.b)[ret] else err_hint;
            const err_ty = if (self.isBoxedError(target)) target else if (err_hint != typeck.TY_ERROR) err_hint else ev.ty;
            const payload_err = if (err_ty != ev.ty and self.isBoxedError(err_ty)) try self.boxErrorMessage(err_ty, ev) else ev;
            const res_ty = try self.tctx.internResult(self.gpa, inner_ty, err_ty);
            const res_l = self.tctx.layoutOf(res_ty);
            const out_slot = try self.emitEntryAlloca(@max(res_l.size, 8), @max(res_l.@"align", 8));
            try self.b.store64(out_slot, try self.b.constU64(1), 0);
            if (err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, err_ty, payload_err);
            try self.b.jump(merge_blk);

            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            if (eager_err) |unused| try self.dropValue(unused);
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (inner_ty != typeck.TY_VOID) {
                const iv = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
                try self.emitStoreTyped(out_slot, 8, inner_ty, iv);
            }
            try self.b.jump(merge_blk);

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .agg_ptr, .ty = res_ty, .val = out_slot };
        }
        if (method_call.op == .filter and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            const layout = self.tctx.layoutOf(deref_ty);
            const out_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            const tag_v = try self.b.load64(opt_ptr, 0);
            const check_blk = try self.b.createBlock();
            const keep_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const ref_ptr = try self.b.gep(opt_ptr, try self.b.constU64(8), 1);
            const ref_ty = try self.tctx.internRef(self.gpa, inner_ty, false);
            const pred_v = try invokeCombinatorCallable(self, args[0], .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, typeck.TY_BOOL);
            const keep = try self.toScalar(pred_v);
            if (self.mayNeedDrop(inner_ty)) try self.dropOptionPayloadIf(.{ .kind = .agg_ptr, .val = opt_ptr, .ty = deref_ty }, try self.b.cmp(.cmp_eq, keep, try self.b.constU64(0)));
            try self.b.branch(keep, keep_blk, done_blk);

            self.b.switchToBlock(keep_blk);
            try self.b.sealBlock(keep_blk);
            try self.emitCopyBytes(out_slot, opt_ptr, layout.size);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = out_slot };
        }
    }

    // 6. Built-in `Result<T, E>` methods & combinators: `.is_ok()`, `.is_err()`, `.unwrap()`, `.expect()`, `.ok()`, `.map()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .result_ty) {
        const ok_ty = self.tctx.types.items(.a)[deref_ty];
        const err_ty = self.tctx.types.items(.b)[deref_ty];
        const res_ptr = try self.toScalar(recv);
        const lazy_context = method_call.op == .with_context;
        if (args.len == 1 and (lazy_context or method_call.op == .context)) {
            try self.consumeLocal(recv_node, .move);
            const eager = if (lazy_context) null else (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const erased = try self.tctx.internAnyhowError(self.gpa, self.ws);
            const result_ty = try self.tctx.internResult(self.gpa, ok_ty, erased);
            const layout = self.tctx.layoutOf(result_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const failed = try self.b.load64(res_ptr, 0);
            try self.b.store64(slot, failed, 0);
            const failure = try self.b.createBlock();
            const success = try self.b.createBlock();
            const done = try self.b.createBlock();
            try self.b.branch(failed, failure, success);
            self.b.switchToBlock(success);
            try self.b.sealBlock(success);
            if (ok_ty != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, ok_ty, try self.emitLoadTyped(res_ptr, 8, ok_ty));
            try self.b.jump(done);
            self.b.switchToBlock(failure);
            try self.b.sealBlock(failure);
            const context = eager orelse try self.invokeInlineCallableZero(args[0], typeck.TY_ERROR);
            if (!self.isTerminated()) {
                const cause = try self.eraseError(try self.emitLoadTyped(res_ptr, 8, err_ty), erased);
                try self.emitStoreTyped(slot, 8, erased, try self.errorWithCause(context, erased, .{ .cause = cause }));
                try self.b.jump(done);
            }
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
        }
        if (method_call.op == .is_ok or method_call.op == .is_err) {
            const tag_v = try self.b.load64(res_ptr, 0);
            const test_op: root.Op = if (method_call.op == .is_ok) .cmp_eq else .cmp_ne;
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(test_op, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked or (args.len == 0 and method_call.op == .unwrap_err_unchecked)) {
            try self.consumeLocal(recv_node, .move);
            const payload_ty = if (unwrap_unchecked) ok_ty else err_ty;
            if (payload_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, payload_ty);
        }
        if (method_call.op == .unwrap or method_call.op == .expect)
            return checkedUnwrap(self, method_call, .ok, res_ptr, ok_ty);
        if (args.len == 0 and (method_call.op == .ok or method_call.op == .err)) {
            try self.consumeLocal(recv_node, .move);
            const want_err = method_call.op == .err;
            const payload_ty = if (want_err) err_ty else ok_ty;
            const tag_v = try self.b.load64(res_ptr, 0);
            const present = try self.b.cmp(if (want_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
            const discarded = if (want_err) ok_ty else err_ty;
            if (self.mayNeedDrop(discarded)) try @import("../option_result.zig").dropPayloadIf(self, res_ptr, discarded, try self.b.cmp(.cmp_eq, present, try self.b.constU64(0)));
            const opt_ty = try self.tctx.internOption(self.gpa, payload_ty);
            const layout = self.tctx.layoutOf(opt_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, present, 0);
            if (payload_ty != typeck.TY_VOID) {
                const ok_v = try self.emitLoadTyped(res_ptr, 8, payload_ty);
                try self.emitStoreTyped(slot, 8, payload_ty, ok_v);
            }
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (method_call.op == .unwrap_err or method_call.op == .expect_err)
            return checkedUnwrap(self, method_call, .err, res_ptr, err_ty);
        if (args.len == 1) {
            const op = @import("../../call/registry.zig").narrow(ResultOp, method_call.op);
            if (op) |method| {
                try self.consumeLocal(recv_node, .move);
                return self.lowerResultMap((try self.loadThroughRefs(recv)).val, deref_ty, args[0], hint_ty, method);
            }
        }
        if (method_call.op == .map_or and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            const on_err = (try lowerOwnedArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.ok, res_ptr, ok_ty, on_err, args[1], hint_ty);
        }
        if (method_call.op == .map_or_else and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            return @import("../option_result.zig").lowerPayloadMapOrWith(self, .ok, res_ptr, ok_ty, .{ .lazy_err = .{ .node = args[0], .err_ty = err_ty } }, args[1], hint_ty);
        }
        const test_err = method_call.op == .is_err_and;
        if (args.len == 1 and (test_err or method_call.op == .is_ok_and)) {
            try self.consumeLocal(recv_node, .move);
            const unmatched = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) };
            return self.lowerPayloadMapOr(if (test_err) .err else .ok, res_ptr, if (test_err) err_ty else ok_ty, unmatched, args[0], typeck.TY_BOOL);
        }
        if (method_call.op == .map_err and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.b)[hint_ty]
            else
                typeck.TY_ERROR;
            const tag_v = try self.b.load64(res_ptr, 0);
            const ok_blk = try self.b.createBlock();
            const err_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), ok_blk, err_blk);

            self.b.switchToBlock(err_blk);
            try self.b.sealBlock(err_blk);
            const old_err = if (err_ty == typeck.TY_VOID)
                Val{ .kind = .void_val, .ty = typeck.TY_VOID }
            else
                try self.emitLoadTyped(res_ptr, 8, err_ty);
            const mapped_err = try invokeCombinatorCallable(self, args[0], old_err, err_hint);
            const new_err_ty = if (err_hint != typeck.TY_ERROR) err_hint else mapped_err.ty;
            const out_res_ty = try self.tctx.internResult(self.gpa, ok_ty, new_err_ty);
            const out_l = self.tctx.layoutOf(out_res_ty);
            const out_slot = try self.emitEntryAlloca(@max(out_l.size, 8), @max(out_l.@"align", 8));
            if (!self.isTerminated()) {
                try self.b.store64(out_slot, try self.b.constU64(1), 0);
                if (new_err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, new_err_ty, mapped_err);
                try self.b.jump(merge_blk);
            }

            self.b.switchToBlock(ok_blk);
            try self.b.sealBlock(ok_blk);
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (ok_ty != typeck.TY_VOID) {
                const ov = try self.emitLoadTyped(res_ptr, 8, ok_ty);
                try self.emitStoreTyped(out_slot, 8, ok_ty, ov);
            }
            try self.b.jump(merge_blk);

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
        }
    }

    return @import("lookup.zig").dispatch(self, method_call, recv, deref_ty, string);
}

const Payload = enum { some, ok, err };

fn checkedUnwrap(self: *FnLowerer, call: @import("../dispatch.zig").Call, payload: Payload, ptr: ValueId, ty: TypeId) anyerror!Val {
    try self.consumeLocal(call.recv_node, .move);
    // Expect messages run before checking the discriminant, even on success.
    for (call.args) |arg| _ = try lowerArgument(self, arg, typeck.TY_ERROR) orelse return self.poisonVal();
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    if (payload == .ok) return unwrapResult(self, ptr, ty);
    const tag = try self.b.load64(ptr, 0);
    try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag, try self.b.constU64(0)));
    if (payload == .err and ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    return self.emitLoadTyped(ptr, 8, ty);
}

pub fn unwrapResult(self: *FnLowerer, ptr: root.ValueId, ok_ty: root.TypeId) !Val {
    const tag = try self.b.load64(ptr, 0);
    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(0)));
    if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    return self.emitLoadTyped(ptr, 8, ok_ty);
}
