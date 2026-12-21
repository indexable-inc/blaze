const emitGenericItemCallWithReceiver = @import("../call/generic_call.zig").emitGenericItemCallWithReceiver;
const lowerOwnedArgument = @import("../call/construct.zig").lowerOwnedArgument;
const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const SymId = root.SymId;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Op = root.Op;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const transpose = @import("option_result.zig").transpose;
const OptionBinary = @import("option_result.zig").OptionBinary;
const invokeCombinatorCallable = @import("option_result.zig").invokeCombinatorCallable;
const ResultOp = @import("option_result.zig").ResultOp;

pub fn dispatch(self: *FnLowerer, method_call: @import("dispatch.zig").Call, current: Val, deref_ty: TypeId, string: bool) anyerror!Val {
    var recv = current;
    const call_node = method_call.call_node;
    const recv_node = method_call.recv_node;
    const meth_name = method_call.meth_name;
    const hint_ty = method_call.hint_ty;
    const initial = method_call.initial;
    const depth = method_call.depth;
    const args = method_call.args;
    const unwrap_unchecked = method_call.unwrap_unchecked;

    if (args.len == 0 and std.mem.eql(u8, meth_name, "transpose") and deref_ty < self.tctx.types.len) {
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
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flatten") and self.tctx.types.items(.tag)[inner_ty] == .option_ty) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .default);
        }
        if (args.len == 1) {
            if (std.meta.stringToEnum(OptionBinary, meth_name)) |op| {
                try self.consumeLocal(recv_node, .move);
                return self.lowerOptionBinary(op, opt_ptr, deref_ty, args[0], hint_ty);
            }
        }
        const some = std.mem.eql(u8, meth_name, "is_some");
        if (some or std.mem.eql(u8, meth_name, "is_none")) {
            // Predicates borrow the option. Keep an owned call result alive
            // until the end of this statement, including nested arguments.
            const source = self.ast().nodes.items(.tag)[recv_node];
            if (depth == 0 and initial.ty == deref_ty and (source == .expr_call or source == .expr_method_call) and
                @import("../traits.zig").needsScopeDrop(self, deref_ty))
                try @import("../core/memory_drops.zig").trackDrop(self, opt_ptr, null, deref_ty, 0, true);
            const tag_v = try self.b.load64(opt_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (some) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked) {
            try self.consumeLocal(recv_node, .move);
            if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(opt_ptr, 8, inner_ty);
        }
        if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
            try self.consumeLocal(recv_node, .move);
            // Evaluate `expect(msg)` argument eagerly so side effects are preserved.
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            const tag_v = try self.b.load64(opt_ptr, 0);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
            return self.emitLoadTyped(opt_ptr, 8, inner_ty);
        }
        if ((std.mem.eql(u8, meth_name, "copied") or std.mem.eql(u8, meth_name, "cloned")) and args.len == 0) {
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
            const payload = if (!fat and std.mem.eql(u8, meth_name, "cloned")) try self.emitDeepClone(loaded, val_ty) else loaded;
            try self.emitStoreTyped(slot, 8, val_ty, payload);
            try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
        }
        if (std.mem.eql(u8, meth_name, "map") and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerConditionalOption(try self.b.load64(opt_ptr, 0), .{
                .map = .{ .ptr = opt_ptr, .ty = inner_ty, .func = args[0] },
            }, hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "map_or") and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            // Evaluate the default eagerly, before branching on the tag.
            const on_none = (try lowerOwnedArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[1], hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "map_or_else") and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            return @import("option_result.zig").lowerPayloadMapOrWith(self, .some, opt_ptr, inner_ty, .{ .lazy_zero = args[0] }, args[1], hint_ty);
        }
        const is_none_or = std.mem.eql(u8, meth_name, "is_none_or");
        if (args.len == 1 and (is_none_or or std.mem.eql(u8, meth_name, "is_some_and"))) {
            try self.consumeLocal(recv_node, .move);
            const on_none = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(is_none_or)) };
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[0], typeck.TY_BOOL);
        }
        if (std.mem.eql(u8, meth_name, "and_then") and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerOptionAndThen(opt_ptr, inner_ty, args[0], hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "or_else") and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .{ .or_else = args[0] });
        }
        const insert = args.len == 1 and std.mem.eql(u8, meth_name, "insert");
        const replace = args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const get_value = args.len == 1 and std.mem.eql(u8, meth_name, "get_or_insert");
        const get_with = args.len == 1 and std.mem.eql(u8, meth_name, "get_or_insert_with");
        const get_default = args.len == 0 and std.mem.eql(u8, meth_name, "get_or_insert_default");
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
        if (std.mem.eql(u8, meth_name, "take") and args.len == 0) {
            const layout = self.tctx.layoutOf(deref_ty);
            const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitCopyBytes(copy_slot, opt_ptr, layout.size);
            try self.b.store64(opt_ptr, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = copy_slot };
        }
        if ((std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and args.len == 1) {
            try self.consumeLocal(recv_node, .move);
            const is_else = std.mem.eql(u8, meth_name, "ok_or_else");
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
        if (std.mem.eql(u8, meth_name, "filter") and args.len == 1) {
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
        const lazy_context = std.mem.eql(u8, meth_name, "with_context");
        if (args.len == 1 and (lazy_context or std.mem.eql(u8, meth_name, "context"))) {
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
        if (std.mem.eql(u8, meth_name, "is_ok")) {
            const tag_v = try self.b.load64(res_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)) };
        }
        if (std.mem.eql(u8, meth_name, "is_err")) {
            const tag_v = try self.b.load64(res_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked or (args.len == 0 and std.mem.eql(u8, meth_name, "unwrap_err_unchecked"))) {
            try self.consumeLocal(recv_node, .move);
            const payload_ty = if (unwrap_unchecked) ok_ty else err_ty;
            if (payload_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, payload_ty);
        }
        if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
            try self.consumeLocal(recv_node, .move);
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            return unwrapResult(self, res_ptr, ok_ty);
        }
        if (args.len == 0 and (std.mem.eql(u8, meth_name, "ok") or std.mem.eql(u8, meth_name, "err"))) {
            try self.consumeLocal(recv_node, .move);
            const want_err = std.mem.eql(u8, meth_name, "err");
            const payload_ty = if (want_err) err_ty else ok_ty;
            const tag_v = try self.b.load64(res_ptr, 0);
            const present = try self.b.cmp(if (want_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
            const discarded = if (want_err) ok_ty else err_ty;
            if (self.mayNeedDrop(discarded)) try @import("option_result.zig").dropPayloadIf(self, res_ptr, discarded, try self.b.cmp(.cmp_eq, present, try self.b.constU64(0)));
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
        if (std.mem.eql(u8, meth_name, "unwrap_err") or std.mem.eql(u8, meth_name, "expect_err")) {
            try self.consumeLocal(recv_node, .move);
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            const tag_v = try self.b.load64(res_ptr, 0);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
            if (err_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, err_ty);
        }
        if (args.len == 1) {
            const op = std.meta.stringToEnum(ResultOp, meth_name);
            if (op) |method| {
                try self.consumeLocal(recv_node, .move);
                return self.lowerResultMap((try self.loadThroughRefs(recv)).val, deref_ty, args[0], hint_ty, method);
            }
        }
        if (std.mem.eql(u8, meth_name, "map_or") and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            const on_err = (try lowerOwnedArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.ok, res_ptr, ok_ty, on_err, args[1], hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "map_or_else") and args.len == 2) {
            try self.consumeLocal(recv_node, .move);
            return @import("option_result.zig").lowerPayloadMapOrWith(self, .ok, res_ptr, ok_ty, .{ .lazy_err = .{ .node = args[0], .err_ty = err_ty } }, args[1], hint_ty);
        }
        const test_err = std.mem.eql(u8, meth_name, "is_err_and");
        if (args.len == 1 and (test_err or std.mem.eql(u8, meth_name, "is_ok_and"))) {
            try self.consumeLocal(recv_node, .move);
            const unmatched = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) };
            return self.lowerPayloadMapOr(if (test_err) .err else .ok, res_ptr, if (test_err) err_ty else ok_ty, unmatched, args[0], typeck.TY_BOOL);
        }
        if (std.mem.eql(u8, meth_name, "map_err") and args.len == 1) {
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

    // Builtins have no nominal item. Match the resolver's Rust path head
    // before trying borrowed buffer methods (notably Vec<u8> -> [u8]).
    const builtin_owner = if (depth == 0 and deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .map_ty)
        try mapReceiverOwner(self, recv_node)
    else
        self.tctx.builtinOwner(deref_ty);
    var receiver_owner: SymId = .empty;
    if (builtin_owner) |owner_name| {
        const owner = try self.ws.interner.intern(self.gpa, owner_name);
        receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
            return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }

    // The ABI borrows the buffer as the method's fat self pointer.
    if (deref_ty != typeck.TY_STR and (string or self.tctx.sliceElemType(recv.ty) == typeck.TY_U8 or
        (self.tctx.types.items(.tag)[deref_ty] == .vec_ty and self.bufferElem(deref_ty) == typeck.TY_U8)))
    {
        const owner = try self.ws.interner.intern(self.gpa, if (string) "str" else "[u8]");
        if (receiver_owner == .empty) receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item| {
            if (string) {
                var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return emitGenericItemCallWithReceiver(self, item, typeck.TY_STR, view, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
            const target = try self.tctx.internSlice(self.gpa, typeck.TY_U8);
            return emitGenericItemCallWithReceiver(self, item, target, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (!string and deref_ty != typeck.TY_STR and self.tctx.sliceElemType(recv.ty) != null) {
        if (self.ws.interner.lookup("slice")) |owner| {
            const method = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
                return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (self.ws.interner.lookup(meth_name)) |sym| {
        if (try @import("../traits.zig").arrayMethod(self, deref_ty, null, sym)) |item|
            return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }
    // 7. User-defined inherent method, trait impl method, inherited trait default method,
    //    OR blanket `impl<'a, M: Trait> Trait for &'a M` dispatch.
    if (self.tctx.structNameSym(deref_ty)) |owner_sym| {
        const meth_sym = try self.ws.interner.intern(self.gpa, meth_name);
        if (try self.lookupDotMethod(deref_ty, owner_sym, meth_sym)) |meth_item| {
            return emitGenericItemCallWithReceiver(self, meth_item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "hash_one")) {
            if (try @import("hash_format.zig").hashOne(self, recv, args[0])) |value| return value;
        }
        if (try self.derefMethod(deref_ty, false)) |shared| {
            if (depth == 8) return error.UnsupportedConstruct;
            var method = shared;
            // The first projection determines the borrow for the whole chain.
            const mutable = if (depth == 0)
                try self.needsMutableTarget(deref_ty, meth_sym)
            else
                self.tctx.types.items(.tag)[initial.ty] == .ref_mut;
            if (mutable) {
                // Lvalue lowering already strips one reference from locals.
                var source = initial.ty;
                if (depth == 0) {
                    const sym = try self.localPathSym(recv_node);
                    if (sym != .empty) {
                        if (self.lookupLocal(sym)) |local| source = local.ty;
                    }
                }
                try self.requireMutablePath(source, deref_ty);
                method = try self.derefMethod(deref_ty, true) orelse return error.UnsupportedConstruct;
            }
            const projected = try self.projectDeref(method, deref_ty, recv, mutable);
            const inner = self.tctx.derefType(projected.ty);
            const place: ?LvalueAddr = if (projected.kind == .scalar and inner != projected.ty)
                .{ .ptr = projected.val, .ty = inner }
            else
                null;
            return self.dispatchMethod(call_node, recv_node, meth_name, hint_ty, projected, place, depth + 1);
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
            return self.emitWriterAll(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), .bytes);
    } else {
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.tctx.types.items(.tag)[deref_ty] == .generic_param) {
            const generic: SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[deref_ty]));
            if (self.boundPathMethod(generic, deref_ty, receiver_owner, method)) |item| {
                if (self.takesReceiver(item))
                    return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
        const local_iterator = self.iterators.contains(recv.val);
        if (self.lookupBlanketDefault(deref_ty, receiver_owner, method, local_iterator) orelse self.blanketMethod(deref_ty, method, null)) |item| {
            if (self.takesReceiver(item)) {
                // Generic Self can escape into a field. The local marker has no cursor storage.
                if (local_iterator) recv = try self.iteratorArgument(recv, typeck.TY_ERROR);
                return emitGenericItemCallWithReceiver(self, item, if (local_iterator) recv.ty else deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
    }

    // Fallback: ref-blanket impls `impl<T: Bound> Trait for &T` / `&mut T`
    // (e.g. `impl<T: AsRawFd> MmapAsRawDesc for &T`), checked after direct/builtin methods.
    if (self.ws.interner.lookup(meth_name)) |name| {
        var base_val = initial;
        if (base_val.kind == .agg_ptr and self.tctx.types.items(.tag)[base_val.ty] != .ref_imm and
            self.tctx.types.items(.tag)[base_val.ty] != .ref_mut)
        {
            const lsym = try self.localPathSym(recv_node);
            if (lsym != .empty) {
                if (self.lookupLocal(lsym)) |loc| {
                    const ltag = self.tctx.types.items(.tag)[loc.ty];
                    if ((ltag == .ref_imm or ltag == .ref_mut) and self.tctx.derefType(loc.ty) == base_val.ty) {
                        base_val = .{ .kind = .scalar, .ty = loc.ty, .val = base_val.val };
                    }
                }
            }
        }
        // An impl for &T may take self by value, borrowing a T place.
        if (base_val.ty == deref_ty and self.res.first_ref_impl[0] != null) {
            const borrowed = try self.tctx.internRef(self.gpa, deref_ty, false);
            if (self.lookupRefBlanketMethod(borrowed, name)) |item| {
                const view: Val = if (method_call.recv_lv) |place| .{ .kind = .scalar, .ty = borrowed, .val = place.ptr } else try self.referenceValue(base_val, false);
                return self.callRefBlanket(item, view, call_node, hint_ty);
            }
        }
        var ty = base_val.ty;
        while (self.tctx.types.items(.tag)[ty] == .ref_imm or self.tctx.types.items(.tag)[ty] == .ref_mut) {
            if (self.lookupRefBlanketMethod(ty, name)) |item| {
                var value = base_val;
                while (value.ty != ty) value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
                return self.callRefBlanket(item, value, call_node, hint_ty);
            }
            ty = self.tctx.derefType(ty);
        }
    }

    if (args.len == 1) {
        const primitive = self.tctx.isInt(deref_ty) or self.tctx.isFloat(deref_ty) or deref_ty == typeck.TY_BOOL or deref_ty == typeck.TY_CHAR;
        const eq = primitive and std.mem.eql(u8, meth_name, "eq");
        const partial = std.mem.eql(u8, meth_name, "partial_cmp");
        if (eq or partial or std.mem.eql(u8, meth_name, "cmp")) {
            const hint = if (primitive) try self.tctx.internRef(self.gpa, deref_ty, false) else typeck.TY_ERROR;
            const rhs = try lowerArgument(self, args[0], hint) orelse return self.poisonVal();
            if (eq) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.emitGenericEq(recv, rhs) };
            return self.compareValues(recv, rhs, partial);
        }
    }
    if (args.len == 1 and meth_name.len == 2 and (meth_name[0] == 'l' or meth_name[0] == 'g') and (meth_name[1] == 't' or meth_name[1] == 'e')) {
        // A user-defined order can differ from the order of the fields.
        if (self.tctx.structNameSym(deref_ty)) |owner| {
            inline for (.{ "PartialOrd", "Ord" }, .{ "partial_cmp", "cmp" }) |trait_name, method_name| {
                if (self.ws.interner.lookup(trait_name)) |trait| {
                    if (self.ws.interner.lookup(method_name)) |method| {
                        if (self.lookupTraitMethod(deref_ty, owner, trait, method)) |item| {
                            const partial = comptime std.mem.eql(u8, method_name, "partial_cmp");
                            const target = if (partial) try self.tctx.internOption(self.gpa, typeck.TY_ORDERING) else typeck.TY_ORDERING;
                            const order = try self.emitGenericItemCall(item, deref_ty, recv, args, null, target);
                            const code = if (partial) (try self.emitLoadTyped(order.val, 8, typeck.TY_ORDERING)).val else order.val;
                            const zero = try self.b.constU64(0);
                            const op: Op = if (meth_name[1] == 'e') .cmp_le else .cmp_lt;
                            const yes = if (meth_name[0] == 'l') try self.b.cmp(op, code, zero) else try self.b.cmp(op, zero, code);
                            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (partial) try self.b.bitAnd(yes, try self.b.load64(order.val, 0)) else yes };
                        }
                    }
                }
            }
        }
        const rhs = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        const order = if (meth_name[0] == 'l') try self.compareKeys(recv, rhs) else try self.compareKeys(rhs, recv);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (meth_name[1] == 'e') try self.b.bitOr(order.less, order.equal) else order.less };
    }

    if (args.len == 1 and std.mem.eql(u8, meth_name, "hash")) {
        if (self.tctx.structNameSym(deref_ty)) |owner| {
            if (self.ws.interner.lookup("Hash")) |trait| {
                const method = try self.ws.interner.intern(self.gpa, meth_name);
                if (self.lookupTraitMethod(deref_ty, owner, trait, method)) |item|
                    return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
        const hasher = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        try @import("../traits.zig").emitDerivedHash(self, recv, hasher, recv.ty);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // Blanket ToString also covers built-in Display types such as ParseFloatError.
    if (args.len == 0 and std.mem.eql(u8, meth_name, "to_string"))
        return @import("dispatch.zig").displayString(self, recv);
    if (args.len == 1 and std.mem.eql(u8, meth_name, "fmt")) {
        const dest = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (dest.ty != try self.tctx.internString(self.gpa)) return error.UnsupportedConstruct;
        try self.formatValue(dest, recv, "");
        return self.formatOk();
    }

    if (args.len == 1 and (recv.kind == .agg_ptr or recv.kind == .slice or self.tctx.types.items(.tag)[deref_ty] == .enum_ty) and
        (std.mem.eql(u8, meth_name, "min") or std.mem.eql(u8, meth_name, "max")))
    {
        const rhs = (try lowerArgument(self, args[0], recv.ty) orelse return self.poisonVal());
        return self.selectExtremum(recv, rhs, std.mem.eql(u8, meth_name, "min"));
    }

    if (std.mem.eql(u8, meth_name, "into") and args.len == 0)
        return self.convertInto(recv, if (hint_ty == typeck.TY_ERROR) try self.traitBoundTarget(recv_node, recv.ty, .Into) else hint_ty);

    self.noteError("UnknownMethod", meth_name, call_node, "unknown method");
    if (self.opts.print_error) {
        std.debug.print("  -> unknown method: .{s} on type tag={s} (ty={d}) in {s}\n", .{ meth_name, if (deref_ty < self.tctx.types.len) @tagName(self.tctx.types.items(.tag)[deref_ty]) else "invalid", deref_ty, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
    }
    return error.UnknownFunction;
}

// Map families share a TypeId. Read the declaration in the enclosing
// function even when the use was parsed separately inside assert_eq!.
fn mapReceiverOwner(self: *FnLowerer, recv: root.NodeIndex) !?[]const u8 {
    const binding = try self.localPathSym(recv);
    if (binding == .empty or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    switch (self.res.items.items(.kind)[self.item_id]) {
        .fn_def, .method_def => {},
        else => return null,
    }
    const tree = &self.ws.files.items(.ast)[self.file_id];
    const info = tree.fnInfo(self.res.items.items(.ast_node)[self.item_id]);
    const none = root.parser.null_node;
    if (info.body == none) return null;
    const use = self.ast().nodes.items(.main_tok)[recv];
    const main = tree.nodes.items(.main_tok);
    const tags = tree.nodes.items(.tag);
    const lhs = tree.nodes.items(.lhs);
    const rhs = tree.nodes.items(.rhs);
    const name = self.ws.interner.get(binding);
    var annotation = none;
    var init = none;
    var i = info.body;
    while (i > 0) {
        i -= 1;
        if (main[i] <= main[info.body]) break;
        if (tags[i] != .stmt_let or main[i] >= use) continue;
        const decl = tree.letInfo(i);
        if (decl.pat == none or tags[decl.pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(main[decl.pat]), name)) continue;
        // A closing brace at the binding's own depth ends its scope.
        var nested: usize = 0;
        for (self.lexed().tokens.items(.tag)[main[i]..use]) |token| {
            if (token == .l_brace) nested += 1;
            if (token == .r_brace) {
                if (nested == 0) break;
                nested -= 1;
            }
        } else {
            annotation = decl.ty;
            init = decl.init_expr;
            break;
        }
    }
    if (annotation == none and init == none) {
        for (info.params) |param| {
            const pat = lhs[param];
            if (pat != none and tags[pat] == .pat_ident and std.mem.eql(u8, self.tokSlice(main[pat]), name)) {
                annotation = rhs[param];
                break;
            }
        }
    }
    while (annotation != none and tags[annotation] == .ty_ref) annotation = lhs[annotation];
    const node = if (annotation != none and tags[annotation] == .ty_path)
        annotation
    else if (init != none and tags[init] == .expr_call and tags[lhs[init]] == .expr_path)
        lhs[init]
    else
        return null;
    const path = self.collectPathSegments(lhs[node], rhs[node]);
    const offset: usize = if (node == annotation) 1 else 2;
    if (path.len < offset) return null;
    const family = self.tokSlice(path.toks[path.len - offset]);
    return if (std.mem.eql(u8, family, "HashMap") or std.mem.eql(u8, family, "BTreeMap")) family else null;
}

pub fn unwrapResult(self: *FnLowerer, ptr: root.ValueId, ok_ty: root.TypeId) !Val {
    const tag = try self.b.load64(ptr, 0);
    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(0)));
    if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    return self.emitLoadTyped(ptr, 8, ok_ty);
}
