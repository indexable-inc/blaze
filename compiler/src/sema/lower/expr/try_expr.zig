const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn lowerTryExpr(self: *FnLowerer, inner_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var inner_hint: TypeId = typeck.TY_ERROR;
    if (hint_ty != typeck.TY_ERROR and self.ast().nodes.items(.tag)[inner_node] == .expr_method_call and
        std.mem.eql(u8, self.tokSlice(self.ast().nodes.items(.main_tok)[inner_node]), "try_into"))
    {
        inner_hint = try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64);
    } else if (hint_ty != typeck.TY_ERROR and self.abi.ret_ty < self.tctx.types.len) {
        const rtag = self.tctx.types.items(.tag)[self.abi.ret_ty];
        if (rtag == .result_ty) {
            inner_hint = try self.tctx.internResult(self.gpa, hint_ty, self.tctx.types.items(.b)[self.abi.ret_ty]);
        } else if (rtag == .option_ty) {
            inner_hint = try self.tctx.internOption(self.gpa, hint_ty);
        }
    }
    const inner = try self.lowerExprWithHint(inner_node, inner_hint);
    if (inner.ty >= self.tctx.types.len) return inner;
    const tag = self.tctx.types.items(.tag)[inner.ty];
    if (tag == .result_ty or tag == .option_ty) try self.consumeLocal(inner_node, .move);

    if (tag == .result_ty) {
        const ok_ty = self.tctx.types.items(.a)[inner.ty];
        const err_ty = self.tctx.types.items(.b)[inner.ty];
        const ptr = try self.toScalar(inner);
        const discr = try self.b.load64(ptr, 0);
        const z = try self.b.constU64(0);
        const is_ok = try self.b.cmp(.cmp_eq, discr, z);

        const ok_blk = try self.b.createBlock();
        const err_blk = try self.b.createBlock();
        try self.b.branch(is_ok, ok_blk, err_blk);

        self.b.switchToBlock(err_blk);
        try self.b.sealBlock(err_blk);
        const err_val = try self.emitLoadTyped(ptr, 8, err_ty);
        const ret_err = try self.emitResultErr(err_val, self.abi.ret_ty);
        try self.emitReturnVal(ret_err);

        self.b.switchToBlock(ok_blk);
        try self.b.sealBlock(ok_blk);
        if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(ptr, 8, ok_ty);
    }

    if (tag == .option_ty) {
        const inner_ty = self.tctx.types.items(.a)[inner.ty];
        const ptr = try self.toScalar(inner);
        const discr = try self.b.load64(ptr, 0);

        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        try self.b.branch(discr, some_blk, none_blk);

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        if (self.inline_exit) |exit| {
            try self.finishInlineReturn(exit, try self.emitOptionNone(if (exit.ty == typeck.TY_ERROR) try self.tctx.internOption(self.gpa, typeck.TY_ERROR) else exit.ty));
        } else {
            try self.emitReturnVal(try self.emitOptionNone(self.abi.ret_ty));
        }

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(ptr, 8, inner_ty);
    }

    return inner;
}
