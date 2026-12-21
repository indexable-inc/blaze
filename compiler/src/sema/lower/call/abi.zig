const lowerOperand = @import("construct.zig").lowerOperand;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const IrType = root.IrType;
const NONE = root.NONE;
const MonoFnSpec = root.MonoFnSpec;
const max_params = root.max_params;
const max_ssa_params = root.max_ssa_params;
const pack_index = root.pack_index;
const FnAbi = root.FnAbi;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const isRawPointer = root.isRawPointer;
const computeFnAbiFromSpec = root.computeFnAbiFromSpec;
const isPtrType = root.isPtrType;
const FnLowerer = root.FnLowerer;
const lowerArgument = @import("construct.zig").lowerArgument;
const InlineExit = @import("inline_callable.zig").InlineExit;

pub fn externScalar(self: *FnLowerer, ty: TypeId, value: ValueId) !ValueId {
    return self.maskToWidth(try self.signExtendFromType(value, ty), ty);
}

// The Debug JIT inherits Zig's crash reporter, which turns synchronous
// faults into SIGABRT. Drop only that handler in the forked test process.
fn forkTestProcess(reporter: usize) callconv(.c) c_int {
    const pid = @import("../../../codegen/executable_memory.zig").fork();
    if (pid != 0) return pid;
    const posix = std.posix;
    for ([_]posix.SIG{ .BUS, .SEGV, .ILL, .FPE }) |sig| {
        var action: posix.Sigaction = undefined;
        posix.sigaction(sig, null, &action);
        if (@intFromPtr(action.handler.sigaction) == reporter) {
            posix.sigaction(sig, &.{ .handler = .{ .handler = posix.SIG.DFL }, .mask = posix.sigemptyset(), .flags = 0 }, null);
        }
    }
    return pid;
}

const CallTarget = union(enum) {
    direct: FnId,
    indirect: ValueId,
};

pub fn emitCall(b: *root.ssa.SsaBuilder, target: CallTarget, ret: IrType, args: []const ValueId) !ValueId {
    if (args.len > pack_index + 1) return error.TooManyParams;
    return switch (target) {
        .direct => |id| b.call(id, ret, args),
        .indirect => |addr| b.callIndirect(addr, ret, args),
    };
}

pub fn emitExternCall(self: *FnLowerer, item_id: resolve.ItemId, args: []const NodeIndex) anyerror!Val {
    const row = self.res.items.get(item_id);
    const decl = self.ws.files.items(.ast)[row.file_id].fnInfo(row.ast_node);
    var values: [pack_index + 1]ValueId = undefined;
    if (args.len > values.len) return error.TooManyParams;
    const nodes = &self.ws.files.items(.ast)[row.file_id].nodes;
    const tags = self.ws.files.items(.lexed)[row.file_id].tokens.items(.tag);
    const variadic = decl.params.len != 0 and tags[nodes.items(.main_tok)[decl.params[decl.params.len - 1]]] == .dot_dot_dot;
    const fixed = decl.params.len - @as(usize, @intFromBool(variadic));
    if (args.len < fixed or (!variadic and args.len != fixed)) return error.UnsupportedConstruct;
    for (args, 0..) |arg, i| {
        const hint = if (i < fixed) try self.resolveTypeNodeIn(row, nodes.items(.rhs)[decl.params[i]]) else typeck.TY_ERROR;
        const v = try lowerArgument(self, arg, hint) orelse return self.poisonVal();
        const ty = if (i < fixed) hint else v.ty;
        if (isRawPointer(self.tctx, ty) or isPtrType(self.tctx, ty)) {
            values[i] = try self.toScalar(v);
            continue;
        }
        if (ty < typeck.TY_BOOL or ty > typeck.TY_ISIZE) return error.UnsupportedConstruct;
        values[i] = if (i >= fixed and (ty == typeck.TY_I8 or ty == typeck.TY_I16))
            try self.signExtendFromType(try self.toScalar(v), ty)
        else
            try self.externScalar(ty, try self.toScalar(v));
    }
    const ret = try self.resolveTypeNodeIn(row, decl.ret_ty);
    const ir: IrType = switch (ret) {
        typeck.TY_VOID, typeck.TY_NEVER => .void,
        typeck.TY_BOOL...typeck.TY_ISIZE => .u64,
        else => if (isPtrType(self.tctx, ret)) .ptr else return error.UnsupportedConstruct,
    };
    const name = self.res.link_names.get(item_id) orelse self.ws.interner.get(row.name);
    var operands: []const ValueId = values[0..args.len];
    const address = if (runtime_helpers.NestedJit.supported and self.opts.test_panic_addr != 0 and args.len == 1 and std.mem.eql(u8, name, "pthread_jit_write_protect_np")) blk: {
        break :blk try self.b.constTyped(.ptr, @intFromPtr(&runtime_helpers.NestedJit.protect));
    } else if (@import("builtin").os.tag != .windows and std.options.enable_segfault_handler and self.opts.test_panic_addr != 0 and args.len == 0 and ret == typeck.TY_I32 and std.mem.eql(u8, name, "fork")) blk: {
        var action: std.posix.Sigaction = undefined;
        std.posix.sigaction(.SEGV, null, &action);
        values[0] = try self.b.constU64(@intFromPtr(action.handler.sigaction));
        operands = values[0..1];
        break :blk try self.b.constTyped(.ptr, @intFromPtr(&forkTestProcess));
    } else blk: {
        const sym = try self.out.module.internExternSym(self.gpa, name);
        break :blk try self.b.externAddr(sym);
    };
    const target: CallTarget = .{ .indirect = address };
    const result = try emitCall(&self.b, target, ir, operands);
    // A diverging foreign call has no result and no normal successor.
    if (ret == typeck.TY_NEVER) try self.emitTrap(101);
    if (ir == .void) return .{ .kind = .void_val, .ty = ret };
    return .{ .kind = .scalar, .ty = ret, .val = try self.externScalar(ret, result) };
}

pub fn emitFnPointerCall(self: *FnLowerer, callee: Val, args: []const NodeIndex) anyerror!Val {
    // A borrowed owner points at the pair. Stop loading at the dyn object.
    const ptr = try self.loadThroughRefs(callee);
    const erased = ptr.kind == .dyn_obj;
    const skip: usize = @intFromBool(erased);
    const signature = if (erased) self.tctx.types.items(.a)[self.tctx.derefType(ptr.ty)] else ptr.ty;
    if (args.len + skip > max_params) return error.TooManyParams;
    if (args.len != self.tctx.types.items(.b)[signature]) return error.UnsupportedConstruct;
    const start = self.tctx.types.items(.a)[signature];
    var spec: MonoFnSpec = .{
        .kind = .fn_item,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_ERROR,
        .ret_ty = self.tctx.extra_types.items[start],
        .param_len = @intCast(args.len + skip),
    };
    const code = if (erased) ptr.len else ptr.val;
    const env: ?Val = if (erased) blk: {
        const env_ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true);
        spec.params[0] = .{ .name = .empty, .ty = env_ty, .is_self = true, .self_is_ref = true };
        break :blk .{ .kind = .scalar, .ty = env_ty, .val = ptr.val };
    } else null;
    var values: [max_params]Val = undefined;
    for (args, 0..) |arg, i| {
        const ty = self.tctx.extra_types.items[start + 1 + i];
        spec.params[i + skip] = .{ .name = .empty, .ty = ty, .is_self = false, .self_is_ref = false };
        values[i] = try lowerOperand(self, arg, ty, .parameter) orelse return self.poisonVal();
    }
    const abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    if (erased) {
        // A function item carries code but no environment.
        const plain = try self.b.createBlock();
        const captured = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, ptr.val, try self.b.constU64(0)), plain, captured);
        var exit = InlineExit{ .body = parser.null_node, .ty = spec.ret_ty };
        self.b.switchToBlock(captured);
        try self.b.sealBlock(captured);
        try self.finishInlineReturn(&exit, try self.emitAbiCall(spec, abi, code, env, values[0..args.len]));
        self.b.switchToBlock(plain);
        try self.b.sealBlock(plain);
        spec.param_len -= 1;
        for (0..args.len) |i| spec.params[i] = spec.params[i + 1];
        const plain_abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
        try self.finishInlineReturn(&exit, try self.emitAbiCall(spec, plain_abi, code, null, values[0..args.len]));
        self.b.switchToBlock(exit.join.?);
        try self.b.sealBlock(exit.join.?);
        if (exit.ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(exit.slot, 0, exit.ty);
    }
    return self.emitAbiCall(spec, abi, code, env, values[0..args.len]);
}

pub fn emitDirectCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, arg_nodes: []const NodeIndex) anyerror!Val {
    const spec = self.out.fn_specs.items[callee_id];
    var eval_args: [max_params]Val = undefined;
    var n_eval: usize = 0;

    for (spec.params[0..spec.param_len]) |p| {
        if (p.is_self) continue;
        if (n_eval == arg_nodes.len) break;
        const value = try lowerOperand(self, arg_nodes[n_eval], p.ty, .parameter) orelse return self.poisonVal();
        eval_args[n_eval] = if (p.ty < self.tctx.types.len and self.tctx.types.items(.tag)[p.ty] == .vec_ty and self.tctx.types.items(.b)[p.ty] == 1)
            try self.iteratorArgument(value, self.bufferElem(p.ty))
        else
            value;
        n_eval += 1;
    }
    return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_eval]);
}

pub fn emitPreEvaluatedCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
    return self.emitAbiCall(self.out.fn_specs.items[callee_id], self.out.fn_abis.items[callee_id], null, self_recv, eval_args);
}

fn adjustReceiver(self: *FnLowerer, p: root.MonoParamSpec, input: Val) anyerror!Val {
    var receiver = input;
    // A ref binding on a borrowed closure argument can supply &&T
    // to a method whose &self ABI expects just &T.
    if (p.self_is_ref and self.tctx.derefAll(receiver.ty) == self.tctx.derefAll(p.ty)) {
        const target = self.tctx.derefType(p.ty);
        // Borrow the descriptor or reference itself, including &self when Self = &T.
        const target_tag = self.tctx.types.items(.tag)[target];
        // Autoderef can expose the referent before selecting an impl for &T.
        // Reborrow it before passing the address of Self to the callee.
        if (target_tag == .ref_imm and self.tctx.derefType(target) == receiver.ty)
            receiver = try self.referenceValue(receiver, false);
        if (receiver.ty == target and !isPairType(self.tctx, p.ty) and
            (receiver.kind == .dyn_obj or target_tag == .ref_imm or target_tag == .ref_mut or isRawPointer(self.tctx, target)))
        {
            // A returned iterator can retain &self beyond this frame.
            if (receiver.kind == .dyn_obj) {
                if (@import("../expr.zig").takeMethodRecvPlace(self, target)) |ptr|
                    return Val{ .kind = .scalar, .ty = p.ty, .val = ptr };
            }
            return try self.referenceValue(receiver, self.tctx.types.items(.tag)[p.ty] == .ref_mut);
        }
        // Owned primitives and fieldless enum discriminants need storage for &self.
        if (receiver.ty == target and target != p.ty and
            (target_tag == .prim or (target_tag == .enum_ty and !self.tctx.enumHasPayload(target))) and
            !isPairType(self.tctx, p.ty))
        {
            const layout = self.tctx.layoutOf(target);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(slot, 0, target, receiver);
            return .{ .kind = .scalar, .ty = p.ty, .val = slot };
        }
        while (receiver.kind == .scalar and receiver.ty != p.ty) {
            const inner = self.tctx.derefType(receiver.ty);
            if (inner == receiver.ty or inner == target) break;
            receiver = try self.emitLoadTyped(receiver.val, 0, inner);
        }
    }
    if (!p.self_is_ref and self.tctx.derefAll(receiver.ty) == p.ty)
        return try self.loadThroughRefs(receiver);
    return receiver;
}

pub fn emitAbiCall(self: *FnLowerer, spec: MonoFnSpec, callee_abi: FnAbi, indirect: ?ValueId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
    if (self.recovering) {
        if (self_recv) |recv| if (recv.ty == typeck.TY_ERROR) return self.poisonVal();
        for (eval_args) |arg| if (arg.ty == typeck.TY_ERROR) return self.poisonVal();
    }
    var call_args: [max_ssa_params]ValueId = undefined;
    var n_args: usize = 0;

    var sret_slot: ValueId = NONE;
    if (callee_abi.has_sret) {
        const layout = self.tctx.layoutOf(callee_abi.ret_ty);
        sret_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
        call_args[n_args] = sret_slot;
        n_args += 1;
    }

    var arg_idx: usize = 0;
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) {
            if (!p.is_self and arg_idx < eval_args.len) arg_idx += 1;
            continue;
        }
        const v: Val = if (p.is_self)
            try adjustReceiver(self, p, self_recv orelse return error.UnsupportedConstruct)
        else blk: {
            if (arg_idx >= eval_args.len) return error.UnsupportedConstruct;
            const a_val = eval_args[arg_idx];
            arg_idx += 1;
            break :blk a_val;
        };

        if (isPairType(self.tctx, p.ty)) {
            const sl = try self.coercePair(v, p.ty);
            if (!isPairKind(sl.kind)) return error.UnsupportedConstruct;
            call_args[n_args] = sl.val;
            call_args[n_args + 1] = sl.len;
            n_args += 2;
        } else if (self.tctx.isAggregate(p.ty) and !p.self_is_ref) {
            const layout = self.tctx.layoutOf(p.ty);
            const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(copy_slot, 0, p.ty, v);
            call_args[n_args] = copy_slot;
            n_args += 1;
        } else {
            call_args[n_args] = try self.toScalar(try self.coercePair(v, p.ty));
            n_args += 1;
        }
    }

    if (n_args != callee_abi.ssa_param_count) return error.UnsupportedConstruct;
    if (callee_abi.needsPack()) {
        const overflow = call_args[pack_index..n_args];
        const pack = try self.emitEntryAlloca(@intCast(overflow.len * 8), 8);
        for (overflow, 0..) |value, i| try self.b.store64(pack, value, @intCast(i * 8));
        call_args[pack_index] = pack;
    }
    const physical_args = call_args[0..callee_abi.physicalCount()];
    const target: CallTarget = if (indirect) |addr| .{ .indirect = addr } else .{ .direct = callee_abi.fn_id };
    const ret_v = try emitCall(&self.b, target, callee_abi.ssa_ret_type, physical_args);
    if (callee_abi.has_sret) {
        if (isPairType(self.tctx, callee_abi.ret_ty)) {
            return self.emitLoadTyped(sret_slot, 0, callee_abi.ret_ty);
        }
        return .{ .kind = .agg_ptr, .ty = callee_abi.ret_ty, .val = sret_slot };
    }
    if (callee_abi.ssa_ret_type == .void) {
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    return .{ .kind = .scalar, .ty = callee_abi.ret_ty, .val = ret_v };
}
