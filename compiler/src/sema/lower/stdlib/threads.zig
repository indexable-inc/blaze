const root = @import("../../lower.zig");
const std = root.std;
const ssa = root.ssa;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const FnId = root.FnId;
const IrType = root.IrType;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const appendRuntimeHelper = @import("runtime_fns.zig").appendRuntimeHelper;

// JoinHandle passes the first word back to its erased call target. Keep the
// block alive through pthread_join, including the worker's return storage.
pub const ThreadBlock = struct {
    pub const finished = 8;
    const thread = 16;
    const environment = 24;
    const code = 32;
    // Worker completion does not discharge the scope's obligation to join.
    pub const joined_off = 40;
    const result = 48;

    fn worker(self: *FnLowerer, abi: root.FnAbi) !FnId {
        var b = try ssa.SsaBuilder.init(self.gpa, "__blaze_thread_worker", &.{.ptr}, .ptr);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const tb = try b.param(0);
        const env = try b.load64(tb, environment);
        const target = try b.load64(tb, code);
        if (abi.has_sret) {
            const dst = try b.gep(tb, try b.constU64(result), 1);
            _ = try b.callIndirect(target, .void, &.{ dst, env });
        } else {
            const value = try b.callIndirect(target, abi.ssa_ret_type, &.{env});
            if (abi.ssa_ret_type != .void) try b.store64(tb, value, result);
        }
        try b.atomicStore(.u64, try b.gep(tb, try b.constU64(finished), 1), try b.constU64(1));
        try b.ret(try b.constTyped(.ptr, 0));
        return appendRuntimeHelper(self.gpa, self.out, try b.finish(), 1, .ptr);
    }

    fn join(self: *FnLowerer, abi: root.FnAbi, size: u64) !FnId {
        const params: []const IrType = if (abi.has_sret) &.{ .ptr, .ptr } else &.{.ptr};
        var b = try ssa.SsaBuilder.init(self.gpa, "__blaze_thread_join", params, abi.ssa_ret_type);
        defer b.deinit();
        const entry = try b.createBlock();
        const failed = try b.createBlock();
        const joined = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const dst = if (abi.has_sret) try b.param(0) else null;
        const tb = try b.param(@intFromBool(abi.has_sret));
        const target = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_join"));
        const zero = try b.constU64(0);
        // An explicit join can run on another scoped worker during teardown.
        // Claim the join once and publish its completion to other waiters.
        const status = try b.gep(tb, try b.constU64(joined_off), 1);
        const claim = try b.atomicCas(.u64, status, zero, try b.constU64(2));
        const owner = try b.createBlock();
        const wait = try b.createBlock();
        const publish = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, claim, zero), owner, wait);
        b.switchToBlock(wait);
        const yield_fn = try b.externAddr(try self.out.module.internExternSym(self.gpa, "sched_yield"));
        _ = try b.callIndirect(yield_fn, .u64, &.{});
        try b.branch(try b.cmp(.cmp_eq, try b.atomicLoad(.u64, status), try b.constU64(1)), joined, wait);
        try b.sealBlock(wait);
        b.switchToBlock(owner);
        try b.sealBlock(owner);
        const rc = try b.callIndirect(target, .u64, &.{ try b.load64(tb, thread), zero });
        try b.branch(try b.cmp(.cmp_eq, rc, zero), publish, failed);
        b.switchToBlock(publish);
        try b.sealBlock(publish);
        try b.atomicStore(.u64, status, try b.constU64(1));
        try b.jump(joined);
        b.switchToBlock(failed);
        try b.sealBlock(failed);
        try root.emitExit(&b, self.opts, abi.ssa_ret_type, try b.constU64(101));
        b.switchToBlock(joined);
        try b.sealBlock(joined);
        if (abi.has_sret and size != 0) {
            const src = try b.gep(tb, try b.constU64(result), 1);
            const copy = try b.externAddr(try self.out.module.internExternSym(self.gpa, "memcpy"));
            _ = try b.callIndirect(copy, .ptr, &.{ dst.?, src, try b.constU64(size) });
        }
        try b.ret(if (abi.ssa_ret_type == .void) null else try b.load64(tb, result));
        return appendRuntimeHelper(self.gpa, self.out, try b.finish(), @intCast(params.len), abi.ssa_ret_type);
    }
};

pub fn spawnThread(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const task = try self.lowerExpr(node);
    if (self.tctx.types.items(.tag)[task.ty] != .closure_ty) return error.UnsupportedConstruct;
    const closure_id = self.tctx.types.items(.a)[task.ty];
    const ret_ty = try self.inferClosureRetType(closure_id, &.{}, typeck.TY_ERROR);
    const handle = try self.tctx.internJoinHandle(self.gpa, self.ws, ret_ty);
    const b = &self.b;
    const zero = try b.constU64(0);
    const get = try b.globalAddr(runtime_helpers.ALLOC_TLS_GET_FN_OFF);
    const init = try b.createBlock();
    const ready = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load64(get, 0), zero), init, ready);
    b.switchToBlock(init);
    try b.sealBlock(init);
    const key_create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_key_create"));
    const key_rc = try b.callIndirect(key_create, .u64, &.{ try b.globalAddr(runtime_helpers.ALLOC_TLS_KEY_OFF), zero });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, key_rc, zero));
    const set = try b.globalAddr(runtime_helpers.ALLOC_TLS_SET_FN_OFF);
    try b.store64(set, try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_setspecific")), 0);
    try b.store64(get, try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_getspecific")), 0);
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);

    const boxed = try self.boxValue("Box", task, typeck.TY_ERROR, task.ty);
    const target = try root.ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, &.{}, ret_ty, .owned_environment);
    const env_ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true);
    var spec: root.MonoFnSpec = .{
        .kind = .fn_item,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_ERROR,
        .ret_ty = ret_ty,
        .param_len = 1,
    };
    spec.params[0] = .{ .name = .empty, .ty = env_ty, .is_self = true, .self_is_ref = true };
    const abi = try root.computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    const size: u64 = if (ret_ty == typeck.TY_VOID) 0 else self.tctx.layoutOf(ret_ty).size;
    const bytes = ThreadBlock.result + std.mem.alignForward(u64, size, 8);
    const tb = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(bytes)});
    try b.store64(tb, tb, 0);
    try b.store64(tb, zero, ThreadBlock.finished);
    try b.store64(tb, zero, ThreadBlock.joined_off);
    try b.store64(tb, boxed.val, ThreadBlock.environment);
    try b.store64(tb, try b.fnPtr(target), ThreadBlock.code);
    const worker = try ThreadBlock.worker(self, abi);
    const join = try ThreadBlock.join(self, abi, size);
    const create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_create"));
    const tid = try b.gep(tb, try b.constU64(ThreadBlock.thread), 1);
    // Darwin defaults to a 512 KiB secondary stack. Match Rust’s 2 MiB
    // worker stack so nested calls with large by-value arrays fit.
    const attr = try self.emitEntryAlloca(@sizeOf(std.c.pthread_attr_t), @alignOf(std.c.pthread_attr_t));
    const attr_init = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_attr_init"));
    const set_stack = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_attr_setstacksize"));
    const destroy = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_attr_destroy"));
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.callIndirect(attr_init, .u32, &.{attr}), zero));
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.callIndirect(set_stack, .u32, &.{ attr, try b.constU64(2 * 1024 * 1024) }), zero));
    const rc = try b.callIndirect(create, .u32, &.{ tid, attr, try b.fnPtr(worker), tb });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.callIndirect(destroy, .u32, &.{attr}), zero));
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    return .{ .kind = .dyn_obj, .ty = handle, .val = tb, .len = try b.fnPtr(join) };
}
