const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const ensureValidateUtf8Fn = @import("runtime_fns.zig").ensureValidateUtf8Fn;

pub fn commandOutput(self: *FnLowerer, cmd: Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const spawned = try self.spawnCommand(cmd, .capture);
    const output_ty = try self.tctx.internHost(self.gpa, self.ws, .Output);
    const result_ty = try self.tctx.internResult(self.gpa, output_ty, try self.tctx.internIoError(self.gpa));
    const result = try self.emitEntryAlloca(self.tctx.layoutOf(result_ty).size, 8);
    const failed = try b.createBlock();
    const capture = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(spawned.val, 0), failed, capture);
    try enter(b, failed);
    try self.emitCopyBytes(result, spawned.val, 16);
    try b.jump(done);
    try enter(b, capture);
    const child = try b.gep(spawned.val, try b.constU64(8), 1);
    const output = try b.gep(result, try b.constU64(8), 1);
    inline for (1..7) |i| try b.store64(output, zero, i * 8);
    // A child waiting for input needs EOF before either pipe can drain.
    const close = try b.createBlock();
    const drain = try b.createBlock();
    try b.branch(try b.load64(child, 8), close, drain);
    try enter(b, close);
    _ = try b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try b.load64(child, 16)});
    try b.store64(child, zero, 8);
    try b.jump(drain);
    try enter(b, drain);
    const errno = try b.call(try self.helper(.capture), .u64, &.{ child, output });
    const status = try self.waitChild(.{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Child), .val = child });
    const read_failed = try b.cmp(.cmp_ne, errno, zero);
    const failed_tag = try b.select(.u64, read_failed, one, try b.load64(status.val, 0));
    try b.store64(result, failed_tag, 0);
    try b.store64(output, try b.select(.u64, read_failed, errno, try b.load64(status.val, 8)), 0);
    // On Err the two Vecs are no longer reachable through the result.
    const discard = try b.createBlock();
    try b.branch(failed_tag, discard, done);
    try enter(b, discard);
    inline for (.{ 8, 32 }) |off| {
        const cap = try b.load64(output, off + 16);
        const release = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(cap, release, next);
        try enter(b, release);
        _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(output, off)});
        try b.jump(next);
        try enter(b, next);
    }
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = result };
}

pub fn envDir(self: *FnLowerer, dir: enum { home, temp }) !Val {
    const b = &self.b;
    const key = try self.literalBytes(if (dir == .home) "HOME" else "TMPDIR", typeck.TY_SLICE_U8);
    const path = try self.newBuffer(try self.pathBufType());
    // A missing key leaves the zero-initialized buffer empty.
    _ = try b.call(try self.helper(.env_var), .u64, &.{ path.val, key.val, key.len });
    const nonempty = try b.cmp(.cmp_ne, try b.load64(path.val, 8), try b.constU64(0));
    if (dir == .home) return self.emitTaggedOption(path, path.ty, nonempty);

    const fallback = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(nonempty, done, fallback);
    try enter(b, fallback);
    try self.extendBuffer(path, try self.literalBytes("/tmp", typeck.TY_SLICE_U8), .clone);
    try b.jump(done);
    try enter(b, done);
    return path;
}

pub fn envVar(self: *FnLowerer, key: Val, os: bool) !Val {
    const b = &self.b;
    const os_ty = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
    const buf = try self.newBuffer(os_ty);
    const present = try b.call(try self.helper(.env_var), .u64, &.{ buf.val, key.val, key.len });
    if (os) {
        const opt = try self.emitOptionSome(buf, typeck.TY_ERROR);
        try b.store64(opt.val, present, 0);
        return opt;
    }
    const string = try self.tctx.internString(self.gpa);
    const ty = try self.tctx.internResult(self.gpa, string, try self.tctx.internVarError(self.gpa, self.ws));
    // Begin with Err(NotPresent). Transfer ownership exactly once.
    const slot = try self.emitEnumSlot(ty, 1);
    const validate = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(present, validate, done);
    try enter(b, validate);
    const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ try b.load64(buf.val, 0), try b.load64(buf.val, 8) });
    const ok = try b.createBlock();
    const invalid = try b.createBlock();
    try b.branch(valid, ok, invalid);
    try enter(b, ok);
    try b.store64(slot, try b.constU64(0), 0);
    try self.emitStoreTyped(slot, 8, os_ty, buf);
    try b.jump(done);
    try enter(b, invalid);
    try b.store64(slot, try b.constU64(1), 8); // NotUnicode(OsString)
    try self.emitStoreTyped(slot, 16, os_ty, buf);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn dropCommand(self: *FnLowerer, ptr: ValueId) !void {
    const b = &self.b;
    inline for (.{ 24, 32, 40 }) |off| try runtime_helpers.closeOwned(b, ptr, off);
    const argv = try b.load64(ptr, 0);
    const len = try b.load64(ptr, 8);
    try disposeEnvironment(self, try b.add(try b.load64(argv, 0), try b.load64(argv, 8)));
    const stride = try b.constU64(24);
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    try enter(b, body);
    const arg = try b.gep(argv, try b.mul(i, stride), 1);
    _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(arg, 0)});
    try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, done);
    _ = try b.call(try self.helper(.box_free), .void, &.{argv});
}

pub fn commandFd(self: *FnLowerer, stream: Val) !ValueId {
    for ([_]resolve.HostType{ .Stdio, .File, .ChildStdin, .ChildStdout, .ChildStderr }) |name| {
        if (self.tctx.hostType(name)) |ty| {
            if (stream.ty == ty) return self.b.load64(stream.val, 0);
        }
    }
    return error.UnsupportedConstruct;
}

// The program allocation owns the optional directory after its terminating
// NUL. Its trailer stores the directory byte count including its terminator,
// or zero when unset, then the environment pointer and directory bytes.
// This keeps argv, Debug and Command moves unchanged.
pub fn commandProgram(self: *FnLowerer, cmd: Val, program: Val) !void {
    try self.commandArg(cmd, program);
    const b = &self.b;
    const arg = Val{ .kind = .agg_ptr, .val = try b.load64(cmd.val, 0), .ty = try self.tctx.internString(self.gpa) };
    _ = try self.reserveVec(arg, typeck.TY_U8, try b.constU64(17));
    const end = try b.add(try b.load64(arg.val, 0), try b.load64(arg.val, 8));
    try b.store8(end, try b.constU64(0), 0);
    try b.store64(end, try b.constU64(0), 1);
    try b.store64(end, try b.constU64(0), 9);
}

pub fn commandArg(self: *FnLowerer, cmd: Val, arg: Val) !void {
    const string = try self.tctx.internString(self.gpa);
    const owned = try self.copyBuffer(string, try self.loadThroughRefs(arg));
    // Keep the terminator outside the Rust byte length for exec and Debug.
    const len = try self.b.load64(owned.val, 8);
    try self.pushVec(owned, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(0) });
    try self.b.store64(owned.val, len, 8);
    try self.pushVec(.{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, string), .val = cmd.val }, owned);
}

pub fn spawnCommand(self: *FnLowerer, cmd: Val, comptime defaults: enum { inherit, capture }) !Val {
    const b = &self.b;
    const child_ty = try self.tctx.internHost(self.gpa, self.ws, .Child);
    const ty = try self.tctx.internResult(self.gpa, child_ty, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const child = try b.gep(slot, try b.constU64(8), 1);
    const copy = try self.emitEntryAlloca(72, 8);
    try self.emitCopyBytes(copy, cmd.val, 24);
    const program = try b.load64(cmd.val, 0);
    const end = try b.add(try b.load64(program, 0), try b.load64(program, 8));
    const count = try b.load64(end, 1);
    try b.store64(copy, try b.load64(end, 9), 64);
    const zero = try b.constU64(0);
    const unset = try b.cmp(.cmp_eq, count, zero);
    try b.store64(copy, try b.select(.u64, unset, zero, try b.add(end, try b.constU64(17))), 48);
    try b.store64(copy, try b.select(.u64, unset, zero, try b.sub(count, try b.constU64(1))), 56);
    inline for (.{ 24, 32, 40 }) |off| {
        const config = try b.load64(cmd.val, off);
        const unspecified = try b.cmp(.cmp_eq, config, try b.constU64(std.math.maxInt(u64) - 3));
        // Only replace unspecified streams for this invocation. Output
        // defaults to null stdin and piped stdout/stderr.
        const stream = switch (defaults) {
            .inherit => std.math.maxInt(u64),
            .capture => std.math.maxInt(u64) - @as(u64, if (off == 24) 2 else 1),
        };
        try b.store64(copy, try b.select(.u64, unspecified, try b.constU64(stream), config), off);
    }
    try b.store64(child, try b.constU64(0), 0);
    const errno = try b.call(try self.helper(.spawn_process), .u64, &.{ copy, child });
    const failed = try b.cmp(.cmp_ne, errno, try b.constU64(0));
    try b.store64(slot, failed, 0);
    try b.store64(child, try b.select(.u64, failed, errno, try b.load64(child, 0)), 0);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

pub fn waitChild(self: *FnLowerer, child: Val) !Val {
    const b = &self.b;
    const status_ty = try self.tctx.internHost(self.gpa, self.ws, .ExitStatus);
    const ty = try self.tctx.internResult(self.gpa, status_ty, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(16, 8);
    const status = try b.call(try self.helper(.wait_process), .u64, &.{child.val});
    const zero = try b.constU64(0);
    const failed = try b.cmp(.cmp_lt, status, zero);
    try b.store64(slot, failed, 0);
    try b.store64(slot, try b.select(.u64, failed, try b.sub(zero, status), status), 8);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

pub fn commandStatus(self: *FnLowerer, cmd: Val) !Val {
    const spawned = try self.spawnCommand(cmd, .inherit);
    const b = &self.b;
    const wait_block = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(spawned.val, 0), done, wait_block);
    try enter(b, wait_block);
    const child = try self.emitLoadTyped(spawned.val, 8, self.tctx.types.items(.a)[spawned.ty]);
    const status = try self.waitChild(child);
    inline for (.{ 24, 40 }) |offset| {
        const close = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.load64(child.val, offset), close, next);
        try enter(b, close);
        _ = try b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try b.load64(child.val, offset + 8)});
        try b.jump(next);
        try enter(b, next);
    }
    try self.emitCopyBytes(spawned.val, status.val, 16);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .val = spawned.val, .ty = status.ty };
}

fn tryWaitChild(self: *FnLowerer, child: ValueId) !Val {
    const b = &self.b;
    const status_ty = try self.tctx.internHost(self.gpa, self.ws, .ExitStatus);
    const opt = try self.tctx.internOption(self.gpa, status_ty);
    const ty = try self.tctx.internResult(self.gpa, opt, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const status = try self.emitEntryAlloca(4, 4);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const poll = try b.createBlock();
    const check = try b.createBlock();
    const cache = try b.createBlock();
    const ready = try b.createBlock();
    const done = try b.createBlock();
    try b.store64(slot, zero, 0);
    try b.branch(try b.load64(child, 56), ready, poll);

    // WNOHANG leaves stdin open and only initializes status on a positive return.
    b.switchToBlock(poll);
    const rc = try b.syscall(7, &.{ try b.load64(child, 0), status, one, zero });
    try b.branch(try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(4))), poll, check);
    try b.sealBlock(poll);
    try enter(b, check);
    // For rc <= 0 the payload is either errno or the zero tag of None.
    try b.store64(slot, try b.cmp(.cmp_lt, rc, zero), 0);
    try b.store64(slot, try b.sub(zero, rc), 8);
    try b.store64(slot, zero, 16);
    try b.branch(try b.cmp(.cmp_lt, zero, rc), cache, done);
    try enter(b, cache);
    try b.store64(child, try b.load32(status, 0), 64);
    try b.store64(child, one, 56);
    try b.jump(ready);
    try enter(b, ready);
    try b.store64(slot, one, 8);
    try b.store64(slot, try b.load64(child, 64), 16);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

// The program trailer owns EnvOps { cleared, Vec<EnvOp> }. Each operation
// owns its byte slices independently of the arguments' lifetimes.
fn disposeEnvironment(self: *FnLowerer, end: ValueId) !void {
    const b = &self.b;
    const ops = try b.load64(end, 9);
    const zero = try b.constU64(0);
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, ops, zero), release, done);
    try enter(b, release);
    const data = try b.load64(ops, 8);
    const len = try b.load64(ops, 16);
    const index = self.allocVarId();
    try b.writeVar(index, release, zero);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const finish = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, finish);
    try enter(b, body);
    const op = try b.gep(data, try b.mul(i, try b.constU64(40)), 1);
    const free = try self.helper(.box_free);
    inline for (.{ 8, 24 }) |off| _ = try b.call(free, .void, &.{try b.load64(op, off)});
    try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, finish);
    _ = try b.call(free, .void, &.{data});
    _ = try b.call(free, .void, &.{ops});
    try b.store64(end, zero, 9);
    try b.jump(done);
    try enter(b, done);
}

fn commandEnvironment(self: *FnLowerer, cmd: Val, clear: bool) !ValueId {
    const b = &self.b;
    const program = try b.load64(cmd.val, 0);
    const end = try b.add(try b.load64(program, 0), try b.load64(program, 8));
    if (clear) try disposeEnvironment(self, end);
    const init = try b.createBlock();
    const done = try b.createBlock();
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(end, 9), zero), init, done);
    try enter(b, init);
    const ops = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(32)});
    try b.store64(ops, try b.constU64(@intFromBool(clear)), 0);
    inline for (.{ 8, 16, 24 }) |off| try b.store64(ops, zero, off);
    try b.store64(end, ops, 9);
    try b.jump(done);
    try enter(b, done);
    return b.load64(end, 9);
}

fn appendEnvironment(self: *FnLowerer, ops: ValueId, key: Val, value: ?Val) !void {
    const b = &self.b;
    const one = try b.constU64(1);
    const stride = try b.constU64(40);
    _ = try b.call(try self.helper(.vec_reserve_elem), .void, &.{ try b.gep(ops, try b.constU64(8), 1), stride, one });
    const len = try b.load64(ops, 16);
    const op = try b.gep(try b.load64(ops, 8), try b.mul(len, stride), 1);
    try b.store64(op, try b.constU64(@intFromBool(value == null)), 0);
    inline for (.{ @as(?Val, key), value }, .{ 8, 24 }) |input, off| {
        if (input) |arg| {
            const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(arg));
            const copy = try b.call(try self.helper(.box_alloc), .ptr, &.{bytes.len});
            try self.moveBytes(copy, bytes.val, bytes.len, null);
            try b.store64(op, copy, off);
            try b.store64(op, bytes.len, off + 8);
        } else {
            try b.store64(op, try b.constU64(0), off);
            try b.store64(op, try b.constU64(0), off + 8);
        }
    }
    try b.store64(ops, try b.add(len, one), 16);
}

fn commandEnvs(self: *FnLowerer, ops: ValueId, input: Val) anyerror!void {
    const b = &self.b;
    const pairs = try self.consumeIterator(try self.forIterator(input), .collect, typeck.TY_ERROR);
    const elem = self.bufferElem(pairs.ty);
    const data = try b.load64(pairs.val, 0);
    const len = try b.load64(pairs.val, 8);
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    try enter(b, body);
    const addr = try b.gep(data, try b.mul(i, try b.constU64(self.tctx.layoutOf(elem).size)), 1);
    const pair = try self.loadThroughRefs(try self.emitLoadTyped(addr, 0, elem));
    const k = self.tupleField(pair.ty, 0) orelse return error.UnsupportedConstruct;
    const v = self.tupleField(pair.ty, 1) orelse return error.UnsupportedConstruct;
    try appendEnvironment(self, ops, try self.emitLoadTyped(pair.val, k.offset, k.ty), try self.emitLoadTyped(pair.val, v.offset, v.ty));
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, done);
    _ = try b.call(try self.helper(.box_free), .void, &.{data});
}

pub fn processMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const eql = std.mem.eql;
    const b = &self.b;
    if (self.tctx.hostType(.Child) == self.tctx.derefAll(recv.ty)) {
        if (args.len != 0) return null;
        const child = try self.loadThroughRefs(recv);
        if (eql(u8, name, "wait")) return try self.waitChild(child);
        if (eql(u8, name, "try_wait")) return try tryWaitChild(self, child.val);
        if (eql(u8, name, "id")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try b.load32(child.val, 0) };
        if (eql(u8, name, "kill")) {
            // A reaped pid may have been reused by another process.
            const signal = try b.createBlock();
            const done = try b.createBlock();
            const rc = self.allocVarId();
            try b.writeVar(rc, b.current_block, try b.constU64(0));
            try b.branch(try b.load64(child.val, 56), done, signal);
            try enter(b, signal);
            try b.writeVar(rc, signal, try b.syscall(37, &.{ try b.load64(child.val, 0), try b.constU64(9) }));
            try b.jump(done);
            try enter(b, done);
            const ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
            return try self.fdSyscallResult(ty, try b.readVar(rc, done));
        }
        return null;
    }
    if (recv.ty == (self.tctx.hostType(.ExitStatus) orelse typeck.TY_ERROR)) {
        if (args.len != 0) return null;
        const raw = try b.load64(recv.val, 0);
        const zero = try b.constU64(0);
        if (eql(u8, name, "success")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, raw, zero) };
        if (eql(u8, name, "code")) {
            const code = try b.bitAnd(try b.lsr(raw, try b.constU64(8)), try b.constU64(255));
            const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_I32, .val = code }, typeck.TY_ERROR);
            try b.store64(opt.val, try b.cmp(.cmp_eq, try b.bitAnd(raw, try b.constU64(127)), zero), 0);
            return opt;
        }
        return null;
    }
    if (args.len == 0) {
        if (eql(u8, name, "get_args")) {
            // Command stores the program at argv[0] followed by owned Strings.
            const string = try self.tctx.internString(self.gpa);
            const view = Val{
                .kind = .slice,
                .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, string), false),
                .val = try b.add(try b.load64(recv.val, 0), try b.constU64(24)),
                .len = try b.sub(try b.load64(recv.val, 8), try b.constU64(1)),
            };
            return try self.iteratorHandle((try self.iteratorSource(view, true)) orelse return error.UnsupportedConstruct);
        }
        if (eql(u8, name, "spawn")) return try self.spawnCommand(recv, .inherit);
        if (eql(u8, name, "status")) return try self.commandStatus(recv);
        if (eql(u8, name, "output")) return try self.commandOutput(recv);
    }
    if (args.len == 0 and eql(u8, name, "env_clear")) {
        _ = try commandEnvironment(self, recv, true);
    } else if (args.len == 2 and eql(u8, name, "env")) {
        const key = try self.lowerExpr(args[0]);
        const value = try self.lowerExpr(args[1]);
        try appendEnvironment(self, try commandEnvironment(self, recv, false), key, value);
    } else if (args.len != 1) {
        return null;
    } else if (eql(u8, name, "env_remove")) {
        const key = try self.lowerExpr(args[0]);
        try appendEnvironment(self, try commandEnvironment(self, recv, false), key, null);
    } else if (eql(u8, name, "envs")) {
        const input = try self.lowerExpr(args[0]);
        try commandEnvs(self, try commandEnvironment(self, recv, false), input);
    } else if (eql(u8, name, "current_dir")) {
        const path = try self.coerceToByteSlice(try self.loadThroughRefs(try self.lowerExpr(args[0])));
        const arg = Val{ .kind = .agg_ptr, .val = try b.load64(recv.val, 0), .ty = try self.tctx.internString(self.gpa) };
        const len = try b.load64(arg.val, 8);
        try b.store64(arg.val, try b.add(len, try b.constU64(17)), 8);
        try self.extendVec(arg, path);
        try self.pushVec(arg, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try b.constU64(0) });
        try b.store64(arg.val, len, 8);
        try b.store64(try b.add(try b.load64(arg.val, 0), len), try b.add(path.len, try b.constU64(1)), 1);
    } else if (eql(u8, name, "arg")) {
        try self.commandArg(recv, try self.lowerExpr(args[0]));
    } else if (eql(u8, name, "args")) {
        const input = try self.lowerExpr(args[0]);
        const spec = self.iterators.get(input.val) orelse (try self.iteratorSource(input, false)) orelse return error.UnsupportedConstruct;
        _ = try self.consumeIterator(spec, .{ .command_args = recv }, typeck.TY_ERROR);
    } else {
        const off: u32 = if (eql(u8, name, "stdin")) 24 else if (eql(u8, name, "stdout")) 32 else if (eql(u8, name, "stderr")) 40 else return null;
        const replacement = try self.commandFd(try self.lowerExpr(args[0]));
        try runtime_helpers.closeOwned(b, recv.val, off);
        try b.store64(recv.val, replacement, off);
    }
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, recv.ty, true), .val = recv.val };
}

// Unix path lists are raw bytes. A leading empty component still needs
// a separator before the next component, so track presence independently.
pub fn joinPaths(self: *FnLowerer, input: Val) anyerror!Val {
    const b = &self.b;
    const spec = try self.forIterator(input);
    const os = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
    const failure = try self.tctx.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "JoinPathsError"), &.{}, &.{});
    const ty = try self.tctx.internResult(self.gpa, os, failure);
    const result = try self.emitEnumSlot(ty, 1);
    const buf = try self.newBuffer(os);
    const seen = try self.iteratorCounter();
    const head = try b.createBlock();
    const check = try b.createBlock();
    const valid = try b.createBlock();
    const separator = try b.createBlock();
    const append = try b.createBlock();
    const failed = try b.createBlock();
    const success = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const next = try self.consumeIterator(spec, .next, typeck.TY_ERROR);
    try b.branch(try b.load64(next.val, 0), check, success);
    try enter(b, check);
    const item = try self.emitLoadTyped(next.val, 8, self.tctx.types.items(.a)[next.ty]);
    const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(item));
    const colon = try b.memchr(bytes.val, try b.constU64(':'), bytes.len);
    try b.branch(try b.cmp(.cmp_ult, colon, bytes.len), failed, valid);
    try enter(b, valid);
    try b.branch(try b.readVar(seen, valid), separator, append);
    try enter(b, separator);
    try self.extendBuffer(buf, try self.literalBytes(":", typeck.TY_SLICE_U8), .clone);
    try b.jump(append);
    try enter(b, append);
    try self.extendBuffer(buf, bytes, .clone);
    try self.dropValue(item);
    try b.writeVar(seen, b.current_block, try b.constU64(1));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, failed);
    try self.dropValue(item);
    try self.dropValue(buf);
    try b.jump(done);
    try enter(b, success);
    try b.store64(result, try b.constU64(0), 0);
    try self.emitStoreTyped(result, 8, os, buf);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = result };
}
