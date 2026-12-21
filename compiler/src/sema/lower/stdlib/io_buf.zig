const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const Val = root.Val;
const ensureMonoFn = root.ensureMonoFn;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const ensureValidateUtf8Fn = @import("runtime_fns.zig").ensureValidateUtf8Fn;
const byteBufferArg = @import("io.zig").byteBufferArg;
const interrupted_code = @import("io.zig").interrupted_code;
const invalid_data_code = @import("io.zig").invalid_data_code;

fn bufferedKind(self: *FnLowerer, inner: TypeId) !u64 {
    if (inner == typeck.TY_SLICE_U8) return 1;
    if (self.readableFd(inner)) return 2;
    if (self.tctx.types.items(.tag)[inner] == .ref_mut and self.readableFd(self.tctx.derefType(inner))) return 3;
    return error.UnsupportedConstruct;
}

pub fn newBufReader(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    const capacity = if (args.len == 2) (try self.lowerExprWithHint(args[0], typeck.TY_USIZE)).val else try self.b.constU64(8192);
    const inner = try self.lowerExpr(args[args.len - 1]);
    _ = try bufferedKind(self, inner.ty);
    const ty = try self.tctx.internBufReader(self.gpa, self.ws, inner.ty);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const zero = try self.b.constU64(0);
    try self.b.store64(slot, try self.b.call(try self.helper(.box_alloc), .ptr, &.{capacity}), 0);
    try self.b.store64(slot, zero, 8);
    try self.b.store64(slot, zero, 16);
    try self.b.store64(slot, capacity, 24);
    try self.emitStoreTyped(slot, 32, inner.ty, inner);
    try self.consumeLocal(args[args.len - 1], .move);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const ReadOp = enum { fill_buf, consume, read, read_until, read_line, read_to_end, read_to_string, read_exact };
pub const ReaderAdapterOp = enum { take, by_ref, limit, set_limit };

pub fn readLimited(self: *FnLowerer, adapter: ValueId, inner: TypeId, ptr: ValueId, buffer: Val) anyerror!Val {
    const left = try self.b.load64(adapter, 0);
    const zero = try self.b.constU64(0);
    const slot = try self.emitEntryAlloca(16, 8);
    const read_block = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.store64(slot, zero, 0);
    try self.b.store64(slot, zero, 8);
    try self.b.branch(try self.b.cmp(.cmp_eq, left, zero), done, read_block);
    self.b.switchToBlock(read_block);
    try self.b.sealBlock(read_block);
    var bounded = buffer;
    bounded.len = try self.b.select(.u64, try self.b.cmp(.cmp_ult, left, buffer.len), left, buffer.len);
    const result = try self.readFromPlace(ptr, inner, bounded);
    const expected = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa));
    if (result.kind != .agg_ptr or result.ty != expected) return error.UnsupportedConstruct;
    const tag = try self.b.load64(result.val, 0);
    const payload = try self.b.load64(result.val, 8);
    try self.b.store64(slot, tag, 0);
    try self.b.store64(slot, payload, 8);
    const consumed = try self.b.select(.u64, try self.b.cmp(.cmp_eq, tag, zero), payload, zero);
    try self.b.store64(adapter, try self.b.sub(left, consumed), 0);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result.ty, .val = slot };
}

pub fn fillSlice(self: *FnLowerer, dst: Val, elem: TypeId, value: Val) anyerror!void {
    const b = &self.b;
    const zero = try b.constU64(0);
    const nonempty = try b.createBlock();
    const empty = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, dst.len, zero), empty, nonempty);
    b.switchToBlock(empty);
    try b.sealBlock(empty);
    try self.dropValue(value);
    try b.jump(done);
    b.switchToBlock(nonempty);
    try b.sealBlock(nonempty);
    try self.fillRange(dst.val, elem, zero, dst.len, .{ .value = value }, null);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn ioOk(self: *FnLowerer, value: Val) !Val {
    return self.emitResultOk(value, try self.tctx.internResult(self.gpa, value.ty, try self.tctx.internIoError(self.gpa)));
}

pub fn readFromPlace(self: *FnLowerer, ptr: ValueId, inner: TypeId, bounded: Val) anyerror!Val {
    var source = ptr;
    var ty = inner;
    while (ty != typeck.TY_SLICE_U8 and !self.tctx.isFatDyn(ty) and self.tctx.derefType(ty) != ty) {
        source = try self.b.load64(source, 0);
        ty = self.tctx.derefType(ty);
    }
    if (self.tctx.io_repeat == ty) {
        try self.fillSlice(bounded, typeck.TY_U8, try self.emitLoadTyped(source, 0, typeck.TY_U8));
        return self.ioOk(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bounded.len });
    }
    return if (self.readableFd(ty))
        try self.fdReadBuffer(try self.b.load64(source, 0), bounded)
    else if (self.tctx.isFatDyn(ty))
        try self.emitDynCallPrepared(try self.emitLoadTyped(source, 0, ty), "read", &.{}, bounded)
    else blk: {
        var kind: u64 = 0;
        if (ty != typeck.TY_SLICE_U8) {
            const sym = try self.readOwner(ty);
            if (std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::Take")) {
                const field = self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct;
                break :blk try self.readLimited(source, field.ty, try self.b.gep(source, try self.b.constU64(field.offset), 1), bounded);
            }
            if (!std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufReader")) {
                const spec = try self.readSpec();
                const id = try self.readImpl(ty, sym, &spec);
                const recv = Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = source };
                break :blk try self.emitPreEvaluatedCall(id, recv, &.{bounded});
            }
            const field = self.tctx.lookupStructFieldByIndex(ty, 4) orelse return error.UnsupportedConstruct;
            kind = try bufferedKind(self, field.ty);
        }
        break :blk try self.bufRead(source, kind, .read, bounded.val, bounded.len);
    };
}

pub fn bufLinesNext(self: *FnLowerer, source: ValueId, kind: u64) !Val {
    const b = &self.b;
    const line = try self.newBuffer(try self.tctx.internString(self.gpa));
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const read = try self.bufRead(source, kind, .read_line, line.val, zero);
    const result = try self.tctx.internResult(self.gpa, line.ty, try self.tctx.internIoError(self.gpa));
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, result));
    const failed = try b.createBlock();
    const success = try b.createBlock();
    const inspect = try b.createBlock();
    const emit = try b.createBlock();
    const finish = try b.createBlock();
    const payload = try b.load64(read.val, 8);
    try b.branch(try b.load64(read.val, 0), failed, success);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(opt.val, one, 0);
    try b.store64(opt.val, one, 8);
    try b.store64(opt.val, payload, 16);
    try b.jump(finish);

    b.switchToBlock(success);
    try b.sealBlock(success);
    try b.branch(payload, inspect, finish); // Ok(0) leaves None.

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const data = try b.load64(line.val, 0);
    var len = payload; // read_line appended to an empty String.
    inline for ("\n\r") |suffix| {
        const last = try b.sub(len, one);
        const byte = try b.load8(try b.gep(data, last, 1), 0);
        const strip = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(suffix)), strip, emit);
        b.switchToBlock(strip);
        try b.sealBlock(strip);
        len = last;
        try b.store64(line.val, len, 8);
        if (suffix == '\n') {
            const check_cr = try b.createBlock();
            try b.branch(len, check_cr, emit);
            b.switchToBlock(check_cr);
            try b.sealBlock(check_cr);
        }
    }
    try b.jump(emit);
    b.switchToBlock(emit);
    try b.sealBlock(emit);
    try b.store64(opt.val, one, 0);
    try self.emitStoreTyped(opt.val, 16, line.ty, line);
    try b.jump(finish);

    b.switchToBlock(finish);
    try b.sealBlock(finish);
    return opt;
}

pub const ReadTarget = union(enum) { append: Val, writer: Val };

// Keep a single advancing reader place across short reads and retries.
pub fn transferBytes(self: *FnLowerer, reader: Val, target: ReadTarget) anyerror!Val {
    const b = &self.b;
    const indirect = reader.kind == .scalar and !self.tctx.isFatDyn(reader.ty) and self.tctx.derefType(reader.ty) != reader.ty;
    const ty = if (indirect) self.tctx.derefType(reader.ty) else reader.ty;
    const source = if (indirect) reader.val else (try self.referenceValue(reader, true)).val;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const spec = try self.readSpec();
    const chunk = Val{ .kind = .slice, .ty = spec.params[1].ty, .val = try self.emitEntryAlloca(8192, 8), .len = try b.constU64(8192) };
    // Read implementations may inspect the initialized input buffer.
    try self.fillSlice(chunk, typeck.TY_U8, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = zero });
    const result = try self.ioOk(.{ .kind = .scalar, .ty = if (target == .writer) typeck.TY_U64 else typeck.TY_USIZE, .val = zero });
    const start = if (target == .append) try b.load64(target.append.val, 8) else zero;
    const head = try b.createBlock();
    const failed = try b.createBlock();
    const inspect = try b.createBlock();
    const consume = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const step = try self.readFromPlace(source, ty, chunk);
    if (step.ty != spec.ret_ty) return error.UnsupportedConstruct;
    const n = try b.load64(step.val, 8);
    try b.branch(try b.load64(step.val, 0), failed, inspect);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    const report = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(interrupted_code)), head, report);
    b.switchToBlock(report);
    try b.sealBlock(report);
    try b.store64(result.val, one, 0);
    try b.store64(result.val, n, 8);
    try b.jump(done);

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const oversized = try b.cmp(.cmp_ult, chunk.len, n);
    const total = try b.load64(result.val, 8);
    try b.store64(result.val, oversized, 0);
    try b.store64(result.val, try b.select(.u64, oversized, try b.constU64(invalid_data_code), try b.add(total, n)), 8);
    try b.branch(try b.bitOr(oversized, try b.cmp(.cmp_eq, n, zero)), done, consume);

    b.switchToBlock(consume);
    try b.sealBlock(consume);
    const bytes = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = chunk.val, .len = n };
    switch (target) {
        .append => |dest| {
            try self.extendVec(dest, bytes);
            try b.jump(head);
        },
        .writer => |writer| {
            const written = try self.emitWriterAll(writer, bytes, .bytes);
            const write_err = try b.createBlock();
            try b.branch(try b.load64(written.val, 0), write_err, head);
            b.switchToBlock(write_err);
            try b.sealBlock(write_err);
            try b.store64(result.val, one, 0);
            try b.store64(result.val, try b.load64(written.val, 8), 8);
            try b.jump(done);
        },
    }
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    // A UTF-8 sequence may span reads. Roll back invalid additions even
    // on an I/O error, preserving the original error in that case.
    if (target == .append and self.tctx.types.items(.tag)[target.append.ty] == .string_ty) {
        const dest = target.append.val;
        const ptr = try b.gep(try b.load64(dest, 0), start, 1);
        const len = try b.sub(try b.load64(dest, 8), start);
        const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len });
        const rollback = try b.createBlock();
        const finish = try b.createBlock();
        try b.branch(valid, finish, rollback);
        b.switchToBlock(rollback);
        try b.sealBlock(rollback);
        try b.store64(dest, start, 8);
        const err = try b.select(.u64, try b.load64(result.val, 0), try b.load64(result.val, 8), try b.constU64(invalid_data_code));
        try b.store64(result.val, one, 0);
        try b.store64(result.val, err, 8);
        try b.jump(finish);
        b.switchToBlock(finish);
        try b.sealBlock(finish);
    }
    return result;
}

pub fn stringDestination(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const target = try self.tctx.internRef(self.gpa, try self.tctx.internString(self.gpa), true);
    const string = try self.lowerExprWithHint(node, target);
    if (string.ty != target) return error.UnsupportedConstruct;
    return string;
}

pub fn readString(self: *FnLowerer, reader: Val) anyerror!Val {
    const b = &self.b;
    const string = try self.newBuffer(try self.tctx.internString(self.gpa));
    const read = try self.readerMethodPrepared(reader, null, "read_to_string", &.{}, try self.referenceValue(string, true)) orelse return error.UnsupportedConstruct;
    const result = try self.ioOk(string);
    const failed = try b.createBlock();
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(read.val, 0), failed, done);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, try b.load64(read.val, 8), 8);
    const cap = try b.load64(string.val, 16);
    try b.branch(cap, release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(string.val, 0)});
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn readerMethod(self: *FnLowerer, recv: Val, place: ?LvalueAddr, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    return self.readerMethodPrepared(recv, place, name, args, null);
}

pub fn readerMethodPrepared(self: *FnLowerer, recv: Val, place: ?LvalueAddr, name: []const u8, args: []const NodeIndex, string_out: ?Val) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.io_repeat == ty and args.len == 1 and std.mem.eql(u8, name, "read"))
        return try self.readFromPlace((try self.loadThroughRefs(recv)).val, ty, try self.readDestination(args[0], false));
    const raw = recv.ty == typeck.TY_SLICE_U8 or self.tctx.derefType(recv.ty) == typeck.TY_SLICE_U8;
    const owner = if (self.tctx.structNameSym(ty)) |s| self.ws.interner.get(s) else "";
    const limited = std.mem.eql(u8, owner, "$std::io::Take");
    const string_read = std.mem.eql(u8, name, "read_to_string");
    if ((string_out != null or args.len == 1) and (string_read or std.mem.eql(u8, name, "read_to_end")) and
        !raw and !std.mem.eql(u8, owner, "$std::io::BufReader"))
    {
        if (!string_read and self.readableFd(ty)) return try self.lowerFdRead(recv, args[0], true);
        const dyn_ty = if (self.tctx.isFatDyn(recv.ty)) recv.ty else self.tctx.derefType(recv.ty);
        var method: ?FnId = null;
        if (!limited and !self.readableFd(ty) and self.tctx.io_repeat != ty and !self.tctx.isFatDyn(dyn_ty)) {
            const sym = self.readOwner(ty) catch return null;
            const read = self.ws.interner.lookup("read") orelse return null;
            if (self.lookupReceiverMethod(ty, sym, read) == null) return null;
            if (self.lookupReceiverMethod(ty, sym, try self.ws.interner.intern(self.gpa, name))) |item| {
                if (string_out == null) return null; // Ordinary method resolution handles overrides.
                method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
            }
        }
        const dest = if (string_out) |out| out else if (string_read)
            try self.stringDestination(args[0])
        else
            try self.readDestination(args[0], true);
        if (method) |id| {
            const receiver = if (recv.ty == ty) try self.referenceValue(recv, true) else recv;
            const result = try self.emitPreEvaluatedCall(id, receiver, &.{dest});
            if (result.ty != (try self.readSpec()).ret_ty) return error.UnsupportedConstruct;
            return result;
        }
        return try self.transferBytes(recv, .{ .append = .{ .kind = .agg_ptr, .ty = self.tctx.derefType(dest.ty), .val = dest.val } });
    }
    if (std.meta.stringToEnum(ReaderAdapterOp, name)) |op| {
        const dyn_read = if (self.tctx.dynTraitSym(recv.ty)) |s| blk: {
            const nm = self.ws.interner.get(s);
            break :blk std.mem.eql(u8, nm, "std::io::Read") or std.mem.eql(u8, nm, "Read");
        } else false;
        if (!raw and !limited and !dyn_read and !self.readableFd(ty) and !std.mem.eql(u8, owner, "$std::io::BufReader")) return null;
        switch (op) {
            .take => {
                if (args.len != 1) return null;
                const adapter = try self.tctx.internTake(self.gpa, self.ws, recv.ty);
                const field = self.tctx.lookupStructFieldByIndex(adapter, 1) orelse return error.UnsupportedConstruct;
                const storage = try self.emitEntryAlloca(self.tctx.layoutOf(adapter).size, 8);
                try self.emitStoreTyped(storage, field.offset, recv.ty, recv);
                try self.b.store64(storage, (try self.lowerExprWithHint(args[0], typeck.TY_U64)).val, 0);
                return .{ .kind = .agg_ptr, .ty = adapter, .val = storage };
            },
            .by_ref => {
                if (args.len != 0) return null;
                if (recv.kind == .scalar or dyn_read) return recv;
                const addr = if (place) |lv| lv.ptr else if (raw) blk: {
                    const tmp = try self.emitEntryAlloca(16, 8);
                    try self.emitStoreTyped(tmp, 0, recv.ty, recv);
                    break :blk tmp;
                } else recv.val;
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, recv.ty, true), .val = addr };
            },
            .limit => if (limited and args.len == 0) return try self.emitLoadTyped((try self.loadThroughRefs(recv)).val, 0, typeck.TY_U64),
            .set_limit => if (limited and args.len == 1) {
                try self.b.store64((try self.loadThroughRefs(recv)).val, (try self.lowerExprWithHint(args[0], typeck.TY_U64)).val, 0);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            },
        }
    }
    var source: ValueId = undefined;
    var kind: u64 = 0;
    if (!raw) {
        const sym = self.tctx.structNameSym(ty) orelse return null;
        if (!limited and !std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufReader")) return null;
        const field = self.tctx.lookupStructFieldByIndex(ty, if (limited) 1 else 4) orelse return error.UnsupportedConstruct;
        source = (try self.loadThroughRefs(recv)).val;
        if (args.len == 0) {
            if (std.mem.eql(u8, name, "into_inner")) return try self.emitLoadTyped(source, field.offset, field.ty);
            const mutable = std.mem.eql(u8, name, "get_mut");
            if (mutable or std.mem.eql(u8, name, "get_ref"))
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, field.ty, mutable), .val = try self.b.gep(source, try self.b.constU64(field.offset), 1) };
        }
        if (limited) {
            if (args.len != 1 or !std.mem.eql(u8, name, "read")) return null;
            return try self.readLimited(source, field.ty, try self.b.gep(source, try self.b.constU64(field.offset), 1), try self.readDestination(args[0], false));
        }
        kind = try bufferedKind(self, field.ty);
    }
    if (args.len == 0 and std.mem.eql(u8, name, "lines")) {
        // A by-value slice needs its own advancing cursor.
        if (raw) {
            source = recv.val;
            if (recv.kind != .scalar) {
                source = try self.emitEntryAlloca(16, 8);
                try self.emitStoreTyped(source, 0, recv.ty, recv);
            }
        }
        return try self.iteratorHandle(.{
            .source = recv,
            .builtin = .{ .buf_lines = .{ .ptr = source, .kind = kind } },
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
        });
    }
    const op = std.meta.stringToEnum(ReadOp, name) orelse return null;
    const arity: usize = switch (op) {
        .fill_buf => 0,
        .read_until => 2,
        .read, .read_exact, .consume, .read_line, .read_to_end, .read_to_string => 1,
    };
    if (string_out == null and args.len != arity) return error.UnsupportedConstruct;
    if (raw) {
        if (recv.kind == .scalar) {
            source = recv.val;
        } else if (place) |lv| {
            source = lv.ptr;
        } else {
            source = try self.emitEntryAlloca(16, 8);
            try self.emitStoreTyped(source, 0, recv.ty, recv);
        }
    }
    var dest = try self.b.constU64(0);
    var arg = dest;
    switch (op) {
        .fill_buf => {},
        .consume => arg = (try self.lowerExprWithHint(args[0], typeck.TY_USIZE)).val,
        .read, .read_exact => {
            if (op == .read_exact and !raw) return error.UnsupportedConstruct;
            const buf = try self.readDestination(args[0], false);
            dest = buf.val;
            arg = buf.len;
        },
        .read_until, .read_to_end => {
            if (op == .read_until) arg = (try self.lowerExprWithHint(args[0], typeck.TY_U8)).val;
            dest = (try self.readDestination(args[args.len - 1], true)).val;
        },
        .read_line, .read_to_string => dest = (string_out orelse try self.stringDestination(args[0])).val,
    }
    if (op == .read_exact) {
        // Slice readers exhaust the available prefix in one read, even on EOF.
        const read = try self.bufRead(source, kind, .read, dest, arg);
        const b = &self.b;
        const short = try b.cmp(.cmp_ne, try b.load64(read.val, 8), arg);
        try b.store64(read.val, try b.select(.u64, short, try b.constU64(1), try b.constU64(0)), 0);
        try b.store64(read.val, try b.constU64(invalid_data_code - 1), 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = read.val };
    }
    return try self.bufRead(source, kind, std.meta.stringToEnum(runtime_helpers.ReadOp, @tagName(op)) orelse return error.UnsupportedConstruct, dest, arg);
}

pub fn bufRead(self: *FnLowerer, source: ValueId, kind: u64, op: runtime_helpers.ReadOp, dest: ValueId, arg: ValueId) !Val {
    const slot = try self.emitEntryAlloca(24, 8);
    // The helper expects an inline descriptor. Keep the borrowed inner
    // intact for get_mut, into_inner, and drop, sharing only cursor updates.
    const reader = if (kind == 3) blk: {
        const view = try self.emitEntryAlloca(40, 8);
        try self.emitCopyBytes(view, source, 32);
        try self.b.store64(view, try self.b.load64(try self.b.load64(source, 32), 0), 32);
        break :blk view;
    } else source;
    _ = try self.b.call(try self.helper(.buf_read), .void, &.{ slot, reader, try self.b.constU64(if (kind == 3) 2 else kind), try self.b.constU64(@backingInt(op)), dest, arg });
    if (kind == 3) {
        try self.b.store64(source, try self.b.load64(reader, 8), 8);
        try self.b.store64(source, try self.b.load64(reader, 16), 16);
    }
    if (op == .consume) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const ok = if (op == .fill_buf) typeck.TY_SLICE_U8 else typeck.TY_USIZE;
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, ok, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn readDestination(self: *FnLowerer, buffer_node: NodeIndex, to_end: bool) anyerror!Val {
    if (to_end) {
        const vec_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
        const target = try self.tctx.internRef(self.gpa, vec_ty, true);
        const dest = try self.lowerExprWithHint(buffer_node, target);
        if (dest.ty != target) {
            const inner = self.tctx.derefType(dest.ty);
            if (self.tctx.types.items(.tag)[dest.ty] != .ref_mut or self.tctx.types.items(.tag)[inner] != .vec_ty or
                self.bufferElem(inner) != typeck.TY_ERROR or self.ast().nodes.items(.tag)[buffer_node] != .expr_unary)
                return error.UnsupportedConstruct;
            _ = try self.inferVecReceiver(self.ast().nodes.items(.lhs)[buffer_node], .{ .kind = .agg_ptr, .ty = inner, .val = dest.val }, typeck.TY_U8);
        }
        return dest;
    }
    return byteBufferArg(self, buffer_node, true);
}
