const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const ensureMonoFn = root.ensureMonoFn;
const FnLowerer = root.FnLowerer;
const ensureValidateUtf8Fn = @import("runtime_fns.zig").ensureValidateUtf8Fn;

pub fn ioObject(self: *FnLowerer, cached: *?TypeId, name: []const u8, fields: []const []const u8, values: []const ValueId) !Val {
    if (cached.* == null) {
        var names: [3]SymId = undefined;
        const types: [3]TypeId = @splat(typeck.TY_U64);
        for (fields, 0..) |field, i| names[i] = try self.ws.interner.intern(self.gpa, field);
        const sym = try self.ws.interner.intern(self.gpa, name);
        cached.* = try self.tctx.createAnonStruct(self.gpa, sym, names[0..fields.len], types[0..fields.len]);
    }
    const slot = try self.emitEntryAlloca(@intCast(values.len * 8), 8);
    for (values, 0..) |value, i| try self.b.store64(slot, value, @intCast(i * 8));
    return .{ .kind = .agg_ptr, .ty = cached.*.?, .val = slot };
}

pub fn bytePosition(self: *FnLowerer, bytes: Val, needle: ValueId, reverse: bool) !Val {
    const index = if (reverse)
        try self.b.call(try self.helper(.memrchr), .u64, &.{ bytes.val, needle, bytes.len })
    else
        try self.b.memchr(bytes.val, needle, bytes.len);
    const found = try self.b.cmp(.cmp_ne, index, try self.b.constU64(std.math.maxInt(u64)));
    const slot = try self.emitEntryAlloca(16, 8);
    try self.b.store64(slot, found, 0);
    try self.b.store64(slot, index, 8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
}

pub const ByteScan = enum {
    memchr,
    memchr_iter,
    memchr2,
    memchr3,
    memrchr,
    memrchr2,
    memrchr3,
    likely,
    unlikely,
    fast_utf8_valid_up_to,
    ascii_valid_impl,
    ascii_to_ascii_impl,
    ascii_to_basic_latin_impl,
    basic_latin_to_ascii_impl,

    pub fn arity(op: ByteScan) usize {
        return switch (op) {
            .likely, .unlikely, .fast_utf8_valid_up_to, .ascii_valid_impl => 1,
            .memchr2, .memrchr2 => 3,
            .memchr3, .memrchr3 => 4,
            .memchr, .memchr_iter, .memrchr, .ascii_to_ascii_impl, .ascii_to_basic_latin_impl, .basic_latin_to_ascii_impl => 2,
        };
    }
};

pub fn scanBytes(self: *FnLowerer, op: ByteScan, src: Val, dst: ?Val, needles: []const ValueId) !Val {
    const b = &self.b;
    const ascii = needles.len == 0;
    const reverse = op == .memrchr2 or op == .memrchr3;
    const unit = if (op == .basic_latin_to_ascii_impl) typeck.TY_U16 else typeck.TY_U8;
    const payload = if (ascii) try self.tctx.internTuple(self.gpa, &.{ unit, typeck.TY_USIZE }) else typeck.TY_USIZE;
    const ty = try self.tctx.internOption(self.gpa, payload);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const one = try b.constU64(1);
    try b.store64(slot, try b.constU64(0), 0);
    const limit = if (dst) |out| try b.select(.u64, try b.cmp(.cmp_ult, out.len, src.len), out.len, src.len) else src.len;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const check = try b.createBlock();
    const advance = try b.createBlock();
    const hit = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const step = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, step, limit), check, done);
    try enter(b, check);
    const i = if (reverse) try b.sub(try b.sub(limit, one), step) else step;
    const value = try self.emitLoadTyped(try b.gep(src.val, i, self.tctx.layoutOf(unit).size), 0, unit);
    const found = if (ascii) try b.cmp(.cmp_ult, try b.constU64(127), value.val) else blk: {
        var any = try b.cmp(.cmp_eq, value.val, needles[0]);
        for (needles[1..]) |n| any = try b.bitOr(any, try b.cmp(.cmp_eq, value.val, n));
        break :blk any;
    };
    try b.branch(found, hit, advance);
    try enter(b, advance);
    if (dst) |out| {
        const target = if (op == .ascii_to_basic_latin_impl) typeck.TY_U16 else typeck.TY_U8;
        try self.emitStoreTyped(try b.gep(out.val, i, self.tctx.layoutOf(target).size), 0, target, value);
    }
    try b.writeVar(cursor, advance, try b.add(step, one));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, hit);
    try b.store64(slot, one, 0);
    if (ascii) try self.emitStoreTyped(slot, 8, unit, value);
    try b.store64(slot, i, if (ascii) 16 else 8);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const standard_streams = [_]struct { name: []const u8, handle: resolve.HostType, guard: resolve.HostType, fd: u64 }{
    .{ .name = "stdin", .handle = .Stdin, .guard = .StdinLock, .fd = 0 },
    .{ .name = "stdout", .handle = .Stdout, .guard = .StdoutLock, .fd = 1 },
    .{ .name = "stderr", .handle = .Stderr, .guard = .StderrLock, .fd = 2 },
};

pub fn outputStream(self: *FnLowerer, ty: TypeId) bool {
    inline for (standard_streams) |stream| {
        if (stream.handle != .Stdin and (self.tctx.hostType(stream.handle) == ty or self.tctx.hostType(stream.guard) == ty)) return true;
    }
    return false;
}

pub fn lockStream(self: *FnLowerer, receiver: Val, guard: resolve.HostType) !Val {
    const stream = try self.loadThroughRefs(receiver);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, guard), .val = stream.val };
}

pub fn readableFd(self: *FnLowerer, ty: TypeId) bool {
    inline for ([_]resolve.HostType{ .Stdin, .StdinLock, .File, .ChildStdout, .ChildStderr }) |name| {
        if (self.tctx.hostType(name) == ty) return true;
    }
    return false;
}

pub fn bufWriterInner(self: *FnLowerer, ty: TypeId) ?TypeId {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .struct_ty) return null;
    const sym = self.tctx.structNameSym(ty) orelse return null;
    if (!std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufWriter")) return null;
    return (self.tctx.lookupStructFieldByIndex(ty, 3) orelse return null).ty;
}

pub const WriterOp = enum { write, write_all, write_fmt, flush, by_ref, get_ref, get_mut, into_inner };

// A null input drains pending bytes. Oversized writes bypass an empty buffer.
pub fn bufferedWrite(self: *FnLowerer, wrapper: Val, inner: TypeId, input: ?Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const result = try self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    const ptr = try b.load64(wrapper.val, 0);
    const len = try b.load64(wrapper.val, 8);
    const capacity = try b.load64(wrapper.val, 16);
    const writer = try self.emitLoadTyped(wrapper.val, 24, inner);
    const drain = try b.createBlock();
    const drained = try b.createBlock();
    const done = try b.createBlock();
    const append = if (input != null) try b.createBlock() else done;
    if (input) |data| {
        const check = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, data.len, try b.sub(capacity, len)), append, check);
        try enter(b, check);
    }
    try b.branch(try b.cmp(.cmp_eq, len, zero), drained, drain);
    try enter(b, drain);
    const pending = try self.emitWriterAll(writer, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len }, .bytes);
    try self.emitCopyBytes(result.val, pending.val, 16);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(result.val, 0), zero), drained, done);
    try enter(b, drained);
    try b.store64(wrapper.val, zero, 8);
    if (input) |data| {
        const direct = try b.createBlock();
        const exact = try b.cmp(.cmp_eq, data.len, try b.sub(capacity, len));
        const fits = try b.cmp(.cmp_ult, data.len, capacity);
        try b.branch(try b.bitAnd(fits, try b.cmp(.cmp_eq, exact, zero)), append, direct);
        try enter(b, direct);
        const written = try self.emitWriterAll(writer, data, .bytes);
        try self.emitCopyBytes(result.val, written.val, 16);
        try b.jump(done);
        try enter(b, append);
        const pos = try b.load64(wrapper.val, 8);
        try self.moveBytes(try b.gep(ptr, pos, 1), data.val, data.len, null);
        try b.store64(wrapper.val, try b.add(pos, data.len), 8);
    }
    try b.jump(done);
    try enter(b, done);
    return result;
}

pub fn fdWriter(self: *FnLowerer, ty: TypeId) bool {
    return self.outputStream(ty) or self.tctx.hostType(.File) == ty or self.tctx.hostType(.ChildStdin) == ty;
}

// A zero-repeat local can acquire its byte constraint after allocation.
// Only its first use can refine it: every byte is still zero, the slot
// already covers N bytes and no earlier code can depend on its stride.
fn refineZeroBuffer(self: *FnLowerer, node: NodeIndex, view: Val) !bool {
    if (self.macro_ast != null) return false;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const main = a.nodes.items(.main_tok);
    if (tags[node] != .expr_unary or rhs[node] != 1 or self.lexed().tokens.items(.tag)[main[node]] != .amp) return false;
    const sym = try self.localPathSym(lhs[node]);
    if (sym == .empty) return false;
    const index = self.localIndex(sym) orelse return false;
    const local = &self.locals.items[index];
    if (local.kind != .agg_slot or local.slot_a != view.val or self.tctx.types.items(.tag)[local.ty] != .array or
        self.bufferElem(local.ty) != typeck.TY_U64) return false;
    const body = if (self.closure_body != parser.null_node) self.closure_body else blk: {
        if (self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return false;
        const kind = self.res.items.items(.kind)[self.item_id];
        if (kind != .fn_def and kind != .method_def) return false;
        break :blk a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    };
    if (body == parser.null_node or tags[body] != .expr_block) return false;
    // Statements inside loops also precede their uses in parser allocation
    // order. Stop at the function boundary, and reject out-of-scope shadows.
    var stmt = node;
    while (stmt > 0) {
        stmt -= 1;
        if (tags[stmt] == .stmt_let and main[stmt] < main[body]) break;
        if (tags[stmt] != .stmt_let or main[stmt] >= main[node]) continue;
        const info = a.letInfo(stmt);
        if (info.ty != parser.null_node or info.init_expr == parser.null_node or tags[info.init_expr] != .expr_array_repeat or
            tags[info.pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(main[info.pat]), self.ws.interner.get(sym))) continue;
        const value = lhs[info.init_expr];
        if (tags[value] != .expr_literal or !std.mem.eql(u8, self.tokSlice(main[value]), "0")) continue;
        // Conservatively reject even a shadow or a macro argument of the same name.
        var depth: usize = 0;
        for (main[info.pat] + 1..main[node]) |tok| {
            const tag = self.lexed().tokens.items(.tag)[tok];
            if (tag == .l_brace) depth += 1;
            if (tag == .r_brace) {
                if (depth == 0) return false;
                depth -= 1;
            }
            if (std.mem.eql(u8, self.tokSlice(@intCast(tok)), self.ws.interner.get(sym))) return false;
        }
        local.ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, self.tctx.types.items(.b)[local.ty]);
        return true;
    }
    return false;
}

pub fn byteBufferArg(self: *FnLowerer, node: NodeIndex, mutable: bool) anyerror!Val {
    const hint = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U8), mutable);
    var buf = try self.lowerExprWithHint(node, hint);
    // Named references bypass the unary borrow's slice coercion.
    if (buf.kind != .slice) {
        const tag = self.tctx.types.items(.tag)[buf.ty];
        if (tag != .ref_mut and (mutable or tag != .ref_imm)) return error.UnsupportedConstruct;
        buf = try self.borrowBuffer(self.tctx.derefType(buf.ty), buf.val, hint, mutable) orelse return error.UnsupportedConstruct;
    }
    if (mutable and buf.ty != hint and try refineZeroBuffer(self, node, buf)) buf.ty = hint;
    if (self.tctx.sliceElemType(buf.ty) != typeck.TY_U8 or (mutable and buf.ty != hint)) return error.UnsupportedConstruct;
    buf.ty = hint;
    return buf;
}

pub fn lowerFdRead(self: *FnLowerer, reader: Val, buffer_node: NodeIndex, to_end: bool) anyerror!Val {
    if (!self.readableFd(self.tctx.derefAll(reader.ty))) return error.UnsupportedConstruct;
    const fd = try self.b.load64((try self.loadThroughRefs(reader)).val, 0);
    const buffer = try self.readDestination(buffer_node, to_end);
    if (to_end) {
        const out_slot = try self.emitEntryAlloca(16, 8);
        _ = try self.b.call(try self.helper(.fd_read_to_end), .void, &.{ out_slot, fd, buffer.val });
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = out_slot };
    }
    return self.fdReadBuffer(fd, buffer);
}

pub fn fdReadBuffer(self: *FnLowerer, fd: ValueId, buffer: Val) !Val {
    // Keep short reads, EOF and EINTR distinct.
    const count = try runtime_helpers.ioChunk(&self.b, buffer.len);
    const n = try self.b.syscall(runtime_helpers.DARWIN_SYS_READ, &.{ fd, buffer.val, count });
    return self.fdSyscallResult(try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), n);
}

// Darwin returns a nonnegative fd or count on success and negative errno on failure.
pub fn fdSyscallResult(self: *FnLowerer, result_ty: TypeId, n: ValueId) !Val {
    const zero = try self.b.constU64(0);
    const failed = try self.b.cmp(.cmp_lt, n, zero);
    const slot = try self.emitEntryAlloca(16, 8);
    try self.b.store64(slot, failed, 0);
    try self.b.store64(slot, try self.b.select(.u64, failed, try self.b.sub(zero, n), n), 8);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn lowerFsRead(self: *FnLowerer, path: Val, as_string: bool) !Val {
    const slot = try self.emitEntryAlloca(32, 8);
    _ = try self.b.call(try self.helper(.fs_read), .void, &.{ slot, path.val, path.len });
    if (as_string) {
        // An Err payload is an errno, so only inspect the buffer on success.
        const validate = try self.b.createBlock();
        const done = try self.b.createBlock();
        const ok = try self.b.cmp(.cmp_eq, try self.b.load64(slot, 0), try self.b.constU64(0));
        try self.b.branch(ok, validate, done);
        try enter(&self.b, validate);
        const ptr = try self.b.load64(slot, 8);
        const len = try self.b.load64(slot, 16);
        const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len });
        const invalid = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
        try self.b.store64(slot, invalid, 0);
        // Darwin EILSEQ.
        try self.b.store64(slot, try self.b.select(.u64, invalid, try self.b.constU64(92), ptr), 8);
        try self.b.jump(done);
        try enter(&self.b, done);
    }
    const payload = if (as_string) try self.tctx.internString(self.gpa) else try self.tctx.internVec(self.gpa, typeck.TY_U8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn lowerWrite(self: *FnLowerer, destination: Val, data: Val) !Val {
    const slot = try self.emitEntryAlloca(16, 8);
    if (destination.kind == .slice) {
        _ = try self.b.call(try self.helper(.fs_write), .void, &.{ slot, destination.val, destination.len, data.val, data.len });
    } else {
        const fd = try self.b.load64(destination.val, 0);
        _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ slot, fd, data.val, data.len });
    }
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub const interrupted_code = 4; // EINTR
pub const write_zero_code = std.math.maxInt(u64); // outside positive OS errno values
pub const other_code = write_zero_code - 1;
pub const invalid_data_code = write_zero_code - 2;

// Signed i32 errno values have a top nibble of 0 or F. Keep their ABI
// intact. Custom errors own a boxed error header followed by the kind.
pub const io_tag_mask: u64 = 0xf000000000000000;
pub const io_custom_tag: u64 = 0x4000000000000000;
pub const io_kind_tag: u64 = 0x2000000000000000;

pub fn ioErrorMethod(self: *FnLowerer, source: Val, name: []const u8, node: NodeIndex) anyerror!Val {
    const b = &self.b;
    const tag = try b.bitAnd(source.val, try b.constU64(io_tag_mask));
    const custom = try b.cmp(.cmp_eq, tag, try b.constU64(io_custom_tag));
    const simple = try b.cmp(.cmp_eq, tag, try b.constU64(io_kind_tag));
    const ptr = try b.bitAnd(source.val, try b.constU64(~io_tag_mask));
    if (std.mem.eql(u8, name, "raw_os_error")) {
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_I32, .val = source.val }, typeck.TY_ERROR);
        try b.store64(opt.val, try b.cmp(.cmp_eq, try b.bitOr(custom, simple), try b.constU64(0)), 0);
        return opt;
    }
    if (std.mem.eql(u8, name, "kind")) {
        const fallback = try self.emitEntryAlloca(8, 8);
        try b.store64(fallback, try b.select(.u64, simple, try self.signExtendFromType(source.val, typeck.TY_I32), source.val), 0);
        const field = try b.gep(ptr, try b.constU64(24), 1);
        return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try b.load64(try b.select(.ptr, custom, field, fallback), 0) };
    }
    if (std.mem.eql(u8, name, "downcast")) {
        const span = self.ast().method_turbofish.get(node) orelse return error.UnsupportedConstruct;
        const target = try self.resolveTypeSpan(span[0], span[1]);
        if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const result = try self.emitResultErr(source, try self.tctx.internResult(self.gpa, target, source.ty));
        const check = try b.createBlock();
        const success = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(custom, check, done);
        try enter(b, check);
        const payload = try b.load64(ptr, 16);
        try b.branch(try b.cmp(.cmp_eq, try b.load64(payload, 0), try b.constU64(try self.tctx.runtimeType(target))), success, done);
        try enter(b, success);
        try b.store64(result.val, try b.constU64(0), 0);
        try self.emitStoreTyped(result.val, 8, target, try self.emitLoadTyped(payload, 16, target));
        try b.jump(done);
        try enter(b, done);
        return result;
    }
    const trait_sym = try self.ws.interner.intern(self.gpa, "Error");
    const inner = try self.tctx.internDynTrait(self.gpa, trait_sym, null);
    const borrow = std.mem.eql(u8, name, "get_ref");
    const ty = if (borrow) try self.tctx.internRef(self.gpa, inner, false) else try self.tctx.internBox(self.gpa, inner);
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, ty));
    // Only custom errors have a header from which to load dyn Error metadata.
    const some = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(custom, some, done);
    try enter(b, some);
    try self.emitStoreTyped(opt.val, 8, ty, .{ .kind = .dyn_obj, .ty = ty, .val = ptr, .len = try b.load64(ptr, 16) });
    try b.store64(opt.val, custom, 0);
    try b.jump(done);
    try enter(b, done);
    return opt;
}

// Formatting invokes the trait contract. Inherent methods with the same
// spelling are not callbacks, even if their signatures happen to match.
fn writerMethod(self: *FnLowerer, ty: TypeId, comptime method: []const u8) !?root.ItemId {
    const trait = self.ws.interner.lookup("Write") orelse return null;
    const name = self.ws.interner.lookup(method) orelse return null;
    return @import("../traits/selection.zig").exactMethod(self, ty, trait, name);
}

// The streaming callback ABI is sret, &mut Self, str pointer, str length.
fn textMethod(self: *FnLowerer, ty: TypeId) !?root.FnId {
    const item = try writerMethod(self, ty, "write_str") orelse return null;
    const method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const spec = self.out.fn_specs.items[method];
    const abi = self.out.fn_abis.items[method];
    const str_ref = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    const result = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_I64);
    if (spec.param_len != 2 or !spec.params[0].is_self or !spec.params[0].self_is_ref or spec.params[1].ty != str_ref or
        !abi.has_sret or abi.ret_ty != result or abi.ssa_param_count != 4 or abi.ssa_ret_type != .void)
        return error.UnsupportedConstruct;
    return method;
}

pub fn textWriter(self: *FnLowerer, writer: Val) anyerror!?Val {
    const ty = self.tctx.derefAll(writer.ty);
    if (self.bufWriterInner(ty) != null or self.tctx.io_sink == ty or self.fdWriter(ty)) return null;
    if (try writerMethod(self, ty, "write_all") != null) return null;
    const method = try textMethod(self, ty) orelse return null;
    var recv = if (writer.ty == ty) try self.referenceValue(writer, true) else writer;
    while (self.tctx.derefType(recv.ty) != ty) {
        const inner = self.tctx.derefType(recv.ty);
        if (inner == recv.ty) return error.UnsupportedConstruct;
        recv = try self.emitLoadTyped(recv.val, 0, inner);
    }
    const Frame = @import("../../runtime_helpers/vector.zig").TextWriter;
    const frame = try self.emitEntryAlloca(Frame.size, 8);
    try self.b.store64(frame, recv.val, Frame.receiver);
    try self.b.store64(frame, try self.b.fnPtr(method), Frame.method);
    const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
    try self.b.store64(dest.val, frame, 0);
    try self.b.store64(dest.val, try self.b.constU64(Frame.marker), 16);
    return dest;
}

pub fn emitWriterAll(self: *FnLowerer, target: Val, data: Val, source: enum { bytes, formatted }) anyerror!Val {
    const writer = target;
    if (self.bufWriterInner(self.tctx.derefAll(target.ty))) |inner| return self.bufferedWrite(try self.loadThroughRefs(target), inner, data);
    const ty = self.tctx.derefAll(writer.ty);
    if (self.tctx.io_sink == ty) return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    if (self.fdWriter(ty)) return self.lowerWrite(try self.loadThroughRefs(writer), data);
    if (self.tctx.types.items(.tag)[ty] == .vec_ty and self.bufferElem(ty) == typeck.TY_U8) {
        try self.extendVec(try self.loadThroughRefs(writer), data);
        return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)));
    }
    const recv = if (writer.ty == ty) try self.referenceValue(writer, true) else writer;
    if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
    if (try writerMethod(self, ty, "write_all")) |item| {
        const override = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        return self.emitPreEvaluatedCall(override, recv, &.{data});
    }
    // Only formatted output guarantees UTF-8. A raw write_all call must
    // never dispatch to fmt::Write, even for a byte string literal.
    if (source == .formatted) {
        if (try textMethod(self, ty)) |method| {
            var view = data;
            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            return self.emitPreEvaluatedCall(method, recv, &.{view});
        }
    }
    const item = try writerMethod(self, ty, "write") orelse return error.UnknownFunction;
    const method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const io_err = try self.tctx.internIoError(self.gpa);
    const expected = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, io_err);
    const spec = self.out.fn_specs.items[method];
    if (spec.param_len != 2 or !spec.params[0].is_self or self.tctx.sliceElemType(spec.params[1].ty) != typeck.TY_U8 or
        self.out.fn_abis.items[method].ret_ty != expected) return error.UnsupportedConstruct;

    const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, io_err);
    const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
    const b = &self.b;
    const zero = try b.constU64(0);
    const cursor = self.allocVarId();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const fail = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(cursor, b.current_block, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const offset = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, offset, data.len), body, done);
    try enter(b, body);
    const remaining = try b.sub(data.len, offset);
    const tail = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(data.val, offset, 1), .len = remaining };
    const step = try self.emitPreEvaluatedCall(method, recv, &.{tail});
    const ok = try b.cmp(.cmp_eq, try b.load64(step.val, 0), zero);
    const payload = try b.load64(step.val, 8);
    const progress = try b.bitAnd(try b.cmp(.cmp_ne, payload, zero), try b.cmp(.cmp_ule, payload, remaining));
    const interrupted = try b.cmp(.cmp_eq, payload, try b.constU64(interrupted_code));
    try b.writeVar(cursor, b.current_block, try b.add(offset, try b.select(.u64, ok, payload, zero)));
    try b.branch(try b.select(.u64, ok, progress, interrupted), head, fail);
    try b.sealBlock(head);
    try enter(b, fail);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, try b.select(.u64, ok, try b.constU64(write_zero_code), payload), 8);
    try b.jump(done);
    try enter(b, done);
    return result;
}

test "fmt writer uses the trait callback on a generic adapter and propagates failure" {
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "writer_adapter",
        \\use std::fmt::{self, Write};
        \\struct Adapter<W> { inner: W, calls: usize }
        \\impl<W> Adapter<W> {
        \\    fn write_str(&mut self, _: &str) -> fmt::Result { Ok(()) }
        \\}
        \\impl<W: Write> Write for Adapter<W> {
        \\    fn write_str(&mut self, text: &str) -> fmt::Result {
        \\        self.calls += 1;
        \\        self.inner.write_str(text)?;
        \\        self.calls += 1;
        \\        Ok(())
        \\    }
        \\}
        \\struct Reject { bytes: usize }
        \\impl Write for Reject {
        \\    fn write_str(&mut self, text: &str) -> fmt::Result {
        \\        self.bytes += text.len();
        \\        Err(fmt::Error)
        \\    }
        \\}
        \\#[test] fn check_writer() {
        \\    let mut out = Adapter { inner: Reject { bytes: 0 }, calls: 0 };
        \\    assert!(write!(out, "{}tail", "abc").is_err());
        \\    assert_eq!(out.calls, 1);
        \\    assert_eq!(out.inner.bytes, 3);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../tests.zig").runLoweredTests(&ws, "check_", 1);
}
