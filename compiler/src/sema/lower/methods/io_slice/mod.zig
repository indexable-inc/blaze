const lowerArgument = @import("../../call.zig").lowerArgument;
const root = @import("../../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const Op = root.Op;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const standard_streams = FnLowerer.standard_streams;
const isTcpStream = @import("../resolve_method/mod.zig").isTcpStream;

pub fn dispatch(self: *FnLowerer, context: @import("../dispatch.zig").Call, recv: Val) anyerror!Val {
    const call_node = context.call_node;
    const recv_node = context.recv_node;
    const meth_name = context.meth_name;
    const hint_ty = context.hint_ty;
    const recv_lv = context.recv_lv;
    const args = context.args;

    const pointee = self.tctx.derefType(recv.ty);
    var dyn_ty = recv.ty;
    while (!self.tctx.isFatDyn(dyn_ty)) {
        switch (self.tctx.types.items(.tag)[dyn_ty]) {
            .ref_imm, .ref_mut, .box_ty => dyn_ty = self.tctx.derefType(dyn_ty),
            else => break,
        }
    }
    // An explicit final dereference leaves a bare dyn place represented
    // by the same two words. It must bypass the owner's forwarding impl.
    if (recv.kind == .dyn_obj and self.tctx.types.items(.tag)[recv.ty] == .dyn_trait)
        return self.emitDynCall(recv, meth_name, args);
    if (self.tctx.isFatDyn(dyn_ty)) {
        var dyn_recv = recv;
        while (dyn_recv.ty != dyn_ty)
            dyn_recv = try self.emitLoadTyped(dyn_recv.val, 0, self.tctx.derefType(dyn_recv.ty));
        if (self.tctx.types.items(.tag)[dyn_ty] == .box_ty) {
            const owner = if (self.tctx.types.items(.b)[dyn_ty] == 0) "Box" else "Arc";
            if (self.ws.interner.lookup(owner)) |symbol| {
                const name = try self.ws.interner.intern(self.gpa, meth_name);
                if (try self.builtinImplMethod(symbol, name, dyn_ty)) |method| {
                    if (self.takesReceiver(method.item))
                        return self.emitGenericItemCall(method.item, dyn_ty, dyn_recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
                }
            }
        }
        const obj = try self.coerceToDynTrait(dyn_recv, dyn_ty);
        if (self.tctx.types.items(.tag)[dyn_ty] == .box_ty and args.len == 0 and
            (context.op == .as_ref or context.op == .as_mut))
        {
            const ref = try self.tctx.internRef(self.gpa, self.tctx.derefType(dyn_ty), context.op == .as_mut);
            return self.coerceToDynTrait(obj, ref);
        }
        if (context.op == .read_to_string or context.op == .read_to_end) {
            if (try self.readerMethod(obj, null, meth_name, args)) |value| return value;
        }
        return self.emitDynCall(obj, meth_name, args);
    }

    const io_ty = self.tctx.derefAll(recv.ty);
    if (args.len == 0 and
        ((context.op == .into_raw_handle and self.tctx.hostType(.File) == io_ty) or
            (context.op == .as_raw_handle and (self.readableFd(io_ty) or self.fdWriter(io_ty)))))
    {
        // HANDLE occupies the full host word, unlike a Unix i32 descriptor.
        const handle = try self.loadThroughRefs(recv);
        if (self.tctx.ffi_void == null) {
            const name = try self.ws.interner.intern(self.gpa, "$core::ffi::c_void");
            self.tctx.ffi_void = try self.tctx.createAnonStruct(self.gpa, name, &.{.empty}, &.{typeck.TY_U8});
        }
        const raw = try self.tctx.internPtr(self.gpa, self.tctx.ffi_void.?, true);
        return self.emitLoadTyped(handle.val, 0, raw);
    }
    if (args.len == 0 and context.op == .as_ptr) {
        if (self.tctx.structNameSym(io_ty)) |owner| {
            if (std.mem.eql(u8, self.ws.interner.get(owner), "NonNull")) {
                const field = self.tctx.lookupStructFieldByIndex(io_ty, 0) orelse return error.UnsupportedConstruct;
                const tag = self.tctx.types.items(.tag)[field.ty];
                if (tag != .ptr_const and tag != .ptr_mut) return error.UnsupportedConstruct;
                const wrapper = try self.loadThroughRefs(recv);
                var ptr = try self.emitLoadTyped(wrapper.val, field.offset, field.ty);
                // NonNull stores a covariant *const T but exposes *mut T.
                ptr.ty = try self.tctx.internPtr(self.gpa, self.tctx.derefType(field.ty), true);
                return ptr;
            }
        }
    }
    if (try self.readerMethod(recv, recv_lv, meth_name, args)) |value| return value;
    if (args.len == 0 and context.op == .is_terminal and
        (self.outputStream(io_ty) or self.tctx.hostType(.Stdin) == io_ty or
            self.tctx.hostType(.StdinLock) == io_ty or self.tctx.hostType(.File) == io_ty))
    {
        const fd = try self.b.load64((try self.loadThroughRefs(recv)).val, 0);
        const result = try self.b.call(try self.helper(.fd_is_terminal), .u64, &.{fd});
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
    }
    if (args.len == 0 and context.op == .lock) {
        inline for (standard_streams) |stream| {
            if (self.tctx.hostType(stream.handle) == io_ty) return self.lockStream(recv, stream.guard);
        }
    }
    if (self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.bufferElem(io_ty) == typeck.TY_U8) {
        if (args.len == 0 and context.op == .flush)
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        if (args.len == 1 and context.op == .write_all) {
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.emitWriterAll(recv, try self.coerceToByteSlice(bytes), .bytes);
        }
    }
    if (isTcpStream(self, io_ty)) {
        const reading = args.len == 1 and context.op == .read;
        const writing = args.len == 1 and context.op == .write_all;
        if (reading or writing) {
            // The socket stores an i32 descriptor, while file helpers expect a full word.
            const fd = try @import("../../stdlib.zig").netWord(self, recv, io_ty);
            const file = try self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, .File), fd);
            if (reading) return self.lowerFdRead(file, args[0], false);
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.lowerWrite(file, try self.coerceToByteSlice(bytes));
        }
        if (args.len == 0 and context.op == .flush)
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (args.len == 1 and context.op == .read and self.readableFd(io_ty))
        return self.lowerFdRead(recv, args[0], false);
    if (self.tctx.io_sink == io_ty) {
        if (args.len == 1 and context.op == .write_all) {
            const data = try self.coerceToByteSlice(try lowerArgument(self, args[0], typeck.TY_SLICE_U8) orelse return self.poisonVal());
            if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        }
        if (args.len == 1 and context.op == .write) {
            const data = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return self.ioOk(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = data.len });
        }
        if (args.len == 0 and context.op == .flush)
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (self.fdWriter(io_ty)) {
        if (args.len == 1 and context.op == .write_all)
            return self.lowerWrite(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
        if (args.len == 1 and context.op == .write) {
            const data = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            const res = try self.lowerWrite(recv, data);
            const slot = try self.emitEntryAlloca(16, 8);
            const tag_v = try self.b.load64(res.val, 0);
            try self.b.store64(slot, tag_v, 0);
            const err_v = try self.b.load64(res.val, 8);
            const payload = try self.b.select(.u64, try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), data.len, err_v);
            try self.b.store64(slot, payload, 8);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = slot };
        }
        if (args.len == 0 and context.op == .flush) {
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
        }
    }
    if (self.isArgs(io_ty)) {
        if (args.len == 0 and context.op == .count) {
            const argc = try self.b.load64(recv.val, 0);
            const idx = try self.b.load64(recv.val, 16);
            const rem = try self.b.select(.u64, try self.b.cmp(.cmp_ult, idx, argc), try self.b.sub(argc, idx), try self.b.constU64(0));
            try self.b.store64(recv.val, argc, 16);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = rem };
        }
        if (args.len == 0 and context.op == .next) return self.argsNext(recv);
        const skip = context.op == .skip;
        if (args.len == 1 and (skip or context.op == .nth)) {
            const n = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const argc = try self.b.load64(recv.val, 0);
            const idx = try self.b.load64(recv.val, 16);
            const remaining = try self.b.sub(argc, idx);
            const step = try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, remaining), n, remaining);
            try self.b.store64(recv.val, try self.b.add(idx, step), 16);
            if (skip) return recv;
            return self.argsNext(recv);
        }
    }
    const bounds_method = (args.len == 0 and (context.op == .start_bound or context.op == .end_bound)) or
        (args.len == 1 and context.op == .contains);
    if (bounds_method and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .tuple and self.tctx.types.items(.b)[io_ty] == 2) {
        const first = self.tupleField(io_ty, 0).?;
        const second = self.tupleField(io_ty, 1).?;
        if (self.tctx.boundElem(first.ty)) |left| {
            if (self.tctx.boundElem(second.ty)) |right| {
                const elem = if (left == typeck.TY_ERROR) right else left;
                if (right != typeck.TY_ERROR and elem != right) return error.UnsupportedConstruct;
                const ptr = (try self.loadThroughRefs(recv)).val;
                if (args.len == 0 and context.op == .start_bound)
                    return self.tupleBound(ptr, first, elem, null, true);
                if (args.len == 0 and context.op == .end_bound)
                    return self.tupleBound(ptr, second, elem, null, false);
                const item = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                const lo = try self.tupleBound(ptr, first, elem, item, true);
                const hi = try self.tupleBound(ptr, second, elem, item, false);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.bitAnd(lo.val, hi.val) };
            }
        }
    }
    if (bounds_method and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .range_ty) {
        const kind = self.tctx.rangeKind(io_ty);
        var elem = self.tctx.types.items(.a)[io_ty];
        const start = context.op == .start_bound;
        if (args.len == 0) {
            // Even Unbounded needs a concrete payload for the other match arms.
            if (kind == .full) {
                elem = try self.rangeBoundsTarget(recv_node, io_ty);
                if (elem == typeck.TY_ERROR) {
                    const payload_ty = self.tctx.boundElem(hint_ty) orelse return error.UnsupportedConstruct;
                    elem = self.tctx.derefType(payload_ty);
                    if (elem == payload_ty) return error.UnsupportedConstruct;
                }
            }
            const ref = try self.tctx.internRef(self.gpa, elem, false);
            if ((start and !kind.hasStart()) or (!start and !kind.hasEnd()))
                return self.emitBound(ref, .Unbounded, null);
            const ptr = (try self.loadThroughRefs(recv)).val;
            const address = if (start) ptr else try self.b.gep(ptr, try self.b.constU64(self.tctx.rangeStride(io_ty)), 1);
            const payload = Val{ .kind = .scalar, .ty = ref, .val = address };
            return self.emitBound(ref, if (start or kind.isInclusive()) .Included else .Excluded, payload);
        }
        {
            const ptr = (try self.loadThroughRefs(recv)).val;
            const item = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            var allowed = try self.b.constU64(1);
            if (kind.hasStart()) {
                const order = try self.compareKeys(try self.emitLoadTyped(ptr, 0, elem), item);
                allowed = try self.b.bitOr(order.less, order.equal);
            }
            if (kind.hasEnd()) {
                const order = try self.compareKeys(item, try self.emitLoadTyped(ptr, self.tctx.rangeStride(io_ty), elem));
                allowed = try self.b.bitAnd(allowed, if (kind.isInclusive()) try self.b.bitOr(order.less, order.equal) else order.less);
            }
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = allowed };
        }
    }
    if (args.len == 0 and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .range_ty) {
        const kind = self.tctx.rangeKind(io_ty);
        const elem = self.tctx.types.items(.a)[io_ty];
        const first_endpoint = context.op == .start;
        if ((first_endpoint and kind.hasStart()) or (context.op == .end and kind.hasEnd())) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = if (first_endpoint) ptr else try self.b.gep(ptr, try self.b.constU64(self.tctx.rangeStride(io_ty)), 1) };
        }
        if ((kind == .exclusive or kind == .from) and (self.tctx.isInt(elem) or elem == typeck.TY_CHAR)) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            const one = try self.b.constU64(1);
            const zero = try self.b.constU64(0);
            const signed = self.tctx.isSigned(elem);
            const lt_op: Op = if (signed) .cmp_lt else .cmp_ult;
            if (context.op == .next) {
                const lo = try self.b.load64(ptr, 0);
                if (kind == .from) {
                    try self.b.store64(ptr, try self.b.add(lo, one), 0);
                    return self.scalarOption(elem, lo, one);
                }
                const hi = try self.b.load64(ptr, self.tctx.rangeStride(io_ty));
                const ok = try self.b.cmp(lt_op, lo, hi);
                try self.b.store64(ptr, try self.b.select(.u64, ok, try self.b.add(lo, one), lo), 0);
                return self.scalarOption(elem, lo, ok);
            }
            if (kind == .exclusive) {
                const stride = self.tctx.rangeStride(io_ty);
                const lo = try self.b.load64(ptr, 0);
                const hi = try self.b.load64(ptr, stride);
                const ok = try self.b.cmp(lt_op, lo, hi);
                if (context.op == .next_back) {
                    const prev = try self.b.sub(hi, one);
                    try self.b.store64(ptr, try self.b.select(.u64, ok, prev, hi), stride);
                    return self.scalarOption(elem, prev, ok);
                }
                if (context.op == .is_empty)
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, ok, zero) };
                if (context.op == .len)
                    return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.select(.u64, ok, try self.b.sub(hi, lo), zero) };
            }
        }
    }
    if (self.out.byte_matches_ty == io_ty and args.len == 0 and context.op == .count) {
        const ptr = try self.b.load64(recv.val, 0);
        const needle = try self.b.load64(recv.val, 8);
        const len = try self.b.load64(recv.val, 16);
        const count = try self.b.call(try self.helper(.memchr_count), .u64, &.{ ptr, needle, len });
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = count };
    }
    const reverse = context.op == .rfind_byte;
    if (args.len == 1 and (reverse or context.op == .find_byte) and
        (recv.kind == .slice or (io_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.tctx.types.items(.a)[io_ty] == typeck.TY_U8)))
    {
        const bytes = try self.coerceToByteSlice(recv);
        const needle = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal()));
        return self.bytePosition(bytes, needle, reverse);
    }

    return @import("slices.zig").dispatch(self, context, recv, io_ty, pointee);
}
