const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const ValueId = root.ValueId;
const Op = root.Op;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const standard_streams = FnLowerer.standard_streams;
const isTcpStream = @import("resolve_method.zig").isTcpStream;
const arrayEachRef = @import("sequence.zig").arrayEachRef;
const scanBytes = @import("sequence.zig").scanBytes;
const asciiBuffer = @import("num_char.zig").asciiBuffer;

pub fn dispatch(self: *FnLowerer, context: @import("dispatch.zig").Call, recv: Val) anyerror!Val {
    const call_node = context.call_node;
    const recv_node = context.recv_node;
    const meth_name = context.meth_name;
    const hint_ty = context.hint_ty;
    const initial = context.initial;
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
            (std.mem.eql(u8, meth_name, "as_ref") or std.mem.eql(u8, meth_name, "as_mut")))
        {
            const ref = try self.tctx.internRef(self.gpa, self.tctx.derefType(dyn_ty), std.mem.eql(u8, meth_name, "as_mut"));
            return self.coerceToDynTrait(obj, ref);
        }
        if (std.mem.eql(u8, meth_name, "read_to_string") or std.mem.eql(u8, meth_name, "read_to_end")) {
            if (try self.readerMethod(obj, null, meth_name, args)) |value| return value;
        }
        return self.emitDynCall(obj, meth_name, args);
    }

    const io_ty = self.tctx.derefAll(recv.ty);
    if (args.len == 0 and
        ((std.mem.eql(u8, meth_name, "into_raw_handle") and self.tctx.hostType(.File) == io_ty) or
            (std.mem.eql(u8, meth_name, "as_raw_handle") and (self.readableFd(io_ty) or self.fdWriter(io_ty)))))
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
    if (args.len == 0 and std.mem.eql(u8, meth_name, "as_ptr")) {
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
    if (args.len == 0 and std.mem.eql(u8, meth_name, "is_terminal") and
        (self.outputStream(io_ty) or self.tctx.hostType(.Stdin) == io_ty or
            self.tctx.hostType(.StdinLock) == io_ty or self.tctx.hostType(.File) == io_ty))
    {
        const fd = try self.b.load64((try self.loadThroughRefs(recv)).val, 0);
        const result = try self.b.call(try self.helper(.fd_is_terminal), .u64, &.{fd});
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "lock")) {
        inline for (standard_streams) |stream| {
            if (self.tctx.hostType(stream.handle) == io_ty) return self.lockStream(recv, stream.guard);
        }
    }
    if (self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.bufferElem(io_ty) == typeck.TY_U8) {
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all")) {
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.emitWriterAll(recv, try self.coerceToByteSlice(bytes), .bytes);
        }
    }
    if (isTcpStream(self, io_ty)) {
        const reading = args.len == 1 and std.mem.eql(u8, meth_name, "read");
        const writing = args.len == 1 and std.mem.eql(u8, meth_name, "write_all");
        if (reading or writing) {
            // The socket stores an i32 descriptor, while file helpers expect a full word.
            const fd = try @import("../stdlib.zig").netWord(self, recv, io_ty);
            const file = try self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, .File), fd);
            if (reading) return self.lowerFdRead(file, args[0], false);
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.lowerWrite(file, try self.coerceToByteSlice(bytes));
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "read") and self.readableFd(io_ty))
        return self.lowerFdRead(recv, args[0], false);
    if (self.tctx.io_sink == io_ty) {
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all")) {
            const data = try self.coerceToByteSlice(try lowerArgument(self, args[0], typeck.TY_SLICE_U8) orelse return self.poisonVal());
            if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
            const data = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return self.ioOk(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = data.len });
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (self.fdWriter(io_ty)) {
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
            return self.lowerWrite(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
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
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
        }
    }
    if (self.isArgs(io_ty)) {
        if (args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
            const argc = try self.b.load64(recv.val, 0);
            const idx = try self.b.load64(recv.val, 16);
            const rem = try self.b.select(.u64, try self.b.cmp(.cmp_ult, idx, argc), try self.b.sub(argc, idx), try self.b.constU64(0));
            try self.b.store64(recv.val, argc, 16);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = rem };
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "next")) return self.argsNext(recv);
        const skip = std.mem.eql(u8, meth_name, "skip");
        if (args.len == 1 and (skip or std.mem.eql(u8, meth_name, "nth"))) {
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
    const bounds_method = (args.len == 0 and (std.mem.eql(u8, meth_name, "start_bound") or std.mem.eql(u8, meth_name, "end_bound"))) or
        (args.len == 1 and std.mem.eql(u8, meth_name, "contains"));
    if (bounds_method and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .tuple and self.tctx.types.items(.b)[io_ty] == 2) {
        const first = self.tupleField(io_ty, 0).?;
        const second = self.tupleField(io_ty, 1).?;
        if (self.tctx.boundElem(first.ty)) |left| {
            if (self.tctx.boundElem(second.ty)) |right| {
                const elem = if (left == typeck.TY_ERROR) right else left;
                if (right != typeck.TY_ERROR and elem != right) return error.UnsupportedConstruct;
                const ptr = (try self.loadThroughRefs(recv)).val;
                if (args.len == 0 and std.mem.eql(u8, meth_name, "start_bound"))
                    return self.tupleBound(ptr, first, elem, null, true);
                if (args.len == 0 and std.mem.eql(u8, meth_name, "end_bound"))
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
        const start = std.mem.eql(u8, meth_name, "start_bound");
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
        const first_endpoint = std.mem.eql(u8, meth_name, "start");
        if ((first_endpoint and kind.hasStart()) or (std.mem.eql(u8, meth_name, "end") and kind.hasEnd())) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = if (first_endpoint) ptr else try self.b.gep(ptr, try self.b.constU64(self.tctx.rangeStride(io_ty)), 1) };
        }
        if ((kind == .exclusive or kind == .from) and (self.tctx.isInt(elem) or elem == typeck.TY_CHAR)) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            const one = try self.b.constU64(1);
            const zero = try self.b.constU64(0);
            const signed = self.tctx.isSigned(elem);
            const lt_op: Op = if (signed) .cmp_lt else .cmp_ult;
            if (std.mem.eql(u8, meth_name, "next")) {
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
                if (std.mem.eql(u8, meth_name, "next_back")) {
                    const prev = try self.b.sub(hi, one);
                    try self.b.store64(ptr, try self.b.select(.u64, ok, prev, hi), stride);
                    return self.scalarOption(elem, prev, ok);
                }
                if (std.mem.eql(u8, meth_name, "is_empty"))
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, ok, zero) };
                if (std.mem.eql(u8, meth_name, "len"))
                    return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.select(.u64, ok, try self.b.sub(hi, lo), zero) };
            }
        }
    }
    if (self.out.byte_matches_ty == io_ty and args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
        const ptr = try self.b.load64(recv.val, 0);
        const needle = try self.b.load64(recv.val, 8);
        const len = try self.b.load64(recv.val, 16);
        const count = try self.b.call(try self.helper(.memchr_count), .u64, &.{ ptr, needle, len });
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = count };
    }
    const reverse = std.mem.eql(u8, meth_name, "rfind_byte");
    if (args.len == 1 and (reverse or std.mem.eql(u8, meth_name, "find_byte")) and
        (recv.kind == .slice or (io_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.tctx.types.items(.a)[io_ty] == typeck.TY_U8)))
    {
        const bytes = try self.coerceToByteSlice(recv);
        const needle = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal()));
        return self.bytePosition(bytes, needle, reverse);
    }

    const unchecked = std.mem.eql(u8, meth_name, "get_unchecked") or std.mem.eql(u8, meth_name, "get_unchecked_mut");
    if ((unchecked or std.mem.eql(u8, meth_name, "get") or std.mem.eql(u8, meth_name, "get_mut")) and args.len == 1) {
        const base_ty = self.tctx.derefAll(recv.ty);
        if (recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
            .array, .vec_ty, .string_ty => true,
            else => false,
        })) {
            const mutable = std.mem.endsWith(u8, meth_name, "_mut");
            return self.sliceAccess(recv, args[0], null, if (unchecked)
                (if (mutable) .unchecked_mut else .unchecked)
            else
                (if (mutable) .optional_mut else .optional));
        }
    }

    // Sequence methods shared across `&[T]` / `&mut [T]` / `[T; N]` / `Vec<T>` / `String` / `&str`:
    // `first`, `first_mut`, `last`, `last_mut`, `starts_with`, `ends_with`, `copy_from_slice`, `fill`, `to_vec`, `concat`
    {
        const base_ty = self.tctx.derefAll(recv.ty);
        const is_seq = recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
            .array, .vec_ty, .string_ty => true,
            else => false,
        });
        if (is_seq) {
            const mutable_view = std.mem.eql(u8, meth_name, "as_mut");
            if (args.len == 0 and (mutable_view or std.mem.eql(u8, meth_name, "as_ref"))) {
                const base_tag = self.tctx.types.items(.tag)[base_ty];
                // A slice-tailed struct carries the same metadata, but its
                // AsRef/AsMut implementation determines what it borrows.
                if (!self.tctx.isDstRef(hint_ty) and (base_tag == .array or base_tag == .vec_ty or
                    (self.tctx.isFatSlice(recv.ty) and base_ty != typeck.TY_STR)))
                {
                    if (mutable_view) {
                        if (recv.ty == typeck.TY_SLICE_U8) return error.UnsupportedConstruct;
                        try self.requireMutablePath(initial.ty, base_ty);
                    }
                    var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                    const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
                    view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable_view);
                    return view;
                }
            }
            const mut_ptr = std.mem.eql(u8, meth_name, "as_mut_ptr");
            if (args.len == 0 and (mut_ptr or std.mem.eql(u8, meth_name, "as_ptr"))) {
                const buffer = if (mut_ptr) try @import("vec.zig").refineZeroBuffer(self, recv_node, recv, hint_ty) else recv;
                const view = try self.coerceToByteSlice(buffer);
                const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
                return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, elem, mut_ptr), .val = view.val };
            }
            // BStr is a transparent view of [u8]. Borrow the buffer without
            // copying or validating UTF-8, and retain its exact byte length.
            if (args.len == 0 and std.mem.eql(u8, meth_name, "as_bstr") and
                base_ty != typeck.TY_STR and self.tctx.types.items(.tag)[base_ty] != .string_ty)
            {
                const bytes = try self.coerceToByteSlice(recv);
                if (self.tctx.sliceElemType(bytes.ty) == typeck.TY_U8)
                    return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
            }
            if ((std.mem.eql(u8, meth_name, "first") or std.mem.eql(u8, meth_name, "first_mut")) and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const is_mut = std.mem.eql(u8, meth_name, "first_mut");
                const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, has_any, 0);
                try self.b.store64(slot, sl.val, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if ((std.mem.eql(u8, meth_name, "last") or std.mem.eql(u8, meth_name, "last_mut")) and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                const is_mut = std.mem.eql(u8, meth_name, "last_mut");
                const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                const last_idx = try self.b.sub(sl.len, try self.b.constU64(1));
                const elem_ptr = try self.b.gep(sl.val, last_idx, elem_sz);
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, has_any, 0);
                try self.b.store64(slot, elem_ptr, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
            if (args.len == 0 and std.mem.eql(u8, meth_name, "is_ascii") and asciiBuffer(self, recv.ty))
                return scanBytes(self, try self.coerceToByteSlice(try self.loadThroughRefs(recv)), null);
            if (args.len == 2 and std.mem.eql(u8, meth_name, "replace_range") and self.tctx.types.items(.tag)[base_ty] == .string_ty) {
                try self.requireMutablePath(initial.ty, base_ty);
                const string = try self.loadThroughRefs(recv);
                const removed = try self.sliceAccess(string, args[0], null, .checked);
                return self.replaceVecRange(string, try self.coerceToByteSlice(string), removed, args[1], typeck.TY_VOID);
            }
            if (!is_text and args.len == 1 and std.mem.eql(u8, meth_name, "contains")) {
                const seq = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
                const arg = (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, elem, false)) orelse return self.poisonVal());
                // Generic equality peels thin borrows and preserves fat string views.
                return self.sequenceContains(seq, elem, arg);
            }
            const flatten_mut = std.mem.eql(u8, meth_name, "as_flattened_mut");
            if (!is_text and args.len == 0 and (flatten_mut or std.mem.eql(u8, meth_name, "as_flattened"))) {
                const rows = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const row = self.tctx.sliceElemType(rows.ty) orelse return error.UnsupportedConstruct;
                if (self.tctx.types.items(.tag)[row] != .array) return error.UnsupportedConstruct;
                const flat = try self.tctx.internSlice(self.gpa, self.tctx.types.items(.a)[row]);
                return .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, flat, flatten_mut), .val = rows.val, .len = try self.b.mul(rows.len, try self.b.constU64(self.tctx.types.items(.b)[row])) };
            }
            const rfind = is_text and std.mem.eql(u8, meth_name, "rfind");
            const rsplit_once = is_text and std.mem.eql(u8, meth_name, "rsplit_once");
            const backward = rfind or rsplit_once;
            const split_once = rsplit_once or (is_text and std.mem.eql(u8, meth_name, "split_once"));
            const find_index = rfind or (is_text and std.mem.eql(u8, meth_name, "find"));
            const search = split_once or find_index or (is_text and std.mem.eql(u8, meth_name, "contains"));
            const strip_suffix = std.mem.eql(u8, meth_name, "strip_suffix");
            const strip = strip_suffix or std.mem.eql(u8, meth_name, "strip_prefix");
            const suffix = strip_suffix or std.mem.eql(u8, meth_name, "ends_with");
            if (args.len == 1 and (search or strip or suffix or std.mem.eql(u8, meth_name, "starts_with"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const view_ty = try self.tctx.internRef(self.gpa, if (is_text) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem), false);
                // The Unix separator predicate matches the same text as the char pattern '/'.
                const pattern_ast = self.ast();
                const pattern: Val = if (is_text and pattern_ast.nodes.items(.tag)[args[0]] == .expr_path and
                    self.stdPathMember(self.collectPathSegments(pattern_ast.nodes.items(.lhs)[args[0]], pattern_ast.nodes.items(.rhs)[args[0]])) == .is_separator)
                    .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64('/') }
                else
                    (try lowerArgument(self, args[0], if (is_text) typeck.TY_ERROR else view_ty) orelse return self.poisonVal());
                const pattern_ty = self.tctx.derefAll(pattern.ty);
                if (find_index and !backward and self.tctx.types.items(.tag)[pattern_ty] == .closure_ty) {
                    var tail = sl;
                    try self.trimPattern(&tail, .{ .until_match = try self.loadThroughRefs(pattern) }, false);
                    return self.scalarOption(typeck.TY_USIZE, try self.b.sub(sl.len, tail.len), try self.b.cmp(.cmp_ne, tail.len, try self.b.constU64(0)));
                }
                if (is_text and std.mem.eql(u8, meth_name, "contains") and pattern_ty < self.tctx.types.len and
                    (self.tctx.sliceElemType(pattern.ty) == typeck.TY_CHAR or
                        (self.tctx.types.items(.tag)[pattern_ty] == .array and self.bufferElem(pattern_ty) == typeck.TY_CHAR)))
                    return scanBytes(self, sl, try self.coerceToByteSlice(try self.loadThroughRefs(pattern)));
                if (is_text and pattern.ty != typeck.TY_CHAR and pattern_ty != typeck.TY_STR and
                    (pattern_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[pattern_ty] != .string_ty))
                    return error.UnsupportedConstruct;
                const needle = if (is_text and pattern.ty == typeck.TY_CHAR)
                    try self.charBytes(try self.toScalar(pattern))
                else
                    try self.coerceToByteSlice(try self.loadThroughRefs(pattern));
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                const zero = try self.b.constU64(0);
                const last = try self.b.sub(sl.len, needle.len);
                const compare = try self.b.createBlock();
                const done = try self.b.createBlock();
                const index = self.allocVarId();
                const matched = self.allocVarId();
                try self.b.writeVar(index, self.b.current_block, if (suffix or backward) last else zero);
                try self.b.writeVar(matched, self.b.current_block, zero);
                try self.b.branch(try self.b.cmp(.cmp_ule, needle.len, sl.len), compare, done);

                // The length guard also admits an empty window at the end.
                self.b.switchToBlock(compare);
                if (is_text and !backward and search and stride == 1) {
                    try self.b.sealBlock(compare);
                    const setup = try self.b.createBlock();
                    const scan = try self.b.createBlock();
                    const candidate = try self.b.createBlock();
                    const tail = try self.b.createBlock();
                    const advance = try self.b.createBlock();
                    const hit = try self.b.createBlock();
                    const one = try self.b.constU64(1);
                    try self.b.branch(try self.b.cmp(.cmp_eq, needle.len, zero), hit, setup);

                    self.b.switchToBlock(setup);
                    try self.b.sealBlock(setup);
                    const first = try self.b.load8(needle.val, 0);
                    const rest_len = try self.b.sub(needle.len, one);
                    const rest_ptr = try self.b.gep(needle.val, one, 1);
                    const limit = try self.b.add(last, one);
                    try self.b.jump(scan);

                    // Search only starts that leave enough bytes for the whole pattern.
                    self.b.switchToBlock(scan);
                    const start = try self.b.readVar(index, scan);
                    const count = try self.b.sub(limit, start);
                    const offset = try self.b.memchr(try self.b.gep(sl.val, start, 1), first, count);
                    try self.b.branch(try self.b.cmp(.cmp_ult, offset, count), candidate, done);

                    self.b.switchToBlock(candidate);
                    try self.b.sealBlock(candidate);
                    const at = try self.b.add(start, offset);
                    try self.b.writeVar(index, candidate, at);
                    try self.b.branch(try self.b.cmp(.cmp_eq, rest_len, zero), hit, tail);

                    self.b.switchToBlock(tail);
                    try self.b.sealBlock(tail);
                    const next = try self.b.add(at, one);
                    const same = try self.sequenceEq(
                        .{ .kind = .slice, .ty = sl.ty, .val = try self.b.gep(sl.val, next, 1), .len = rest_len },
                        .{ .kind = .slice, .ty = needle.ty, .val = rest_ptr, .len = rest_len },
                    );
                    try self.b.branch(same, hit, advance);
                    self.b.switchToBlock(advance);
                    try self.b.sealBlock(advance);
                    try self.b.writeVar(index, advance, next);
                    try self.b.branch(try self.b.cmp(.cmp_ult, next, limit), scan, done);
                    try self.b.sealBlock(scan);

                    self.b.switchToBlock(hit);
                    try self.b.sealBlock(hit);
                    try self.b.writeVar(matched, hit, one);
                    try self.b.jump(done);
                } else {
                    const i = try self.b.readVar(index, compare);
                    const ptr = try self.b.gep(sl.val, i, stride);
                    const same = try self.sequenceEq(.{ .kind = .slice, .ty = sl.ty, .val = ptr, .len = needle.len }, needle);
                    try self.b.writeVar(matched, self.b.current_block, same);
                    if (search) {
                        const advance = try self.b.createBlock();
                        try self.b.branch(same, done, advance);
                        self.b.switchToBlock(advance);
                        try self.b.sealBlock(advance);
                        try self.b.writeVar(index, advance, if (backward) try self.b.sub(i, try self.b.constU64(1)) else try self.b.add(i, try self.b.constU64(1)));
                        try self.b.branch(if (backward) try self.b.cmp(.cmp_ult, zero, i) else try self.b.cmp(.cmp_ult, i, last), compare, done);
                    } else {
                        try self.b.jump(done);
                    }
                    try self.b.sealBlock(compare);
                }
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                const found = try self.b.readVar(matched, done);
                if (strip) {
                    const removed = try self.b.select(.u64, found, needle.len, zero);
                    const rest = try self.emitOptionSome(.{
                        .kind = .slice,
                        .ty = view_ty,
                        .val = if (suffix) sl.val else try self.b.gep(sl.val, removed, stride),
                        .len = try self.b.sub(sl.len, removed),
                    }, typeck.TY_ERROR);
                    try self.b.store64(rest.val, found, 0);
                    return rest;
                }
                if (split_once) {
                    const at = try self.b.select(.u64, found, try self.b.readVar(index, done), zero);
                    const after = try self.b.add(at, try self.b.select(.u64, found, needle.len, zero));
                    const pair = try self.tuplePair(.{ .kind = .slice, .ty = view_ty, .val = sl.val, .len = at }, .{ .kind = .slice, .ty = view_ty, .val = try self.b.gep(sl.val, after, 1), .len = try self.b.sub(sl.len, after) });
                    const opt = try self.emitOptionSome(pair, typeck.TY_ERROR);
                    try self.b.store64(opt.val, found, 0);
                    return opt;
                }
                if (!find_index) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = found };
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, found, 0);
                try self.b.store64(slot, try self.b.readVar(index, done), 8);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
            }
            const each_mut = std.mem.eql(u8, meth_name, "each_mut");
            if (args.len == 0 and (each_mut or std.mem.eql(u8, meth_name, "each_ref")) and self.tctx.types.items(.tag)[base_ty] == .array) {
                if (each_mut) try self.requireMutablePath(initial.ty, base_ty);
                return arrayEachRef(self, recv, base_ty, each_mut);
            }

            const as_chunks = std.mem.eql(u8, meth_name, "as_chunks");
            const last_chunk = std.mem.eql(u8, meth_name, "split_last_chunk");
            const chunked = as_chunks or last_chunk or std.mem.eql(u8, meth_name, "split_first_chunk");
            const first_mut = std.mem.eql(u8, meth_name, "split_first_mut");
            const last_mut = std.mem.eql(u8, meth_name, "split_last_mut");
            const split_last = last_chunk or last_mut or std.mem.eql(u8, meth_name, "split_last");
            if (!is_text and args.len == 0 and (chunked or split_last or first_mut or std.mem.eql(u8, meth_name, "split_first"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const stride = @max(self.tctx.layoutOf(elem).size, 1);
                const mutable = first_mut or last_mut;
                const n: u32 = if (chunked) blk: {
                    const span = self.ast().method_turbofish.get(call_node) orelse return error.UnsupportedConstruct;
                    break :blk std.math.cast(u32, self.evalConstArg(span[0], span[1]) orelse return error.UnsupportedConstruct) orelse return error.UnsupportedConstruct;
                } else 1;
                const width = try self.b.constU64(n);
                const item = if (chunked) try self.tctx.internArray(self.gpa, elem, n) else elem;
                const rest_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable);
                if (as_chunks) {
                    if (n == 0) return error.UnsupportedConstruct;
                    const chunks = try self.b.udiv(sl.len, width);
                    const rem = try self.b.urem(sl.len, width);
                    const rows_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, item), false);
                    return self.tuplePair(
                        .{ .kind = .slice, .ty = rows_ty, .val = sl.val, .len = chunks },
                        .{ .kind = .slice, .ty = rest_ty, .val = try self.b.gep(sl.val, try self.b.sub(sl.len, rem), stride), .len = rem },
                    );
                }
                // Drop zero elements on None to keep both pointers in bounds.
                const present = try self.b.cmp(.cmp_ule, width, sl.len);
                const taken = try self.b.select(.u64, present, width, try self.b.constU64(0));
                const remaining = try self.b.sub(sl.len, taken);
                const pair = try self.tuplePair(.{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, item, mutable),
                    .val = if (split_last) try self.b.gep(sl.val, remaining, stride) else sl.val,
                }, .{
                    .kind = .slice,
                    .ty = rest_ty,
                    .val = if (split_last) sl.val else try self.b.gep(sl.val, taken, stride),
                    .len = remaining,
                });
                return self.emitTaggedOption(pair, pair.ty, present);
            }
            const checked_mut = std.mem.eql(u8, meth_name, "split_at_mut_checked");
            const split_mut = checked_mut or std.mem.eql(u8, meth_name, "split_at_mut");
            const checked = checked_mut or std.mem.eql(u8, meth_name, "split_at_checked");
            if (args.len == 1 and (!is_text or !split_mut) and (checked or split_mut or std.mem.eql(u8, meth_name, "split_at"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const index = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                const valid = if (is_text) try self.stringBoundary(sl.val, sl.len, index) else try self.b.cmp(.cmp_ule, index, sl.len);
                if (!checked) try self.emitBoundsCheck(valid);
                const mid = if (checked) try self.b.select(.u64, valid, index, try self.b.constU64(0)) else index;
                const elem = if (is_text) typeck.TY_U8 else self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const ty = try self.tctx.internRef(self.gpa, if (is_text) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem), split_mut);
                const right = try self.b.gep(sl.val, mid, @max(self.tctx.layoutOf(elem).size, 1));
                const pair = try self.tuplePair(
                    .{ .kind = .slice, .ty = ty, .val = sl.val, .len = mid },
                    .{ .kind = .slice, .ty = ty, .val = right, .len = try self.b.sub(sl.len, mid) },
                );
                if (checked) return self.emitTaggedOption(pair, pair.ty, valid);
                return pair;
            }
            const within = !is_text and args.len == 2 and std.mem.eql(u8, meth_name, "copy_within");
            const splice = args.len == 2 and std.mem.eql(u8, meth_name, "splice");
            const drain = (splice or (args.len == 1 and std.mem.eql(u8, meth_name, "drain"))) and
                base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
            if (drain or within or (std.mem.eql(u8, meth_name, "copy_from_slice") and args.len == 1)) {
                const dst = try self.coerceToByteSlice(recv);
                const src_sl = if (within or drain)
                    try self.sliceAccess(dst, args[0], null, .checked)
                else
                    try self.coerceToByteSlice((try lowerArgument(self, args[0], dst.ty) orelse return self.poisonVal()));
                if (src_sl.kind != .slice) return error.UnsupportedConstruct;
                const elem_ty = self.tctx.sliceElemType(dst.ty) orelse typeck.TY_U8;
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                if (drain) return self.replaceVecRange(.{ .kind = .agg_ptr, .ty = base_ty, .val = recv.val }, dst, src_sl, if (splice) args[1] else null, hint_ty);
                var dest = dst.val;
                var backwards: ?ValueId = null;
                if (within) {
                    const offset = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal()));
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, offset, try self.b.sub(dst.len, src_sl.len)));
                    dest = try self.b.gep(dst.val, offset, stride);
                    backwards = try self.b.cmp(.cmp_ult, src_sl.val, dest);
                } else {
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, dst.len, src_sl.len));
                }
                try self.moveBytes(dest, src_sl.val, try self.b.mul(src_sl.len, try self.b.constU64(stride)), backwards);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (!is_text and args.len == 2 and std.mem.eql(u8, meth_name, "swap")) {
                const dst = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                const idx_a = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                const idx_b = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal()));
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_a, dst.len));
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_b, dst.len));
                const layout = self.tctx.layoutOf(elem);
                if (layout.size != 0) {
                    const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
                    const pa = try self.b.gep(dst.val, idx_a, layout.size);
                    const pb = try self.b.gep(dst.val, idx_b, layout.size);
                    try self.emitCopyBytes(tmp, pa, layout.size);
                    try self.emitCopyBytes(pa, pb, layout.size);
                    try self.emitCopyBytes(pb, tmp, layout.size);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (!is_text and args.len == 0 and std.mem.eql(u8, meth_name, "reverse")) {
                const dst = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                const layout = self.tctx.layoutOf(elem);
                if (layout.size == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
                const one = try self.b.constU64(1);
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                const lo_var = self.allocVarId();
                const hi_var = self.allocVarId();
                try self.b.writeVar(lo_var, self.b.current_block, try self.b.constU64(0));
                try self.b.writeVar(hi_var, self.b.current_block, dst.len);
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const lo = try self.b.readVar(lo_var, hdr);
                const hi = try self.b.readVar(hi_var, hdr);
                const next_lo = try self.b.add(lo, one);
                try self.b.branch(try self.b.cmp(.cmp_ult, next_lo, hi), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const next_hi = try self.b.sub(hi, one);
                const left = try self.b.gep(dst.val, lo, layout.size);
                const right = try self.b.gep(dst.val, next_hi, layout.size);
                try self.emitCopyBytes(tmp, left, layout.size);
                try self.emitCopyBytes(left, right, layout.size);
                try self.emitCopyBytes(right, tmp, layout.size);
                try self.b.writeVar(lo_var, body, next_lo);
                try self.b.writeVar(hi_var, body, next_hi);
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const fill_with = std.mem.eql(u8, meth_name, "fill_with");
            if (!is_text and args.len == 1 and (fill_with or std.mem.eql(u8, meth_name, "fill"))) {
                const dst = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                if (fill_with) {
                    try self.fillRange(dst.val, elem_ty, try self.b.constU64(0), dst.len, .{ .generator = args[0] }, null);
                } else {
                    const value = try self.coercePair((try lowerArgument(self, args[0], elem_ty) orelse return self.poisonVal()), elem_ty);
                    try self.fillSlice(dst, elem_ty, if (value.kind == .agg_ptr) try self.emitSnapshot(value.val, elem_ty) else value);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (std.mem.eql(u8, meth_name, "to_vec") and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const vec = try self.newVec(elem_ty);
                try self.extendVec(vec, sl);
                return vec;
            }
            if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) {
                const outer = try self.coerceToByteSlice(recv);
                const inner_ty = self.tctx.sliceElemType(outer.ty) orelse typeck.TY_SLICE_U8;
                const inner_base = self.tctx.derefAll(inner_ty);
                const concat_str = inner_base == typeck.TY_STR or
                    (inner_base < self.tctx.types.len and self.tctx.types.items(.tag)[inner_base] == .string_ty);
                const elem_ty = self.tctx.sliceElemType(inner_ty) orelse typeck.TY_U8;
                const outer_stride = @max(@as(u32, 1), self.tctx.layoutOf(inner_ty).size);
                const vec = if (concat_str)
                    try self.newBuffer(try self.tctx.internString(self.gpa))
                else
                    try self.newVec(elem_ty);
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                const iv = self.allocVarId();
                try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const cur = try self.b.readVar(iv, hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, outer.len), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const inner_val = try self.emitLoadTyped(try self.b.gep(outer.val, cur, outer_stride), 0, inner_ty);
                try self.extendVec(vec, inner_val);
                try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return vec;
            }
        }
    }
    return @import("string_vec.zig").dispatch(self, context, recv, pointee);
}
