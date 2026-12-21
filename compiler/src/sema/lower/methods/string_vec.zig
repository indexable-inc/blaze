const lowerOwnedArgument = @import("../call/construct.zig").lowerOwnedArgument;
const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const TypeId = root.TypeId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const TrimPattern = @import("sequence.zig").TrimPattern;
const asciiBuffer = @import("num_char.zig").asciiBuffer;
const asciiBytes = @import("num_char.zig").asciiBytes;
const invokeCombinatorCallable = @import("option_result.zig").invokeCombinatorCallable;

// Decode WTF-8 directly so lone surrogate code units survive OsStr round trips.
pub fn encodeWide(self: *FnLowerer, recv: Val) anyerror!Val {
    return self.vecIntoIter(try wideBuffer(self, recv), typeck.TY_U16);
}

pub fn wideBuffer(self: *FnLowerer, recv: Val) anyerror!Val {
    const bytes = try self.coerceToByteSlice(recv);
    const units = try self.newVec(typeck.TY_U16);
    const b = &self.b;
    const pos = self.allocVarId();
    const check = try b.createBlock();
    const body = try b.createBlock();
    const pair = try b.createBlock();
    const last = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(pos, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(pos, check);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const scalar = try self.readScalarAt(try b.gep(bytes.val, i, 1));
    const cp = scalar.ch.val;
    const bmp = try b.cmp(.cmp_ult, cp, try b.constU64(0x10000));
    try b.branch(bmp, last, pair);
    b.switchToBlock(pair);
    try b.sealBlock(pair);
    const high = try b.add(try b.constU64(0xd7c0), try b.lsr(cp, try b.constU64(10)));
    try self.pushVec(units, .{ .kind = .scalar, .ty = typeck.TY_U16, .val = high });
    try b.jump(last);
    b.switchToBlock(last);
    try b.sealBlock(last);
    const low = try b.bitOr(try b.constU64(0xdc00), try b.bitAnd(cp, try b.constU64(0x3ff)));
    try self.pushVec(units, .{ .kind = .scalar, .ty = typeck.TY_U16, .val = try b.select(.u64, bmp, cp, low) });
    try b.writeVar(pos, b.current_block, try b.add(i, scalar.width));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return units;
}

pub fn dispatch(self: *FnLowerer, context: @import("dispatch.zig").Call, current: Val, pointee: TypeId) anyerror!Val {
    var recv = current;
    const recv_node = context.recv_node;
    const meth_name = context.meth_name;
    const hint_ty = context.hint_ty;
    const recv_lv = context.recv_lv;
    const args = context.args;

    // 1. Built-in slice / `&str` methods: `.len()`, `.is_empty()`, `.as_bytes()`, `.get(i)`, `.last()`, `.parse::<u32>()`.
    // Borrowed OsStr uses the str view and exposes its Unix bytes unchanged.
    const as_bytes = args.len == 0 and (std.mem.eql(u8, meth_name, "as_bytes") or
        (self.tctx.derefAll(recv.ty) == typeck.TY_STR and std.mem.eql(u8, meth_name, "as_encoded_bytes")));
    if (recv.kind == .scalar and self.tctx.isFatSlice(pointee) and args.len == 0 and
        (std.mem.eql(u8, meth_name, "len") or as_bytes))
        recv = try self.emitLoadTyped(recv.val, 0, pointee);
    if (recv.kind == .slice) {
        if (std.mem.eql(u8, meth_name, "len")) {
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = recv.len };
        }
        if (std.mem.eql(u8, meth_name, "is_empty")) {
            const z = try self.b.constU64(0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.len, z) };
        }
        if (as_bytes) {
            return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = recv.val, .len = recv.len };
        }
        if (std.mem.eql(u8, meth_name, "last") and args.len == 0) {
            const elem_ty = self.tctx.sliceElemType(recv.ty) orelse typeck.TY_U8;
            const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
            const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, false);
            const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
            const z = try self.b.constU64(0);
            const one = try self.b.constU64(1);
            const has_any = try self.b.cmp(.cmp_ne, recv.len, z);
            const last_idx = try self.b.sub(recv.len, one);
            const elem_ptr = try self.b.gep(recv.val, last_idx, elem_sz);
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, has_any, 0);
            try self.b.store64(slot, elem_ptr, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
    }

    // 2. Integer methods: `.checked_add(rhs)` -> `Option<T>`!
    if (self.tctx.isInt(recv.ty) and std.mem.eql(u8, meth_name, "checked_add") and args.len == 1) {
        const a_v = try self.toScalar(recv);
        const b_v = try self.toScalar((try lowerArgument(self, args[0], recv.ty) orelse return self.poisonVal()));
        const sum = try self.b.add(a_v, b_v);
        const no_wrap = try self.b.cmp(.cmp_ule, a_v, sum);
        const opt_ty = try self.tctx.internOption(self.gpa, recv.ty);
        const slot = try self.emitEntryAlloca(16, 8);
        try self.b.store64(slot, no_wrap, 0);
        try self.b.store64(slot, sum, 8);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    const deref_ty = self.tctx.derefAll(recv.ty);
    const string = deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .string_ty;
    const text = string or deref_ty == typeck.TY_STR;
    if (args.len == 0 and text and (std.mem.eql(u8, meth_name, "encode_wide") or std.mem.eql(u8, meth_name, "encode_utf16")))
        return encodeWide(self, recv);
    const lower_ascii = std.mem.eql(u8, meth_name, "to_ascii_lowercase");
    if (args.len == 0 and (lower_ascii or std.mem.eql(u8, meth_name, "to_ascii_uppercase") or
        (text and std.mem.eql(u8, meth_name, "to_uppercase"))) and asciiBuffer(self, recv.ty))
        return asciiBytes(self, recv, lower_ascii, null, text);
    if (args.len == 1 and std.mem.eql(u8, meth_name, "eq_ignore_ascii_case") and asciiBuffer(self, recv.ty)) {
        const rhs = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        if (!asciiBuffer(self, rhs.ty)) return error.UnsupportedConstruct;
        return asciiBytes(self, recv, true, try self.coerceToByteSlice(rhs), text);
    }
    if (deref_ty == typeck.TY_STR and args.len == 0 and std.mem.eql(u8, meth_name, "as_ref") and (hint_ty == typeck.TY_ERROR or self.tctx.derefAll(hint_ty) == typeck.TY_STR)) return self.loadThroughRefs(recv);
    if (deref_ty == typeck.TY_CHAR and args.len == 1 and
        (std.mem.eql(u8, meth_name, "is_digit") or std.mem.eql(u8, meth_name, "to_digit")))
    {
        const ch = try self.loadThroughRefs(recv);
        const radix = (try lowerArgument(self, args[0], typeck.TY_U32) orelse return self.poisonVal());
        if (radix.ty != typeck.TY_U32) return error.UnsupportedConstruct;
        try self.emitBoundsCheck(try self.scalarRange(radix.val, 2, 36));
        const digit = try self.radixDigit(ch.val, radix.val);
        const valid = try self.b.cmp(.cmp_ult, digit, radix.val);
        if (std.mem.eql(u8, meth_name, "to_digit"))
            return self.scalarOption(typeck.TY_U32, digit, valid);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = valid };
    }
    const escape_debug = deref_ty == typeck.TY_CHAR and std.mem.eql(u8, meth_name, "escape_debug");
    if (string or deref_ty == typeck.TY_STR or escape_debug) {
        if (args.len == 0 and (escape_debug or std.mem.eql(u8, meth_name, "chars") or std.mem.eql(u8, meth_name, "char_indices"))) {
            const sl = if (escape_debug) try debugScalarBytes(self, (try self.loadThroughRefs(recv)).val) else try self.coerceToByteSlice(recv);
            const out = try self.emitEntryAlloca(24, 8);
            try self.b.store64(out, sl.val, 0);
            try self.b.store64(out, sl.len, 8);
            try self.b.store64(out, try self.b.constU64(0), 16);
            const cursor_ty = if (std.mem.eql(u8, meth_name, "char_indices"))
                try self.tctx.internCharIndices(self.gpa, self.ws)
            else
                try self.tctx.internChars(self.gpa, self.ws);
            return .{ .kind = .agg_ptr, .ty = cursor_ty, .val = out };
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "to_lowercase"))
            return self.transformBytes(.lowercase, recv);
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "repeat") and
        (text or recv.kind == .slice or (deref_ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[deref_ty] == .array or self.tctx.types.items(.tag)[deref_ty] == .vec_ty))))
    {
        const sl = try self.coerceToByteSlice(recv);
        const elem = if (text) typeck.TY_U8 else self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
        const n = try self.toScalar(try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal());
        const out = try self.emitEntryAlloca(24, 8);
        // The repeat helper checks allocation overflow and counts bytes. Vec headers count elements.
        const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
        const bytes = try self.b.mul(sl.len, stride);
        _ = try self.b.call(try self.helper(.repeat), .void, &.{ out, sl.val, bytes, n });
        if (!text) {
            try self.b.store64(out, try self.b.mul(sl.len, n), 8);
            try self.b.store64(out, try self.b.udiv(try self.b.load64(out, 16), stride), 16);
        }
        const ty = if (text) try self.tctx.internString(self.gpa) else try self.tctx.internVec(self.gpa, elem);
        return .{ .kind = .agg_ptr, .ty = ty, .val = out };
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "borrow")) {
        if (recv.kind == .slice or deref_ty != recv.ty) return recv;
        if (recv_lv) |lv| return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, lv.ty, false), .val = lv.ptr };
        return self.referenceValue(recv, false);
    }
    const mutable_slice = std.mem.eql(u8, meth_name, "as_mut_slice");
    if (args.len == 0 and (mutable_slice or std.mem.eql(u8, meth_name, "as_slice")) and
        (recv.kind == .slice or string or (deref_ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[deref_ty] == .array or self.tctx.types.items(.tag)[deref_ty] == .vec_ty))))
    {
        var view = try self.coerceToByteSlice(recv);
        const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
        view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable_slice);
        return view;
    }
    if (string or deref_ty == typeck.TY_STR) {
        const whitespace = args.len == 0;
        const both = std.mem.eql(u8, meth_name, if (whitespace) "trim" else "trim_matches");
        const left = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_start" else "trim_start_matches");
        const right = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_end" else "trim_end_matches");
        if (args.len <= 1 and (left or right)) {
            var view = try self.coerceToByteSlice(recv);
            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const pattern = if (whitespace) null else (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            if (pattern) |arg| {
                if (arg.ty != typeck.TY_CHAR) {
                    const ty = self.tctx.derefAll(arg.ty);
                    if (ty >= self.tctx.types.len) return error.UnsupportedConstruct;
                    const tag = self.tctx.types.items(.tag)[ty];
                    const pat: TrimPattern = if (ty == typeck.TY_STR or tag == .string_ty)
                        .{ .substring = try self.coerceToByteSlice(arg) }
                    else if (self.tctx.sliceElemType(arg.ty) == typeck.TY_CHAR or (tag == .array and self.bufferElem(ty) == typeck.TY_CHAR))
                        .{ .chars = try self.coerceToByteSlice(arg) }
                    else if (tag == .closure_ty)
                        .{ .predicate = arg }
                    else
                        return error.UnsupportedConstruct;
                    if (left) try self.trimPattern(&view, pat, false);
                    if (right) try self.trimPattern(&view, pat, true);
                    return view;
                }
            }
            const boundary = try self.helper(.str_boundary);
            const ch = if (pattern) |arg| try self.toScalar(arg) else try self.b.constU64(0);
            if (left) {
                const offset = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 0 else 3), ch });
                view.val = try self.b.add(view.val, offset);
                view.len = try self.b.sub(view.len, offset);
            }
            if (right) view.len = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 2 else 4), ch });
            return view;
        }
        if (args.len == 2 and std.mem.eql(u8, meth_name, "replace")) {
            const source = try self.coerceToByteSlice(recv);
            const pattern = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const pat = if (pattern.ty == typeck.TY_CHAR)
                try self.charBytes(try self.toScalar(pattern))
            else
                try self.coerceToByteSlice(pattern);
            const repl = try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
            const out = try self.emitEntryAlloca(24, 8);
            _ = try self.b.call(try self.helper(.replace_str), .void, &.{ out, source.val, source.len, pat.val, pat.len, repl.val, repl.len });
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = out };
        }
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "join") and deref_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_ty];
        const elem = if (tag == .vec_ty or tag == .array) self.bufferElem(deref_ty) else self.tctx.sliceElemType(recv.ty) orelse typeck.TY_ERROR;
        if (elem == try self.tctx.internString(self.gpa) or elem == try self.tctx.internRef(self.gpa, typeck.TY_STR, false))
            return self.joinStrings(recv, elem, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), try self.tctx.internString(self.gpa));

        const byte_items = elem < self.tctx.types.len and switch (self.tctx.types.items(.tag)[elem]) {
            .vec_ty, .cow_ty => self.tctx.types.items(.a)[elem] == typeck.TY_U8 and self.tctx.types.items(.b)[elem] == 0,
            else => self.tctx.sliceElemType(elem) == typeck.TY_U8 and self.tctx.derefAll(elem) != typeck.TY_STR,
        };
        if (byte_items) {
            var sep = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            if (sep.ty == typeck.TY_U8 or sep.ty == try self.tctx.internRef(self.gpa, typeck.TY_U8, false)) {
                var ptr = sep.val;
                if (sep.ty == typeck.TY_U8) {
                    ptr = try self.emitEntryAlloca(1, 1);
                    try self.b.store8(ptr, sep.val, 0);
                }
                sep = .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = try self.b.constU64(1) };
            } else {
                const base = self.tctx.derefAll(sep.ty);
                const array = base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .array and self.bufferElem(base) == typeck.TY_U8;
                if (!array and (sep.kind != .slice or self.tctx.sliceElemType(sep.ty) != typeck.TY_U8 or base == typeck.TY_STR)) return error.UnsupportedConstruct;
            }
            return self.joinStrings(recv, elem, sep, try self.tctx.internVec(self.gpa, typeck.TY_U8));
        }
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "escape_bytes")) return self.transformBytes(.bstr_escape, recv);
    if (args.len == 0 and (string or recv.kind == .slice)) {
        const owned = std.mem.eql(u8, meth_name, "to_owned");
        if ((string or deref_ty == typeck.TY_STR) and (owned or std.mem.eql(u8, meth_name, "to_string")))
            return self.copyBuffer(try self.tctx.internString(self.gpa), recv);
        if (owned) {
            const elem = self.tctx.sliceElemType(recv.ty) orelse return error.UnsupportedConstruct;
            return self.copyBuffer(try self.tctx.internVec(self.gpa, elem), recv);
        }
    }
    if (string or (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .vec_ty and !self.isDeque(deref_ty))) {
        const elem = self.bufferElem(deref_ty);
        if (args.len == 0 and std.mem.eql(u8, meth_name, if (string) "into_boxed_str" else "into_boxed_slice")) {
            try self.consumeLocal(recv_node, .move);
            return self.boxSlice(recv, "Box", typeck.TY_ERROR);
        }
        if (!string and args.len == 0 and std.mem.eql(u8, meth_name, "spare_capacity_mut")) {
            const len = try self.b.load64(recv.val, 8);
            const spare = try self.tctx.internSlice(self.gpa, try self.tctx.internMaybeUninit(self.gpa, elem));
            return .{
                .kind = .slice,
                .ty = try self.tctx.internRef(self.gpa, spare, true),
                .val = try self.b.gep(try self.b.load64(recv.val, 0), len, @max(1, self.tctx.layoutOf(elem).size)),
                .len = try self.b.sub(try self.b.load64(recv.val, 16), len),
            };
        }
        if (!string and args.len == 2 and self.tctx.types.items(.b)[deref_ty] == 0 and
            (std.mem.eql(u8, meth_name, "resize") or std.mem.eql(u8, meth_name, "resize_with")))
        {
            const n = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const seed: ?Val = if (std.mem.eql(u8, meth_name, "resize")) (try lowerOwnedArgument(self, args[1], elem) orelse return self.poisonVal()) else null;
            const inferred = if (seed) |value| value.ty else elem;
            const dest = if (self.refinesVecElem(elem, inferred)) try self.inferVecReceiver(recv_node, recv, inferred) else recv;
            const item_ty = self.bufferElem(self.tctx.derefAll(dest.ty));
            if (item_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            try self.resizeVec(dest, item_ty, n, args[1], seed);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (!string and args.len == 2 and std.mem.eql(u8, meth_name, "insert")) {
            const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const input = (try lowerOwnedArgument(self, args[1], elem) orelse return self.poisonVal());
            const vec = if (self.refinesVecElem(elem, input.ty)) try self.inferVecReceiver(recv_node, recv, input.ty) else recv;
            const item_ty = self.bufferElem(self.tctx.derefAll(vec.ty));
            if (item_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const len = try self.b.load64(vec.val, 8);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, idx, len));
            // Both reallocation and shifting can invalidate an argument borrowed from this Vec.
            const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, item_ty) else input;
            const one = try self.b.constU64(1);
            const stride = try self.reserveVec(vec, item_ty, one);
            const gap = try self.b.gep(try self.b.load64(vec.val, 0), idx, @max(1, self.tctx.layoutOf(item_ty).size));
            const tail_bytes = try self.b.mul(try self.b.sub(len, idx), stride);
            try self.moveBytes(try self.b.add(gap, stride), gap, tail_bytes, one);
            try self.emitStoreTyped(gap, 0, item_ty, value);
            try self.b.store64(vec.val, try self.b.add(len, one), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, meth_name, "push") and args.len == 1) {
            const value = (try lowerArgument(self, args[0], elem) orelse return self.poisonVal());
            if (!string) try self.consumeLocal(args[0], .move);
            if (!string and self.refinesVecElem(elem, value.ty)) {
                try self.pushVec(try self.inferVecReceiver(recv_node, recv, value.ty), value);
            } else if (string and (value.kind == .slice or self.tctx.derefAll(value.ty) == deref_ty)) {
                try self.pathPush(.{ .kind = .agg_ptr, .val = recv.val, .ty = deref_ty }, value);
            } else if (string and value.ty != typeck.TY_U8) {
                try self.pushChar(recv, try self.toScalar(value));
            } else try self.pushVec(recv, value);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (!string and args.len == 1 and std.mem.eql(u8, meth_name, "append")) {
            const other = (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, deref_ty, true)) orelse return self.poisonVal());
            const other_ty = self.tctx.derefAll(other.ty);
            if (self.tctx.types.items(.tag)[other_ty] != .vec_ty) return error.UnsupportedConstruct;
            const source_elem = self.bufferElem(other_ty);
            const dest = if (self.refinesVecElem(elem, source_elem)) try self.inferVecReceiver(recv_node, recv, source_elem) else recv;
            if (self.bufferElem(dest.ty) != source_elem) return error.UnsupportedConstruct;
            try self.extendBuffer(dest, .{ .kind = .agg_ptr, .ty = other_ty, .val = other.val }, .move);
            try self.b.store64(other.val, try self.b.constU64(0), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const try_exact = std.mem.eql(u8, meth_name, "try_reserve_exact");
        const try_reserve = std.mem.eql(u8, meth_name, "try_reserve");
        const exact = try_exact or std.mem.eql(u8, meth_name, "reserve_exact");
        const reserve = try_reserve or std.mem.eql(u8, meth_name, "reserve");
        if ((args.len == 1 and (exact or reserve or std.mem.eql(u8, meth_name, "shrink_to"))) or
            (args.len == 0 and std.mem.eql(u8, meth_name, "shrink_to_fit")))
        {
            const amount = if (args.len == 0) try self.b.constU64(0) else try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            if (FnLowerer.typeHasUnknown(self.tctx, elem)) {
                if (reserve or exact) {
                    const i = self.localIndex(try self.localPathSym(recv_node)) orelse return error.UnsupportedConstruct;
                    if (self.locals.items[i].pending_stride != null) return error.UnsupportedConstruct;
                    self.locals.items[i].pending_stride = .{ .reserve = try self.reserveVec(recv, elem, amount) };
                }
            } else if (reserve) {
                _ = try self.reserveVec(recv, elem, amount);
            } else try self.changeVecCapacity(recv, amount, exact);
            if (try_exact or try_reserve) {
                const result = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty and self.tctx.types.items(.a)[hint_ty] == typeck.TY_VOID)
                    hint_ty
                else
                    try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_VOID);
                return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if ((std.mem.eql(u8, meth_name, "extend_from_slice") or std.mem.eql(u8, meth_name, "push_str")) and args.len == 1) {
            const source = if (elem == typeck.TY_ERROR)
                (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())
            else
                (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false)) orelse return self.poisonVal());
            if (elem == typeck.TY_ERROR) {
                const slice = try self.coerceToByteSlice(source);
                const inferred = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
                try self.extendVec(try self.inferVecReceiver(recv_node, recv, inferred), slice);
            } else {
                try self.extendVec(recv, source);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, meth_name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
        if (args.len == 0 and std.mem.eql(u8, meth_name, "capacity")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 16) };
        if (std.mem.eql(u8, meth_name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
        if (std.mem.eql(u8, meth_name, "as_bytes")) return self.coerceToByteSlice(recv);
        if (std.mem.eql(u8, meth_name, "pop") and args.len == 0) {
            const len = try self.b.load64(recv.val, 8);
            const opt_ty = try self.tctx.internOption(self.gpa, elem);
            const layout = self.tctx.layoutOf(opt_ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            const has = try self.b.cmp(.cmp_ne, len, try self.b.constU64(0));
            try self.b.store64(slot, has, 0);
            const some_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(has, some_blk, done_blk);
            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            const new_len = try self.b.sub(len, try self.b.constU64(1));
            try self.b.store64(recv.val, new_len, 8);
            const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const elem_v = try self.emitLoadTyped(try self.b.gep(try self.b.load64(recv.val, 0), new_len, stride), 0, elem);
            try self.emitStoreTyped(slot, 8, elem, elem_v);
            try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (!string and args.len == 1 and (std.mem.eql(u8, meth_name, "remove") or std.mem.eql(u8, meth_name, "swap_remove"))) {
            const is_swap_rm = std.mem.eql(u8, meth_name, "swap_remove");
            const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx, len));
            const data = try self.b.load64(recv.val, 0);
            const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const removed = try self.emitSnapshot(try self.b.gep(data, idx, stride), elem);
            const new_len = try self.b.sub(len, try self.b.constU64(1));
            if (is_swap_rm) {
                const move_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ult, idx, new_len), move_blk, done_blk);
                self.b.switchToBlock(move_blk);
                try self.b.sealBlock(move_blk);
                try self.emitCopyBytes(try self.b.gep(data, idx, stride), try self.b.gep(data, new_len, stride), stride);
                try self.b.jump(done_blk);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
            } else {
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const iv = self.allocVarId();
                try self.b.writeVar(iv, self.b.current_block, idx);
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const cur = try self.b.readVar(iv, hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, new_len), body, done_blk);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const next_i = try self.b.add(cur, try self.b.constU64(1));
                try self.emitCopyBytes(try self.b.gep(data, cur, stride), try self.b.gep(data, next_i, stride), stride);
                try self.b.writeVar(iv, body, next_i);
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
            }
            try self.b.store64(recv.val, new_len, 8);
            return removed;
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "split_off")) {
            const at = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            const tail = try self.sliceAccess(recv, parser.null_node, .{ .pair = .{ at, len } }, .checked);
            const result = try self.moveBuffer(deref_ty, tail);
            try self.b.store64(recv.val, at, 8);
            return result;
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "truncate")) {
            const new_len = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            const clamped = try self.b.select(.u64, try self.b.cmp(.cmp_ult, new_len, len), new_len, len);
            try self.truncateVec(recv, elem, len, clamped);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (string and std.mem.eql(u8, meth_name, "as_str")) {
            var bytes = try self.coerceToByteSlice(recv);
            bytes.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            return bytes;
        }
        if (string and args.len == 0 and std.mem.eql(u8, meth_name, "into_bytes")) {
            try self.consumeLocal(recv_node, .move);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = recv.val };
        }
        if (string and args.len == 0 and std.mem.eql(u8, meth_name, "as_mut_vec")) {
            const vec_u8 = try self.tctx.internVec(self.gpa, typeck.TY_U8);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, vec_u8, true), .val = recv.val };
        }
        if (std.mem.eql(u8, meth_name, "clear")) {
            try self.truncateVec(recv, elem, try self.b.load64(recv.val, 8), try self.b.constU64(0));
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
    }

    // 4. Built-in array `.len()` / `.is_empty()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .array) {
        const arr_len = self.tctx.types.items(.b)[deref_ty];
        if (std.mem.eql(u8, meth_name, "len")) {
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(arr_len) };
        }
        if (std.mem.eql(u8, meth_name, "is_empty")) {
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(if (arr_len == 0) 1 else 0) };
        }
    }

    // Option and Result share a tag followed by a single payload slot.
    if (args.len == 0 and deref_ty < self.tctx.types.len) {
        const project_mut = std.mem.eql(u8, meth_name, "as_deref_mut");
        const project = project_mut or std.mem.eql(u8, meth_name, "as_deref");
        const is_mut = project_mut or std.mem.eql(u8, meth_name, "as_mut");
        const variant = self.tctx.types.items(.tag)[deref_ty];
        if ((project or is_mut or std.mem.eql(u8, meth_name, "as_ref")) and (variant == .option_ty or variant == .result_ty)) {
            const option = variant == .option_ty;
            const src_ptr = (try self.loadThroughRefs(recv)).val;
            const tag = try self.b.load64(src_ptr, 0);
            const payload = try self.b.gep(src_ptr, try self.b.constU64(8), 1);
            const inner = self.tctx.types.items(.a)[deref_ty];
            const other = if (project) try self.b.createBlock() else null;
            const view = if (other) |inactive| blk: {
                // Only Some (1) and Ok (0) have a live T.
                const active = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(@intFromBool(option))), active, inactive);
                self.b.switchToBlock(active);
                try self.b.sealBlock(active);
                break :blk try self.derefPayload(payload, inner, is_mut);
            } else Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, is_mut), .val = payload };
            const out_ty = if (option)
                try self.tctx.internOption(self.gpa, view.ty)
            else
                try self.tctx.internResult(self.gpa, view.ty, try self.tctx.internRef(self.gpa, self.tctx.types.items(.b)[deref_ty], is_mut));
            const layout = self.tctx.layoutOf(out_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 8, view.ty, view);
            if (other) |inactive| {
                const done = try self.b.createBlock();
                try self.b.jump(done);
                self.b.switchToBlock(inactive);
                try self.b.sealBlock(inactive);
                if (!option) try self.b.store64(slot, payload, 8);
                try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
            }
            try self.b.store64(slot, tag, 0);
            return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
        }
    }

    if (deref_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_ty];
        if (tag == .option_ty or tag == .result_ty) {
            const inspect_err = tag == .result_ty and std.mem.eql(u8, meth_name, "inspect_err");
            if (args.len == 1 and (inspect_err or std.mem.eql(u8, meth_name, "inspect"))) {
                try self.consumeLocal(recv_node, .move);
                const value = try self.emitSnapshot((try self.loadThroughRefs(recv)).val, deref_ty);
                const payload = if (inspect_err) self.tctx.types.items(.b)[deref_ty] else self.tctx.types.items(.a)[deref_ty];
                const active = try self.b.cmp(if (inspect_err or tag == .option_ty) .cmp_ne else .cmp_eq, try self.b.load64(value.val, 0), try self.b.constU64(0));
                const visit = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.branch(active, visit, done);
                self.b.switchToBlock(visit);
                try self.b.sealBlock(visit);
                _ = try invokeCombinatorCallable(self, args[0], .{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, payload, false),
                    .val = try self.b.gep(value.val, try self.b.constU64(8), 1),
                }, typeck.TY_VOID);
                if (!self.isTerminated()) try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return value;
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "unwrap_or")) {
                try self.consumeLocal(recv_node, .move);
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .{ .eager = args[0] });
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "unwrap_or_else")) {
                try self.consumeLocal(recv_node, .move);
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .{ .lazy = args[0] });
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "unwrap_or_default")) {
                try self.consumeLocal(recv_node, .move);
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .default);
            }
        }
    }
    return @import("variants_lookup.zig").dispatch(self, context, recv, deref_ty, string);
}

// Store short escapes inline in fixed-width records, with the length first.
// The chars cursor consumes UTF-8, so ordinary scalars need no extra decoding.
fn debugScalarBytes(self: *FnLowerer, ch: root.ValueId) !Val {
    const table = comptime blk: {
        @setEvalBranchQuota(100000);
        var data: [161 * 8]u8 = @splat(0);
        for (0..161) |c| {
            const text: []const u8 = switch (c) {
                0 => "\\0",
                '\n' => "\\n",
                '\r' => "\\r",
                '\t' => "\\t",
                '\\', '\'', '"' => &.{ '\\', c },
                else => if (c < 32 or c >= 127) std.fmt.comptimePrint("\\u{{{x}}}", .{c}) else &.{c},
            };
            data[c * 8] = text.len;
            @memcpy(data[c * 8 + 1 ..][0..text.len], text);
        }
        break :blk data;
    };
    const bytes = try self.literalBytes(&table, typeck.TY_SLICE_U8);
    const b = &self.b;
    const small = try b.cmp(.cmp_ult, ch, try b.constU64(table.len / 8));
    const row = try b.gep(bytes.val, try b.select(.u64, small, ch, try b.constU64(0)), 8);
    var raw = try self.charBytes(ch);
    raw.val = try b.select(.u64, small, try b.add(row, try b.constU64(1)), raw.val);
    raw.len = try b.select(.u64, small, try b.load8(row, 0), raw.len);
    return raw;
}
