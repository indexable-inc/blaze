const lowerArgument = @import("../../call.zig").lowerArgument;
const root = @import("../../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const arrayEachRef = @import("../sequence.zig").arrayEachRef;
const scanBytes = @import("../sequence.zig").scanBytes;
const asciiBuffer = @import("../num_char.zig").asciiBuffer;

pub fn dispatch(self: *FnLowerer, context: @import("../dispatch.zig").Call, recv: Val, base_ty: root.TypeId, pointee: root.TypeId) anyerror!Val {
    const call_node = context.call_node;
    const recv_node = context.recv_node;
    const hint_ty = context.hint_ty;
    const initial = context.initial;
    const args = context.args;
    const is_seq = recv.kind == .slice or (base_ty < self.tctx.types.len and blk: {
        const tag = self.tctx.types.items(.tag)[base_ty];
        break :blk tag == .array or tag == .vec_ty or tag == .string_ty;
    });
    if (is_seq) {
        if (args.len == 1) {
            if (context.op == .get) return self.sliceAccess(recv, args[0], null, .optional);
            if (context.op == .get_mut) return self.sliceAccess(recv, args[0], null, .optional_mut);
            if (context.op == .get_unchecked) return self.sliceAccess(recv, args[0], null, .unchecked);
            if (context.op == .get_unchecked_mut) return self.sliceAccess(recv, args[0], null, .unchecked_mut);
        }
        const mutable_view = context.op == .as_mut;
        if (args.len == 0 and (mutable_view or context.op == .as_ref)) {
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
        const mut_ptr = context.op == .as_mut_ptr;
        if (args.len == 0 and (mut_ptr or context.op == .as_ptr)) {
            const buffer = if (mut_ptr and self.tctx.types.items(.tag)[hint_ty] == .ptr_mut) try @import("../vec.zig").refineIntegerBuffer(self, recv_node, recv, self.tctx.types.items(.a)[hint_ty], .pointer) else recv;
            const view = try self.coerceToByteSlice(buffer);
            const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, elem, mut_ptr), .val = view.val };
        }
        // BStr is a transparent view of [u8]. Borrow the buffer without
        // copying or validating UTF-8, and retain its exact byte length.
        if (args.len == 0 and context.op == .as_bstr and
            base_ty != typeck.TY_STR and self.tctx.types.items(.tag)[base_ty] != .string_ty)
        {
            const bytes = try self.coerceToByteSlice(recv);
            if (self.tctx.sliceElemType(bytes.ty) == typeck.TY_U8)
                return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
        }
        // Arrays and vectors borrow a slice for methods on [T].
        if (base_ty != typeck.TY_STR and self.tctx.types.items(.tag)[base_ty] != .string_ty) slice_impl: {
            const owner = self.ws.interner.lookup("slice") orelse break :slice_impl;
            const name = self.ws.interner.lookup(context.meth_name) orelse break :slice_impl;
            const method = self.res.lookupMethod(owner, name) orelse break :slice_impl;
            if (self.res.items.items(.file_id)[method] != self.ws.library_file) break :slice_impl;
            var view = try self.coerceToByteSlice(recv);
            const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
            const ty = try self.tctx.internSlice(self.gpa, elem);
            const sig = self.tctx.fn_sigs.get(method) orelse return error.UnknownFunction;
            const params = self.tctx.fnSigParams(sig);
            if (params.len == 0 or !params[0].is_self) break :slice_impl;
            if (params[0].self_is_mut) {
                if (recv.ty == typeck.TY_SLICE_U8) return error.UnsupportedConstruct;
                try self.requireMutablePath(initial.ty, base_ty);
                view.ty = try self.tctx.internRef(self.gpa, ty, true);
            }
            return @import("../../call/generic_call.zig").emitGenericItemCallWithReceiver(self, method, ty, view, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
        const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
        if (args.len == 0 and context.op == .is_ascii and asciiBuffer(self, recv.ty))
            return scanBytes(self, try self.coerceToByteSlice(try self.loadThroughRefs(recv)), null);
        if (args.len == 2 and context.op == .replace_range and self.tctx.types.items(.tag)[base_ty] == .string_ty) {
            try self.requireMutablePath(initial.ty, base_ty);
            const string = try self.loadThroughRefs(recv);
            const removed = try self.sliceAccess(string, args[0], null, .checked);
            return self.replaceVecRange(string, try self.coerceToByteSlice(string), removed, args[1], typeck.TY_VOID);
        }
        if (!is_text and args.len == 1 and context.op == .contains) {
            const seq = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
            const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
            const arg = (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, elem, false)) orelse return self.poisonVal());
            // Generic equality peels thin borrows and preserves fat string views.
            return self.sequenceContains(seq, elem, arg);
        }
        const flatten_mut = context.op == .as_flattened_mut;
        if (!is_text and args.len == 0 and (flatten_mut or context.op == .as_flattened)) {
            const rows = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
            const row = self.tctx.sliceElemType(rows.ty) orelse return error.UnsupportedConstruct;
            if (self.tctx.types.items(.tag)[row] != .array) return error.UnsupportedConstruct;
            const flat = try self.tctx.internSlice(self.gpa, self.tctx.types.items(.a)[row]);
            return .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, flat, flatten_mut), .val = rows.val, .len = try self.b.mul(rows.len, try self.b.constU64(self.tctx.types.items(.b)[row])) };
        }
        const rfind = is_text and context.op == .rfind;
        const rsplit_once = is_text and context.op == .rsplit_once;
        const backward = rfind or rsplit_once;
        const split_once = rsplit_once or (is_text and context.op == .split_once);
        const find_index = rfind or (is_text and context.op == .find);
        const search = split_once or find_index or (is_text and context.op == .contains);
        const strip_suffix = context.op == .strip_suffix;
        const strip = strip_suffix or context.op == .strip_prefix;
        const suffix = strip_suffix or context.op == .ends_with;
        if (args.len == 1 and (search or strip or suffix or context.op == .starts_with)) {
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
            if (is_text and context.op == .contains and pattern_ty < self.tctx.types.len and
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
        const each_mut = context.op == .each_mut;
        if (args.len == 0 and (each_mut or context.op == .each_ref) and self.tctx.types.items(.tag)[base_ty] == .array) {
            if (each_mut) try self.requireMutablePath(initial.ty, base_ty);
            return arrayEachRef(self, recv, base_ty, each_mut);
        }

        const as_chunks = context.op == .as_chunks;
        const last_chunk = context.op == .split_last_chunk;
        const chunked = as_chunks or last_chunk or context.op == .split_first_chunk;
        const first_mut = context.op == .split_first_mut;
        const last_mut = context.op == .split_last_mut;
        const split_last = last_chunk or last_mut or context.op == .split_last;
        if (!is_text and args.len == 0 and (chunked or split_last or first_mut or context.op == .split_first)) {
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
        const checked_mut = context.op == .split_at_mut_checked;
        const split_mut = checked_mut or context.op == .split_at_mut;
        const checked = checked_mut or context.op == .split_at_checked;
        if (args.len == 1 and (!is_text or !split_mut) and (checked or split_mut or context.op == .split_at)) {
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
        const within = !is_text and args.len == 2 and context.op == .copy_within;
        const splice = args.len == 2 and context.op == .splice;
        const drain = (splice or (args.len == 1 and context.op == .drain)) and
            base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
        if (drain or within or (context.op == .copy_from_slice and args.len == 1)) {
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
        if (!is_text and args.len == 2 and context.op == .swap) {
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
                try @import("../ordering.zig").emitSwapBytes(self, pa, pb, tmp, layout.size);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (!is_text and args.len == 0 and context.op == .reverse) {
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
            try @import("../ordering.zig").emitSwapBytes(self, left, right, tmp, layout.size);
            try self.b.writeVar(lo_var, body, next_lo);
            try self.b.writeVar(hi_var, body, next_hi);
            try self.b.jump(hdr);
            try self.b.sealBlock(hdr);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const fill_with = context.op == .fill_with;
        if (!is_text and args.len == 1 and (fill_with or context.op == .fill)) {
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
        if (context.op == .to_vec and args.len == 0) {
            const sl = try self.coerceToByteSlice(recv);
            const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
            const vec = try self.newVec(elem_ty);
            try self.extendVec(vec, sl);
            return vec;
        }
        if (context.op == .concat and args.len == 0) {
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
    return @import("../string_vec.zig").dispatch(self, context, recv, pointee);
}
