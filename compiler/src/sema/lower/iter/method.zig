const registry = @import("../call/registry.zig");
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const VarId = root.VarId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const IterSpec = @import("state.zig").IterSpec;
const Consumer = @import("state.zig").Consumer;
const remainingItems = @import("adapters.zig").remainingItems;
const exactLength = @import("adapters.zig").exactLength;
const IterCmp = @import("adapters.zig").IterCmp;
const chainRangeHint = @import("adapters.zig").chainRangeHint;

fn unitStride(self: *FnLowerer, spec: IterSpec) bool {
    if (!spec.indexedElements() or spec.cycle) return false;
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) switch (self.adapters.items[id].op) {
        .copy, .map => {},
        .step, .zip, .filter, .take_while, .skip_while, .filter_map, .skip, .take, .enumerate => return false,
    };
    return true;
}

fn checkReverse(self: *FnLowerer, spec: IterSpec) !void {
    if (spec.cycle or spec.flat_map != null or (spec.mode != .elements and spec.mode != .chunks and spec.mode != .windows)) return error.UnsupportedConstruct;
    switch (spec.builtin) {
        .none, .custom, .chars, .char_indices, .chain => {},
        .peekable, .local_peek, .repeat, .repeat_with, .from_fn, .directory, .dyn_iter, .argv, .causes, .path_ancestors, .buf_lines => return error.UnsupportedConstruct,
    }
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) switch (self.adapters.items[id].op) {
        .skip, .take, .take_while, .skip_while => return error.UnsupportedConstruct,
        .step, .zip, .map, .filter, .filter_map, .copy, .enumerate => {},
    };
}

fn iteratorToken(self: *FnLowerer, ty: TypeId) ?ValueId {
    const tc = self.tctx;
    if (ty >= tc.types.len or tc.types.items(.tag)[ty] != .tuple or tc.types.items(.b)[ty] != 1) return null;
    const field = tc.extra_types.items[tc.types.items(.a)[ty]];
    if (tc.types.items(.tag)[field] != .ptr_const) return null;
    const token = tc.types.items(.a)[field];
    if (self.tctx.types.items(.tag)[token] != .array) return null;
    if (self.tctx.types.items(.a)[token] != typeck.TY_VOID) return null;
    return self.tctx.types.items(.b)[token];
}

pub fn recoverIterator(self: *FnLowerer, ty: TypeId) ?IterSpec {
    const local = self.iterators.get(iteratorToken(self, ty) orelse return null) orelse return null;
    return if (local.handle_ty == ty) local else null;
}

// An opaque iterator may carry SSA counters and adapter descriptors local to
// its producer. Lower the producer in the caller so that identity survives.
pub fn returnedIterator(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8) anyerror!?Val {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const sym = self.ws.interner.lookup(name) orelse return null;
    const method = self.lookupReceiverMethod(ty, owner, sym) orelse return null;
    const fi = self.res.items.items(.file_id)[method];
    const tree = &self.ws.files.items(.ast)[fi];
    const info = tree.fnInfo(self.res.items.items(.ast_node)[method]);
    if (info.body == parser.null_node or info.params.len != 1 or info.ret_ty == parser.null_node or
        tree.nodes.items(.tag)[info.ret_ty] != .ty_impl_trait or !self.takesReceiver(method)) return null;
    const bound = tree.nodes.items(.lhs)[info.ret_ty];
    if (bound == parser.null_node or tree.nodes.items(.tag)[bound] != .ty_path) return null;
    var token = tree.nodes.items(.lhs)[bound];
    while (token < tree.nodes.items(.rhs)[bound]) : (token += 1) {
        const part = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], token);
        if (std.mem.eql(u8, part, "<")) return null;
        if (std.mem.eql(u8, part, "Iterator") or std.mem.eql(u8, part, "ExactSizeIterator")) break;
    } else return null;
    var spec = try root.resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), true);
    var receiver = recv;
    if (spec.params[0].self_is_ref and recv.ty == ty) {
        if (recv.kind != .agg_ptr) return null;
        receiver = .{ .kind = .scalar, .ty = spec.params[0].ty, .val = recv.val };
    }
    spec.ret_ty = typeck.TY_ERROR;
    return try self.inlineIteratorCall(&spec, receiver, &.{});
}

fn rangeEndpointType(self: *FnLowerer, arg: NodeIndex) ?TypeId {
    const tree = self.ast();
    const tags = tree.nodes.items(.tag);
    const lhs = tree.nodes.items(.lhs);
    const toks = tree.nodes.items(.main_tok);
    // Method calls are emitted immediately after their final argument.
    const call = arg + 1;
    if (call >= tags.len or tags[call] != .expr_method_call) return null;
    const args = tree.methodCallArgs(call);
    if (args.len != 1 or args[0] != arg) return null;
    var range = lhs[call];
    while (tags[range] == .expr_paren) range = lhs[range];
    if (tags[range] != .expr_range) return null;
    const lo = lhs[range];
    const hi = tree.nodes.items(.rhs)[range];
    if (lo == parser.null_node or hi == parser.null_node or tags[lo] != .expr_literal or tags[hi] != .expr_literal) return null;
    if (root.intLiteralSuffix(self.tokSlice(toks[lo])) != null) return null;
    return root.intLiteralSuffix(self.tokSlice(toks[hi]));
}

pub fn iteratorMethod(self: *FnLowerer, recv: Val, operation: registry.Op, args: []const NodeIndex, hint: TypeId) anyerror!?Val {
    errdefer self.noteError("UnsupportedIterator", @tagName(operation), parser.null_node, "cannot lower iterator operation");
    const eql = std.mem.eql;
    const base_ty = self.tctx.derefAll(recv.ty);
    const previous = self.iterators.get(recv.val) orelse recoverIterator(self, base_ty);
    if (args.len == 0 and operation == .size_hint and (previous != null or iteratorToken(self, base_ty) != null or self.tctx.types.items(.tag)[base_ty] == .range_ty)) {
        const cursor = previous orelse if (self.tctx.types.items(.tag)[base_ty] == .range_ty and self.tctx.rangeKind(base_ty) == .exclusive)
            try self.iteratorSource(recv, false)
        else
            null;
        if (cursor) |spec| {
            if (try exactLength(self, spec)) |length| {
                const n = Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = length };
                return try self.tuplePair(n, try self.emitOptionSome(n, typeck.TY_ERROR));
            }
        }
        if (iteratorToken(self, base_ty) == null) return null;
        // Iterator's default bounds when the adapter has no known exact length.
        return try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(0) }, try self.emitOptionNone(try self.tctx.internOption(self.gpa, typeck.TY_USIZE)));
    }

    if (previous) |spec| {
        if (args.len == 0 and spec.mode == .chunks and spec.mode.chunks.exact and
            (operation == .remainder or operation == .into_remainder))
        {
            const mutable = operation == .into_remainder;
            if (mutable and !spec.mutable) return error.UnsupportedConstruct;
            const src = spec.source;
            const elem = self.tctx.sliceElemType(src.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(src.ty)];
            const n = try self.b.urem(src.len, spec.mode.chunks.width);
            const ptr = try self.b.gep(src.val, try self.b.sub(src.len, n), @max(1, self.tctx.layoutOf(elem).size));
            return Val{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable), .val = ptr, .len = n };
        }
    }
    if (args.len == 0 and operation == .len) {
        if (previous) |spec| {
            if (try exactLength(self, spec)) |length|
                return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = length };
        } else if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty) {
            const range = (try self.iteratorSource(recv, false)) orelse return null;
            return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = range.source.len };
        }
    }
    // Option implements IntoIterator, but map, take and zip are inherent methods.
    if (previous == null and base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .option_ty and
        operation != .iter and operation != .iter_mut and operation != .into_iter) return null;
    const stored = self.storedIterator(base_ty);
    const chars = stored == .chars or stored == .char_indices;
    const peekable = stored == .peekable;
    if ((stored != null or previous != null) and args.len == 0 and operation == .by_ref)
        return Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, base_ty, true), .val = recv.val };
    if (chars and args.len == 0) {
        if (operation == .as_str) return try self.charsAsStr(recv);
        if (stored == .char_indices and operation == .offset)
            return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 16) };
        if (operation == .next or operation == .next_back)
            return try self.charsNext(recv, operation == .next_back, stored == .char_indices);
    }
    if (args.len == 0 and operation == .peekable) {
        const inner = previous orelse (try self.iteratorSource(recv, false)) orelse return null;
        const range = self.tctx.types.items(.tag)[base_ty] == .range_ty and self.tctx.rangeKind(base_ty) == .exclusive;
        if (previous != null or (stored == null and !range and inner.builtin != .custom)) {
            return try self.iteratorHandle(.{
                .source = try self.iteratorHandle(inner),
                .builtin = .local_peek,
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
        const item = try typeck.iteratorItem(self.gpa, self.ws, self.res, self.tctx, base_ty);
        if (item == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const ty = try self.tctx.internPeekable(self.gpa, self.ws, recv.ty, item);
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(slot, 0, recv.ty, recv);
        const zero = try self.b.constU64(0);
        try self.b.store64(slot, zero, (self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct).offset);
        try self.b.store64(slot, zero, (self.tctx.lookupStructFieldByIndex(ty, 2) orelse return error.UnsupportedConstruct).offset);
        return Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }
    if (peekable or (previous != null and previous.?.builtin == .local_peek and previous.?.last == null)) {
        const Peek = @import("source.zig").Peek;
        if (registry.narrow(std.meta.Tag(Peek), operation)) |kind| {
            const action: Peek = switch (kind) {
                inline .peek, .peek_mut, .next => |tag| if (args.len == 0) @unionInit(Peek, @tagName(tag), {}) else return null,
                inline .next_if, .next_if_eq => |tag| if (args.len == 1) @unionInit(Peek, @tagName(tag), args[0]) else return null,
            };
            return try self.peekOperation(previous orelse try self.forIterator(recv), action);
        }
    }
    if (args.len == 0 and previous == null and base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty and
        self.tctx.rangeKind(base_ty).isInclusive() and self.tctx.rangeKind(base_ty).hasStart() and (operation == .next or operation == .next_back))
    {
        const elem = self.tctx.types.items(.a)[base_ty];
        if (!self.tctx.isInt128(elem)) {
            const b = &self.b;
            const ptr = (try self.loadThroughRefs(recv)).val;
            const lo = try b.load64(ptr, 0);
            const hi = try b.load64(ptr, 8);
            const back = operation == .next_back;
            const valid = try b.cmp(if (self.tctx.isSigned(elem)) .cmp_le else .cmp_ule, lo, hi);
            const more = try b.cmp(if (self.tctx.isSigned(elem)) .cmp_lt else .cmp_ult, lo, hi);
            const one = try b.constU64(1);
            // Encode exhaustion as 1..=0 even when advancing MAX would wrap.
            try b.store64(ptr, try b.select(.u64, more, if (back) lo else try b.add(lo, one), one), 0);
            try b.store64(ptr, try b.select(.u64, more, if (back) try b.sub(hi, one) else hi, try b.constU64(0)), 8);
            return try self.scalarOption(elem, if (back) hi else lo, valid);
        }
    }
    const comparison = if (args.len == 1) registry.narrow(IterCmp, operation) else null;
    if (comparison) |op| {
        const range = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty;
        const cursor = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty and self.tctx.types.items(.b)[base_ty] == 1;
        if (previous != null or range or cursor or chars or peekable or self.iteratorNextMethod(base_ty) != null) {
            const lhs = previous orelse try self.forIterator(recv);
            const input = try self.lowerExpr(args[0]);
            if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
            const rhs = try self.forIterator(input);
            return try self.compareIterators(lhs, rhs, op);
        }
    }
    if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty and !self.isDeque(base_ty)) {
        const cursor = self.tctx.types.items(.b)[base_ty] == 1;
        const elem = self.tctx.types.items(.a)[base_ty];
        if (args.len == 0 and operation == .into_iter and recv.ty == base_ty) {
            if (cursor) return recv;
            return try self.vecIntoIter(recv, elem);
        }
        if (!cursor and args.len == 1 and operation == .truncate) {
            const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            const len = try self.b.load64(recv.val, 8);
            try self.truncateVec(recv, elem, len, try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, len), n, len));
            return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (cursor and args.len == 0 and (operation == .len or operation == .size_hint)) {
            const len = Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
            if (operation == .len) return len;
            return try self.tuplePair(len, try self.emitOptionSome(len, typeck.TY_ERROR));
        }
        const back = args.len == 0 and operation == .next_back;
        if (cursor and (back or (args.len == 0 and operation == .next) or (args.len == 1 and operation == .nth))) {
            const zero = try self.b.constU64(0);
            const n = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            var spec = (try self.iteratorSource(recv, false)).?;
            spec.borrow = false;
            const len = spec.source.len;
            const valid = try self.b.cmp(.cmp_ult, n, len);
            const consumed = try self.b.select(.u64, valid, try self.b.add(n, try self.b.constU64(1)), len);
            const stride = @max(1, self.tctx.layoutOf(elem).size);
            spec.reverse = back;
            if (!back) try self.b.store64(recv.val, try self.b.gep(spec.source.val, consumed, stride), 0);
            try self.b.store64(recv.val, try self.b.sub(len, consumed), 8);
            try self.b.writeVar(spec.index, self.b.current_block, n);
            return try self.consumeIterator(spec, .next, hint);
        }
    }
    if (args.len == 0 and operation == .split_whitespace) {
        const ty = self.tctx.derefAll(recv.ty);
        const str_ref = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        const view: Val = if (ty == typeck.TY_STR and recv.kind == .slice)
            .{ .kind = .slice, .ty = str_ref, .val = recv.val, .len = recv.len }
        else if (self.tctx.types.items(.tag)[ty] == .string_ty)
            .{ .kind = .slice, .ty = str_ref, .val = try self.b.load64(recv.val, 0), .len = try self.b.load64(recv.val, 8) }
        else
            return null;
        var words = (try self.iteratorSource(view, true)) orelse return error.UnsupportedConstruct;
        words.mode = .whitespace;
        return try self.iteratorHandle(words);
    }
    if (args.len == 0 and operation == .next_back) {
        if (previous) |prior| {
            try checkReverse(self, prior);
            var backwards = prior;
            backwards.reverse = !prior.reverse;
            return try self.consumeIterator(backwards, .next, hint);
        }
    }
    const keys = operation == .keys;
    const values_mut = operation == .values_mut;
    const values = values_mut or operation == .values;
    const into_values = operation == .into_values;
    if ((keys or values or into_values) and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] != .map_ty) return null;
    const borrowed = keys or values or operation == .iter or operation == .iter_mut;
    if (previous == null and args.len == 0 and operation == .into_iter) {
        if (try @import("loops.zig").customIntoIterator(self, recv)) |cursor| return try self.iteratorHandle(cursor);
    }
    const start = borrowed or into_values or operation == .into_iter;
    const cycle = operation == .cycle and args.len == 0;
    const zip = operation == .zip and args.len == 1;
    const is_chain = operation == .chain and args.len == 1;
    const partial_chunks = operation == .chunks or operation == .chunks_mut;
    const is_chunks = (partial_chunks or operation == .chunks_exact or operation == .chunks_exact_mut) and args.len == 1;
    const is_windows = operation == .windows and args.len == 1;
    const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
    if (is_text and args.len == 0 and operation == .bytes) {
        var bytes = try self.coerceToByteSlice(recv);
        bytes.ty = try self.tctx.internSlice(self.gpa, typeck.TY_U8);
        var spec = (try self.iteratorSource(bytes, false)) orelse return error.UnsupportedConstruct;
        spec.borrow = false;
        return try self.iteratorHandle(spec);
    }
    const is_lines = is_text and args.len == 0 and operation == .lines;
    const inclusive = is_text and args.len == 1 and operation == .split_inclusive;
    const terminator = is_text and args.len == 1 and operation == .split_terminator;
    const is_match_indices = is_text and args.len == 1 and operation == .match_indices;
    const is_matches = is_text and args.len == 1 and operation == .matches;
    const limited = is_text and args.len == 2 and operation == .splitn;
    const is_split = limited or is_matches or is_lines or inclusive or terminator or is_match_indices or (operation == .split and args.len == 1);
    if (previous == null and is_text and !is_split) return null;
    const is_flat_map = operation == .flat_map and args.len == 1;
    const flatten = operation == .flatten and args.len == 0 and (previous != null or self.tctx.types.items(.tag)[base_ty] == .vec_ty);

    // Plain collections retain their inherent last() returning a reference.
    const iterator_receiver = previous != null or (recv.kind != .slice and base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
        .vec_ty => self.tctx.types.items(.b)[base_ty] == 1,
        .array, .map_ty, .set_ty => false,
        else => true,
    });
    const Terminal = enum { fold, nth, any, all, min_by_key, max_by_key, find, for_each, position, rposition, count, sum, product, min, max, collect, last, next };
    const consumer: ?Consumer = if (registry.narrow(Terminal, operation)) |op| switch (op) {
        .fold => if (args.len == 2) .{ .fold = .{ .init = args[0], .callable = args[1], .fallible = false } } else null,
        .nth => if (args.len == 1 and iterator_receiver and (previous != null or !self.isArgs(base_ty))) .{ .nth = args[0] } else null,
        inline .any, .all, .min_by_key, .max_by_key, .find, .for_each, .position, .rposition => |tag| if (args.len == 1) @unionInit(Consumer, @tagName(tag), args[0]) else null,
        inline .count, .sum, .product, .min, .max, .collect => |tag| if (args.len == 0) @unionInit(Consumer, @tagName(tag), {}) else null,
        .last => if (args.len == 0 and iterator_receiver) .last else null,
        .next => if (args.len == 0 and (previous != null or self.tctx.dynIteratorItem(self.ws, recv.ty) != null)) .next else null,
    } else if (args.len == 2 and operation == .try_fold)
        .{ .fold = .{ .init = args[0], .callable = args[1], .fallible = true } }
    else if (args.len == 1 and iterator_receiver and operation == .try_for_each)
        .{ .fold = .{ .init = null, .callable = args[0], .fallible = true } }
    else
        null;
    const StageOp = @FieldType(@import("state.zig").Adapter, "op");
    const Stage = enum { enumerate, copied, cloned, map, filter, filter_map, find_map, take_while, skip_while };
    const stage_kind = registry.narrow(Stage, operation);
    if (stage_kind) |kind| switch (kind) {
        .enumerate, .copied, .cloned => if (args.len != 0) return null,
        .map, .filter, .filter_map, .find_map, .take_while, .skip_while => if (args.len != 1) return null,
    };
    const step = args.len == 1 and operation == .step_by;
    const limit_items = args.len == 1 and (operation == .take or operation == .skip);
    // Keep argv's concrete cursor for constant-time skips and forwarding.
    if (previous == null and self.isArgs(base_ty) and (operation == .skip or operation == .count)) return null;
    if (!step and !is_chain and !cycle and !zip and !start and !is_chunks and !is_windows and !is_split and !flatten and
        !is_flat_map and consumer == null and operation != .rev and stage_kind == null and !limit_items) return null;
    var source = recv;
    // An untyped lower bound defaults to u64 before the upper bound is
    // visited. Recover the explicit endpoint type before building the cursor.
    if (is_flat_map and previous == null and self.tctx.types.items(.tag)[base_ty] == .range_ty and
        self.tctx.types.items(.a)[base_ty] == typeck.TY_U64)
    {
        if (rangeEndpointType(self, args[0])) |elem|
            source.ty = try self.tctx.internRangeKind(self.gpa, elem, self.tctx.rangeKind(base_ty));
    }
    if (is_split and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
        source = try self.coerceToByteSlice(recv);
        source.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    }
    var spec = previous orelse (try self.iteratorSource(source, borrowed or is_chunks or is_windows or is_split)) orelse return null;
    if (consumer) |c| {
        // Local adapters retain their SSA counters. Write the consumed
        // prefix back to concrete cursors at the common fold exit.
        const resume_cursor = previous == null and c == .fold and c.fold.fallible and iterator_receiver;
        const vec_cursor = resume_cursor and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
        const range_cursor = resume_cursor and self.tctx.types.items(.tag)[base_ty] == .range_ty;
        if (vec_cursor or range_cursor) spec.borrow = false;
        const result = try self.consumeIterator(spec, c, hint);
        if (vec_cursor or range_cursor) {
            const consumed = try self.b.readVar(spec.index, self.b.current_block);
            if (vec_cursor) {
                const stride = @max(1, self.tctx.layoutOf(self.tctx.types.items(.a)[base_ty]).size);
                try self.b.store64(recv.val, try self.b.gep(spec.source.val, consumed, stride), 0);
                try self.b.store64(recv.val, try self.b.sub(spec.source.len, consumed), 8);
            } else {
                try self.b.store64(recv.val, try self.b.add(spec.source.val, consumed), 0);
            }
        }
        return result;
    }
    if (spec.set_op != null) return error.UnsupportedConstruct;
    if (keys) spec.projection = .keys;
    if (values or into_values) spec.projection = .values;
    if (values_mut or operation == .iter_mut or operation == .chunks_exact_mut or operation == .chunks_mut) spec.mutable = true;
    if (cycle) {
        // Cycle needs a replayable interval. Decode only the remaining suffix.
        if (spec.builtin == .chars and spec.last == null) {
            const rest = try self.charsAsStr(spec.source);
            const out = try self.emitEntryAlloca(24, 8);
            _ = try self.b.call(try self.helper(.chars), .void, &.{ out, rest.val, rest.len });
            const vec = Val{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_CHAR), .val = out };
            const backwards = spec.reverse;
            spec = (try self.iteratorSource(vec, false)) orelse return error.UnsupportedConstruct;
            spec.reverse = backwards;
        }
        if (!spec.indexedElements() or spec.mutable) return error.UnsupportedConstruct;
        var stage_id = spec.last;
        while (stage_id) |id| {
            const stage = self.adapters.items[id];
            if (stage.op != .copy) return error.UnsupportedConstruct;
            stage_id = stage.previous;
        }
        // Snapshot the remaining interval after any direct skip, take or next.
        if (!spec.cycle) {
            spec.cycle_start = try self.b.readVar(if (spec.reverse) spec.end else spec.index, self.b.current_block);
            spec.cycle = true;
        }
    } else if (is_chain) {
        // Range literals need their element hint before their endpoints are lowered.
        const input = if (self.ast().nodes.items(.tag)[args[0]] == .expr_range)
            try self.lowerExprWithHint(args[0], try chainRangeHint(self, spec))
        else
            try self.lowerExpr(args[0]);
        if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
        const rhs = try self.forIterator(input);
        spec = .{
            .source = try self.iteratorHandle(spec),
            .builtin = .{ .chain = (try self.iteratorHandle(rhs)).val },
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
        };
    } else if (zip) {
        const other = try self.lowerExpr(args[0]);
        if (self.recovering and other.ty == typeck.TY_ERROR) return try self.poisonVal();
        var rhs = try self.forIterator(other);
        rhs.zip_reverse = spec.reverse;
        if (unitStride(self, spec) and unitStride(self, rhs) and !spec.unbounded and !rhs.unbounded and spec.full_span == null and rhs.full_span == null) {
            const a = try remainingItems(self, spec);
            const b = try remainingItems(self, rhs);
            const n = try self.b.select(.u64, try self.b.cmp(.cmp_ult, a, b), a, b);
            for ([_]IterSpec{ spec, rhs }) |side| {
                const lo = try self.b.readVar(side.index, self.b.current_block);
                const hi = try self.b.readVar(side.end, self.b.current_block);
                try self.b.writeVar(if (side.reverse) side.index else side.end, self.b.current_block, if (side.reverse) try self.b.sub(hi, n) else try self.b.add(lo, n));
            }
        }
        try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = .{ .zip = rhs } });
        spec.last = self.adapters.items.len - 1;
    } else if (is_chunks or is_windows) {
        const width_arg = try self.lowerExprWithHint(args[0], typeck.TY_USIZE);
        if (self.recovering and width_arg.ty == typeck.TY_ERROR) return try self.poisonVal();
        const width = try self.toScalar(width_arg);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, width, try self.b.constU64(0)));
        if (is_windows) {
            const len = spec.source.len;
            const count = try self.b.add(try self.b.sub(len, width), try self.b.constU64(1));
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.select(.u64, try self.b.cmp(.cmp_ule, width, len), count, try self.b.constU64(0)));
        } else if (!partial_chunks) {
            const len = spec.source.len;
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.sub(len, try self.b.urem(len, width)));
        }
        spec.mode = if (is_windows) .{ .windows = width } else .{ .chunks = .{ .width = width, .exact = !partial_chunks } };
    } else if (is_split) {
        const pattern_node = if (is_lines) parser.null_node else args[@intFromBool(limited)];
        spec.mode = .{ .split = .{
            .pred = try self.iterCallable(pattern_node),
            .done = try self.iteratorCounter(),
            .kind = if (is_lines) .lines else if (is_matches) .matches else if (is_match_indices) .match_indices else if (inclusive) .inclusive else if (terminator) .terminator else .plain,
        } };

        if (limited) {
            const count = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            const remaining = self.allocVarId();
            try self.b.writeVar(remaining, self.b.current_block, count);
            spec.mode.split.remaining = remaining;
        }
        if (is_lines) {
            spec.mode.split.delimiter = try self.b.constU64('\n');
        } else if (is_text and self.ast().nodes.items(.tag)[pattern_node] != .expr_closure) {
            const pattern = try self.lowerExpr(pattern_node);
            if (pattern.ty == typeck.TY_CHAR) {
                spec.mode.split.delimiter = try self.toScalar(pattern);
            } else if (self.tctx.derefAll(pattern.ty) == typeck.TY_STR) {
                spec.mode.split.pattern = pattern;
                spec.mode.split.started = try self.iteratorCounter();
            } else if (self.tctx.types.items(.tag)[pattern.ty] != .closure_ty) return error.UnsupportedConstruct;
        }
    } else if (step) {
        const width = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, width, try self.b.constU64(0)));
        try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = .{ .step = .{
            .width = width,
            .skip = try self.iteratorCounter(),
            .reverse = spec.reverse,
        } } });
        spec.last = self.adapters.items.len - 1;
    } else if (limit_items) {
        const take = operation == .take;
        const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        if (spec.cycle or spec.last != null or !spec.indexedElements()) {
            const remaining = self.allocVarId();
            try self.b.writeVar(remaining, self.b.current_block, n);
            try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = if (take) .{ .take = remaining } else .{ .skip = remaining } });
            spec.last = self.adapters.items.len - 1;
            return try self.iteratorHandle(spec);
        }
        const lo = try self.b.readVar(spec.index, self.b.current_block);
        const hi = try self.b.readVar(spec.end, self.b.current_block);
        const len = try self.b.sub(hi, lo);
        var fits = try self.b.cmp(.cmp_ult, n, len);
        if (spec.full_span) |id| {
            const full = try self.b.readVar(id, self.b.current_block);
            fits = try self.b.bitOr(fits, full);
            const zero = try self.b.constU64(0);
            try self.b.writeVar(id, self.b.current_block, if (take) zero else try self.b.bitAnd(full, try self.b.cmp(.cmp_eq, n, zero)));
        }
        const width = if (spec.unbounded) n else try self.b.select(.u64, fits, n, len);
        if (take) spec.unbounded = false;
        const limit = if (spec.reverse) try self.b.sub(hi, width) else try self.b.add(lo, width);
        try self.b.writeVar(if (take != spec.reverse) spec.end else spec.index, self.b.current_block, limit);
    } else if (is_flat_map or flatten) {
        // Keep a cursor over the current inner buffer across successive next calls.
        spec = .{
            .source = try self.iteratorHandle(spec),
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
            .flat_map = .{ .mapper = if (flatten) null else try self.iterCallable(args[0]), .data = try self.iteratorCounter() },
        };
    } else if (operation == .rev) {
        try checkReverse(self, spec);
        spec.reverse = !spec.reverse;
    } else if (stage_kind) |kind| {
        const stage: StageOp = switch (kind) {
            .enumerate => .{ .enumerate = .{ .counter = try self.iteratorCounter(), .reverse = spec.reverse } },
            .copied, .cloned => .{ .copy = kind == .cloned },
            inline .map, .filter, .take_while => |tag| @unionInit(StageOp, @tagName(tag), try self.iterCallable(args[0])),
            .filter_map, .find_map => .{ .filter_map = try self.iterCallable(args[0]) },
            .skip_while => blk: {
                const active = self.allocVarId();
                try self.b.writeVar(active, self.b.current_block, try self.b.constU64(1));
                break :blk .{ .skip_while = .{ .pred = try self.iterCallable(args[0]), .active = active } };
            },
        };
        try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = stage });
        spec.last = self.adapters.items.len - 1;
    }
    if (stage_kind == .find_map) return try self.consumeIterator(spec, .next, hint);
    // SSA counters are local to one function. A stored projection can be
    // advanced by a separate closure body, so give it a shared concrete
    // cursor. Only precompute pure views of an immutable contiguous source.
    if (stage_kind == .map and previous != null and previous.?.last == null and spec.borrow and !spec.mutable and
        !spec.cycle and spec.indexedElements() and
        self.lock_binding != parser.null_node and self.lock_binding < self.ast().nodes.len and
        self.ast().nodes.items(.tag)[self.lock_binding] == .expr_method_call)
    {
        const tree = self.ast();
        const init_args = tree.methodCallArgs(self.lock_binding);
        if (init_args.len == 1 and init_args[0] == args[0] and tree.nodes.items(.tag)[args[0]] == .expr_path) {
            const path = self.collectPathSegments(tree.nodes.items(.lhs)[args[0]], tree.nodes.items(.rhs)[args[0]]);
            const elem = self.tctx.sliceElemType(spec.source.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(spec.source.ty)];
            if (elem < self.tctx.types.len and self.tctx.types.items(.tag)[elem] == .string_ty and path.len >= 2 and
                eql(u8, self.tokSlice(path.toks[path.len - 2]), "String") and eql(u8, self.tokSlice(path.toks[path.len - 1]), "as_str"))
            {
                const views = try self.consumeIterator(spec, .collect, typeck.TY_ERROR);
                return try self.vecIntoIter(views, self.bufferElem(views.ty));
            }
        }
    }
    return try self.iteratorHandle(spec);
}
