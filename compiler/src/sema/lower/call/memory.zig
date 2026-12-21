const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const Val = root.Val;
const isPairType = root.isPairType;
const FnLowerer = root.FnLowerer;
const pointerOp = FnLowerer.pointerOp;
const CallSite = @import("dispatch.zig").CallSite;
const lowerOwnedArgument = @import("construct.zig").lowerOwnedArgument;
const lowerArgument = @import("construct.zig").lowerArgument;
const inferChannelElement = @import("threads.zig").inferChannelElement;
const typeHasUnknown = @import("inference.zig").typeHasUnknown;

pub fn lowerMemoryAndIter(self: *FnLowerer, site: *const CallSite, size_of: bool, align_of: bool, needs_drop: bool, path_tags: []const lexer.TokenTag, path_turbofish: ?[2]u32) anyerror!?Val {
    const a = site.a;
    const args = site.args;
    const call_node = site.call_node;
    const hint_ty = site.hint_ty;
    const path_end = site.path_end;
    const segs = site.segs;
    const last_str = site.last_str;
    const scoped_owner = site.scoped_owner;
    const imported_fn = site.imported_fn;
    if (args.len == 0 and scoped_owner == null and segs.len >= 2 and std.mem.eql(u8, last_str, "of") and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "TypeId")) {
        const span = path_turbofish orelse return error.UnsupportedConstruct;
        var ty = try self.resolveTypeSpan(span[0], span[1]);
        if (span[1] == span[0] + 1 and FnLowerer.typeHasParam(self.tctx, ty)) {
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(span[0]));
            ty = try @import("../methods/resolve_method.zig").localAlias(self, span[0], span[1], name) orelse ty;
        }
        if (FnLowerer.typeHasParam(self.tctx, ty)) return error.UnsupportedConstruct;
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(try self.tctx.runtimeType(ty)) };
    }
    if (args.len == 0 and std.mem.eql(u8, last_str, "zeroed") and segs.len >= 2 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem") and scoped_owner == null) {
        const ty = if (path_turbofish) |span| try self.resolveTypeSpan(span[0], span[1]) else if (hint_ty != typeck.TY_ERROR) hint_ty else try inferZeroed(self, call_node);
        if (typeHasUnknown(self.tctx, ty)) return error.UnsupportedConstruct;
        return try self.emitLoadTyped(try self.zeroedSlot(ty), 0, ty);
    }

    const iter_fn: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "iter"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        if (segs.len == 3 and !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") and
            !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core")) break :blk null;
        break :blk if (std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "iter")) last_str else null;
    };
    if (iter_fn) |name| {
        const item_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty)
            self.bufferElem(hint_ty)
        else
            typeck.TY_ERROR;
        if (args.len == 0 and std.mem.eql(u8, name, "empty")) {
            const elem = if (path_turbofish) |span|
                try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
            else
                item_hint;
            const none = try self.emitOptionNone(try self.tctx.internOption(self.gpa, elem));
            return try self.iteratorHandle(try self.iteratorSource(none, false) orelse return error.UnsupportedConstruct);
        }
        if (args.len == 1 and std.mem.eql(u8, name, "once")) {
            const single = try self.emitOptionSome((try lowerOwnedArgument(self, args[0], item_hint) orelse return try self.poisonVal()), typeck.TY_ERROR);
            return try self.iteratorHandle(try self.iteratorSource(single, false) orelse return error.UnsupportedConstruct);
        }
        if (args.len == 1 and std.mem.eql(u8, name, "repeat")) {
            const value = (try lowerOwnedArgument(self, args[0], item_hint) orelse return try self.poisonVal());
            return try self.iteratorHandle(.{
                .source = value,
                .builtin = .repeat,
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
        const from_fn = std.mem.eql(u8, name, "from_fn");
        if (args.len == 1 and (from_fn or std.mem.eql(u8, name, "repeat_with"))) {
            const call = try self.iterCallable(args[0]);
            // Materialize captures while the mapper's locals are still in scope.
            const source: Val = if (from_fn and a.nodes.items(.tag)[args[0]] == .expr_closure)
                try self.lowerClosureExpr(args[0])
            else
                .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return try self.iteratorHandle(.{
                .source = source,
                .builtin = if (from_fn) .{ .from_fn = call } else .{ .repeat_with = call },
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
    }
    const ptr_path = scoped_owner == null and (segs.len == 2 or (segs.len == 3 and
        (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core") or std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std")))) and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "ptr");
    const swap_ranges = if (imported_fn) |alias|
        std.mem.eql(u8, self.ws.interner.get(alias.namespace), "ptr") and
            std.mem.eql(u8, self.ws.interner.get(alias.name), "swap_nonoverlapping")
    else
        ptr_path and std.mem.eql(u8, last_str, "swap_nonoverlapping");
    if (swap_ranges and args.len == 3) {
        const explicit = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else
            typeck.TY_ERROR;
        const hint = if (explicit == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internPtr(self.gpa, explicit, true);
        const x = try lowerArgument(self, args[0], hint) orelse return try self.poisonVal();
        const elem = self.tctx.derefType(x.ty);
        if (typeHasUnknown(self.tctx, elem) or (explicit != typeck.TY_ERROR and explicit != elem)) return error.UnsupportedConstruct;
        const y = try lowerArgument(self, args[1], try self.tctx.internPtr(self.gpa, elem, true)) orelse return try self.poisonVal();
        for ([_]Val{ x, y }) |p| {
            const tag = self.tctx.types.items(.tag)[p.ty];
            if ((tag != .ptr_mut and tag != .ref_mut) or isPairType(self.tctx, p.ty) or
                self.tctx.derefType(p.ty) != elem) return error.UnsupportedConstruct;
        }
        const count = try self.toScalar(try lowerArgument(self, args[2], typeck.TY_USIZE) orelse return try self.poisonVal());
        const unit: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        const stride = self.tctx.layoutOf(elem).size;
        if (stride == 0) return unit;

        // Disjoint ranges allow one byte of scratch, including for padded types.
        const b = &self.b;
        const bytes = try b.mul(count, try b.constU64(stride));
        const iv = self.allocVarId();
        try b.writeVar(iv, b.current_block, try b.constU64(0));
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(iv, header);
        try b.branch(try b.cmp(.cmp_ult, i, bytes), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const left = try b.gep(x.val, i, 1);
        const right = try b.gep(y.val, i, 1);
        const tmp = try b.load8(left, 0);
        try b.store8(left, try b.load8(right, 0), 0);
        try b.store8(right, tmp, 0);
        try b.writeVar(iv, body, try b.add(i, try b.constU64(1)));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return unit;
    }
    if (ptr_path and args.len > 0) {
        if (pointerOp(last_str, args.len - 1, false)) |op|
            return try self.pointerOperation((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()), op, args[1..]);
    }
    if (args.len == 0 and (ptr_path or segs.len == 1) and
        (std.mem.eql(u8, last_str, "null") or std.mem.eql(u8, last_str, "null_mut")))
    {
        const elem = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else switch (self.tctx.types.items(.tag)[hint_ty]) {
            .ptr_mut, .ptr_const => self.tctx.types.items(.a)[hint_ty],
            else => typeck.TY_U8,
        };
        const ty = try self.tctx.internPtr(self.gpa, elem, std.mem.eql(u8, last_str, "null_mut"));
        return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
    }
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, last_str, "parse") and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "str"))
    {
        if (path_turbofish) |span| {
            const target = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            return try self.parseValue(target, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        }
    }
    const bounded = args.len == 1 and std.mem.eql(u8, last_str, "sync_channel");
    if ((bounded or (args.len == 0 and std.mem.eql(u8, last_str, "channel"))) and segs.len >= 2 and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mpsc"))
    {
        const elem = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else blk: {
            for ([_][]const u8{ "$mpsc::Sender", "$mpsc::Receiver" }, 0..) |expected, index| {
                const endpoint = self.tupleField(hint_ty, @intCast(index)) orelse continue;
                const sym = self.tctx.structNameSym(endpoint.ty) orelse continue;
                if (!std.mem.eql(u8, self.ws.interner.get(sym), expected)) continue;
                const candidate = self.tctx.channelElem(endpoint.ty) orelse continue;
                if (!typeHasUnknown(self.tctx, candidate)) break :blk candidate;
            }
            break :blk typeck.TY_ERROR;
        };
        const concrete = if (typeHasUnknown(self.tctx, elem)) try inferChannelElement(self, call_node) else elem;
        if (typeHasUnknown(self.tctx, concrete)) return error.UnsupportedConstruct;
        const capacity = if (bounded)
            try self.toScalar(try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal())
        else
            try self.b.constU64(std.math.maxInt(u64));
        // Shared control pointer, capacity, rendezvous state and endpoint counts.
        const queue = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(32)});
        const zero = try self.b.constU64(0);
        for (0..4) |i| try self.b.store64(queue, zero, @intCast(i * 8));
        try self.b.store64(queue, capacity, 8);
        var ends: [2]Val = undefined;
        for (&ends, [_][]const u8{ "Sender", "Receiver" }) |*end, name| {
            const ty = try self.tctx.channelEndpoint(self.gpa, self.ws, name, concrete);
            end.* = .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
            try self.b.store64(end.val, queue, 0);
        }
        return try self.tuplePair(ends[0], ends[1]);
    }
    if (args.len == 1 and std.mem.eql(u8, last_str, "drop") and try self.isMemDrop(segs)) {
        var arg = args[0];
        while (a.nodes.items(.tag)[arg] == .expr_paren) arg = a.nodes.items(.lhs)[arg];
        const value = (try lowerArgument(self, arg, typeck.TY_ERROR) orelse return try self.poisonVal());
        if (!self.isTerminated()) {
            // Guard ownership lives in the binding, not its borrowed reference.
            const sym = try self.localPathSym(arg);
            if (sym != .empty) {
                if (self.localIndex(sym)) |index| {
                    for (self.held_locks.items, 0..) |held, i| {
                        if (held.binding == index) {
                            if (held.file_offset != null and held.drop_ty == value.ty) {
                                try self.releaseGuard(i);
                                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                            }
                            if (held.drop_ty != typeck.TY_VOID) {
                                try self.consumeLocal(arg, .move);
                                break;
                            }
                            try self.releaseGuard(i);
                        }
                    }
                }
            }
            try self.consumeLocal(arg, .move);
            try self.dropValue(value);
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const size_of_val = if (imported_fn) |alias|
        std.mem.eql(u8, self.ws.interner.get(alias.namespace), "mem") and std.mem.eql(u8, self.ws.interner.get(alias.name), "size_of_val")
    else if (scoped_owner == null and segs.len >= 2 and std.mem.eql(u8, last_str, "size_of_val"))
        std.mem.eql(u8, if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]), "mem") and
            (self.explicitStdOwner(segs) or try self.resolveFreeFnItem(segs) == null)
    else
        false;
    if (args.len == 1 and size_of_val) {
        const tc = self.tctx;
        const expected = if (path_turbofish) |span| try tc.internRef(self.gpa, try self.resolveTypeSpan(span[0], span[1]), false) else typeck.TY_ERROR;
        // Evaluate even sized operands exactly once, and peel just the outer borrow.
        const ref = try lowerArgument(self, args[0], expected) orelse return try self.poisonVal();
        if (ref.ty != typeck.TY_SLICE_U8) switch (tc.types.items(.tag)[ref.ty]) {
            .ref_imm, .ref_mut => {},
            else => return error.UnsupportedConstruct,
        };
        const target = tc.derefType(ref.ty);
        if (tc.isFatDyn(ref.ty) or tc.isDstRef(ref.ty) or FnLowerer.typeHasParam(tc, target)) return error.UnsupportedConstruct;
        const bytes = if (tc.sliceElemType(ref.ty)) |elem|
            try self.b.mul(ref.len, try self.b.constU64(tc.layoutOf(elem).size))
        else
            try self.b.constU64(tc.layoutOf(target).size);
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bytes };
    }
    if (args.len == 0 and (size_of or align_of or needs_drop)) {
        if (path_turbofish) |span| {
            if (span[1] == span[0] + 1) {
                if (try @import("simd.zig").vectorType(self, self.tokSlice(span[0]))) |vector| {
                    // Intel integer vectors have natural alignment equal to their width.
                    return .{ .kind = .scalar, .ty = if (needs_drop) typeck.TY_BOOL else typeck.TY_USIZE, .val = try self.b.constU64(if (needs_drop) 0 else self.tctx.layoutOf(vector).size) };
                }
            }
            const target_ty = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            if (target_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            if (needs_drop) {
                const needed = try @import("../stdlib.zig").needsDrop(self, target_ty);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(needed)) };
            }
            const layout = self.tctx.layoutOf(target_ty);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(if (size_of) layout.size else layout.@"align") };
        }
    }

    const SliceCtor = enum { from_raw_parts, from_raw_parts_mut, from_ref, from_mut };
    const slice_ctor: ?SliceCtor = blk: {
        if (imported_fn) |alias| {
            if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "slice")) break :blk null;
            break :blk std.meta.stringToEnum(SliceCtor, self.ws.interner.get(alias.name));
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        const ctor = std.meta.stringToEnum(SliceCtor, last_str) orelse break :blk null;
        const owner = self.importedOwner(segs);
        const module = if (owner) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (!std.mem.eql(u8, module, "slice")) break :blk null;
        if (segs.len == 3 or owner != null) {
            const root_node = if (owner) |alias| self.ws.interner.get(alias.namespace) else self.tokSlice(segs.toks[0]);
            if (!std.mem.eql(u8, root_node, "std") and !std.mem.eql(u8, root_node, "core")) break :blk null;
        } else if (try self.resolveFreeFnItem(segs) != null) break :blk null;
        break :blk ctor;
    };
    if (slice_ctor) |ctor| {
        const raw = ctor == .from_raw_parts or ctor == .from_raw_parts_mut;
        const mut = ctor == .from_mut or ctor == .from_raw_parts_mut;
        if (args.len != @as(usize, if (raw) 2 else 1)) return error.UnsupportedConstruct;
        // A raw slice constructor constrains the pointee of an inferred pointer cast.
        const elem_hint = self.arrayElemHint(hint_ty);
        const data_hint = if (raw and elem_hint != typeck.TY_ERROR) try self.tctx.internPtr(self.gpa, elem_hint, mut) else typeck.TY_ERROR;
        var data = try lowerArgument(self, args[0], data_hint) orelse return try self.poisonVal();
        switch (self.tctx.types.items(.tag)[data.ty]) {
            .ptr_mut => if (!raw) return error.UnsupportedConstruct,
            .ptr_const => if (!raw or mut) return error.UnsupportedConstruct,
            .ref_imm => if (mut) return error.UnsupportedConstruct,
            .ref_mut => {},
            else => return error.UnsupportedConstruct,
        }
        if (isPairType(self.tctx, data.ty)) return error.UnsupportedConstruct;
        if (!raw) {
            if (self.tctx.sliceElemType(hint_ty)) |want_elem| {
                while (self.tctx.derefType(data.ty) != want_elem) {
                    const inner = self.tctx.derefType(data.ty);
                    if (inner >= self.tctx.types.len or self.tctx.types.items(.tag)[inner] != .box_ty) break;
                    data = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[inner], mut), .val = try self.b.load64(try self.toScalar(data), 0) };
                }
            }
        }
        const elem = self.tctx.derefType(data.ty);
        const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mut);
        const len = if (raw) try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return try self.poisonVal())) else try self.b.constU64(1);
        return .{ .kind = .slice, .ty = ty, .val = try self.toScalar(data), .len = len };
    }

    const utf8_mut = std.mem.eql(u8, last_str, "from_utf8_unchecked_mut");
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "str") and
        (utf8_mut or std.mem.eql(u8, last_str, "from_utf8_unchecked")))
    {
        var bytes = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        if (self.tctx.sliceElemType(bytes.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
        bytes.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, utf8_mut);
        return bytes;
    }

    if (std.mem.eql(u8, last_str, "from_utf8") and args.len == 1) {
        const bv = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        const detail = try self.b.call(try self.helper(.utf8_error), .u64, &.{ bv.val, bv.len });
        const is_valid = try self.b.cmp(.cmp_eq, detail, try self.b.constU64(std.math.maxInt(u64)));
        const err_ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"));
        const str_ref_ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        const res_ty = try self.tctx.internResult(self.gpa, str_ref_ty, err_ty);
        const slot = try self.emitEntryAlloca(24, 8);
        // Result tag: 0 = Ok, 1 = Err
        const tag_v = try self.b.cmp(.cmp_eq, is_valid, try self.b.constU64(0));
        try self.b.store64(slot, tag_v, 0);
        try self.b.store64(slot, try self.b.select(.u64, is_valid, bv.val, detail), 8);
        try self.b.store64(slot, bv.len, 16);
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }

    return null;
}

// For a zero-initialized out parameter, the following call supplies the
// pointee type. Restrict the search to the enclosing block's remaining uses.
fn inferZeroed(self: *FnLowerer, call: root.NodeIndex) !typeck.TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    var index = call + 1;
    while (index < tags.len) : (index += 1) {
        if (tags[index] != .stmt_let) continue;
        const info = a.letInfo(index);
        if (info.init_expr != call) continue;
        const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, info.pat);
        var block = index + 1;
        while (block < tags.len) : (block += 1) {
            if (tags[block] != .expr_block) continue;
            const stmts = a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]];
            const at = std.mem.indexOfScalar(root.NodeIndex, stmts, index) orelse continue;
            return try self.inferLocalUses(sym, .other, stmts[at + 1 ..], &.{}) orelse typeck.TY_ERROR;
        }
        break;
    }
    return typeck.TY_ERROR;
}
