const root = @import("../../lower.zig");
const std = root.std;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const standard_streams = FnLowerer.standard_streams;
const PathSegs = FnLowerer.PathSegs;
const dropDynObject = @import("dynamic.zig").dropDynObject;
const hashScalar = @import("derive.zig").hashScalar;
const HashHelpers = @import("derive.zig").HashHelpers;
const hashValue = @import("derive.zig").hashValue;
const scopedVariant = @import("../expr/paths.zig").scopedVariant;

/// Whether an owned scrutinee supplies any by-value binding.
pub fn patternMovesValue(self: *FnLowerer, pat_node: root.NodeIndex) bool {
    if (pat_node == root.parser.null_node) return false;
    const a = self.ast();
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    const tok = switch (a.nodes.items(.tag)[pat_node]) {
        .pat_ident => blk: {
            if (patternMovesValue(self, lhs)) return true;
            if (rhs != root.parser.null_node and (rhs & 2) != 0) return false;
            break :blk a.nodes.items(.main_tok)[pat_node];
        },
        // Paths store a token range. Only a single name can bind.
        .pat_path => if (rhs > lhs and rhs - lhs == 1) lhs else return false,
        .pat_field => return patternMovesValue(self, lhs),
        .pat_or => return patternMovesValue(self, lhs) or patternMovesValue(self, rhs),
        .pat_tuple, .pat_tuple_struct, .pat_struct, .pat_slice => {
            for (a.extra_data.items[lhs..rhs]) |sub| {
                if (patternMovesValue(self, sub)) return true;
            }
            return false;
        },
        .pat_ref, .pat_lit, .pat_range, .pat_rest, .pat_wild => return false,
        else => return false,
    };
    const name = self.tokSlice(tok);
    if (std.mem.eql(u8, name, "_") or std.mem.eql(u8, name, "None")) return false;
    const sym = self.ws.interner.lookup(name) orelse return true;
    if (scopedVariant(self, sym)) |variant| {
        if (variant.vloc.payload_tys.len == 0) return false;
    }
    return self.lookupScopedConst(sym) == null;
}

pub fn emitDeepClone(self: *FnLowerer, value: Val, ty: TypeId) anyerror!Val {
    if (self.tctx.isManuallyDrop(ty)) {
        const inner = self.tctx.types.items(.a)[ty];
        return self.cellValue(try self.emitDeepClone(try self.emitLoadTyped(value.val, 0, inner), inner), ty);
    }
    if (value.kind == .agg_ptr) {
        if (self.iterators.get(value.val)) |spec|
            return self.iteratorHandle(try self.cloneIterator(spec));
    }
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .cow_ty) {
        const b = &self.b;
        const result = try self.emitEntryAlloca(32, 8);
        const borrowed = try b.createBlock();
        const owned = try b.createBlock();
        const done = try b.createBlock();
        const cow_tag = try b.load64(value.val, 0);
        try b.branch(try b.cmp(.cmp_eq, cow_tag, try b.constU64(0)), borrowed, owned);
        b.switchToBlock(borrowed);
        try b.sealBlock(borrowed);
        try self.emitCopyBytes(result, value.val, 32);
        try b.jump(done);
        b.switchToBlock(owned);
        try b.sealBlock(owned);
        const owned_ty = try self.cowOwnedType(ty);
        const offset = try b.constU64(8);
        const src_buf = Val{ .kind = .agg_ptr, .ty = owned_ty, .val = try b.gep(value.val, offset, 1) };
        const cloned = try self.copyBuffer(owned_ty, src_buf);
        try b.store64(result, try b.constU64(1), 0);
        try self.emitCopyBytes(try b.gep(result, offset, 1), cloned.val, 24);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = ty, .val = result };
    }
    if (tag == .mutex_ty and self.tctx.types.items(.b)[ty] == 2) {
        const inner = self.tctx.types.items(.a)[ty];
        const state = try self.b.load64(value.val, 0);
        const one = try self.b.constU64(1);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, state, try self.b.constU64(std.math.maxInt(u64) - 1)));
        try self.b.store64(value.val, try self.b.add(state, one), 0);
        const payload = try self.emitDeepClone(try self.emitLoadTyped(value.val, 8, inner), inner);
        try self.b.store64(value.val, state, 0);
        return self.newLock(payload, ty);
    }
    if (tag == .box_ty) {
        if (self.tctx.types.items(.b)[ty] != 0) {
            // boxSlice and erased pairs do not promise a refcount header.
            if (!root.isPairType(self.tctx, ty))
                _ = try self.b.atomicRmwAdd(.u64, try self.b.sub(value.val, try self.b.constU64(16)), try self.b.constU64(1));
            return value;
        }
        if (self.tctx.isFatSlice(ty)) return self.boxSlice(value, "Box", self.tctx.derefType(ty));
        const inner = self.tctx.types.items(.a)[ty];
        const size = @max(self.tctx.layoutOf(inner).size, 8);
        const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
        try self.visitField(ptr, value.val, 0, inner);
        return .{ .kind = .scalar, .ty = ty, .val = ptr };
    }
    if (tag == .struct_ty or tag == .enum_ty) {
        if (self.tctx.structNameSym(ty)) |owner| {
            if (self.ws.interner.lookup("clone")) |sym| {
                if (self.lookupReceiverMethod(ty, owner, sym)) |method|
                    return self.emitGenericItemCall(method, ty, value, &.{}, null, ty);
            }
        }
    }
    if (tag == .weak_ty) {
        try weakRef(self, value.val, true);
        return value;
    }
    if (!self.tctx.isAggregate(ty)) return value;
    if (tag == .map_ty or tag == .set_ty) {
        // Collections store contiguous keys or (key, value) entries. Clone
        // those entries before publishing a mutable copy of shared storage.
        const key = self.tctx.types.items(.a)[ty];
        const entry = if (tag == .map_ty)
            try self.tctx.internTuple(self.gpa, &.{ key, self.tctx.types.items(.b)[ty] })
        else
            key;
        const entries = try self.tctx.internVec(self.gpa, entry);
        var cloned = try self.copyBuffer(entries, .{ .kind = .agg_ptr, .ty = entries, .val = value.val });
        cloned.ty = ty;
        return cloned;
    }
    if (tag == .vec_ty and self.tctx.types.items(.b)[ty] == 1) {
        const elem = self.bufferElem(ty);
        return self.vecIntoIter(try self.copyBuffer(try self.tctx.internVec(self.gpa, elem), value), elem);
    }
    if (tag == .vec_ty and self.isDeque(ty)) {
        const dest = try self.newDeque(self.bufferElem(ty));
        for (try self.dequeSlices(value)) |run| try self.extendVec(dest, run);
        return dest;
    }
    if (tag == .vec_ty or tag == .string_ty) return self.copyBuffer(ty, value);
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (tag == .struct_ty or tag == .enum_ty) {
        _ = try self.b.call(try self.structuralHelper(.clone, ty), .void, &.{ slot, value.val });
    } else {
        try self.visitFields(slot, value.val, ty);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn isMemDrop(self: *FnLowerer, segs: PathSegs) !bool {
    const root_node = self.tokSlice(segs.toks[0]);
    if (segs.len == 1) {
        const sym = self.ws.interner.lookup(root_node) orelse return true;
        if (self.lookupLocal(sym) != null or self.lookupBlockUse(sym) != null) return false;
        if (self.res.lookupInScope(self.scope, sym)) |item|
            return self.res.items.items(.kind)[item] != .fn_def;
        return true;
    }
    if (segs.len == 2) return std.mem.eql(u8, root_node, "mem") and try self.resolveFreeFnItem(segs) == null;
    return segs.len == 3 and (std.mem.eql(u8, root_node, "core") or std.mem.eql(u8, root_node, "std")) and
        std.mem.eql(u8, self.tokSlice(segs.toks[1]), "mem");
}

pub fn mayNeedDrop(self: *FnLowerer, ty: TypeId) bool {
    var visited: [64]TypeId = undefined;
    var len: usize = 0;
    return mayNeedDropDepth(self, ty, &visited, &len, false);
}

pub fn needsScopeDrop(self: *FnLowerer, ty: TypeId) bool {
    var visited: [64]TypeId = undefined;
    var len: usize = 0;
    return mayNeedDropDepth(self, ty, &visited, &len, true);
}

fn mayNeedDropDepth(self: *FnLowerer, ty: TypeId, visited: *[64]TypeId, visited_len: *usize, comptime scoped: bool) bool {
    const tc = self.tctx;
    if (ty >= tc.types.len or std.mem.indexOfScalar(TypeId, visited[0..visited_len.*], ty) != null) return false;
    if (self.bufWriterInner(ty) != null) return true;
    if (scoped and tc.types.items(.tag)[ty] == .struct_ty and tc.layoutOf(ty).size != 0 and hasDestructor(self, ty)) return true;
    const tag = tc.types.items(.tag)[ty];
    if (scoped) switch (tag) {
        .vec_ty, .string_ty, .map_ty, .set_ty, .cow_ty => return true,
        .box_ty => return tc.types.items(.b)[ty] == 0,
        .array, .option_ty, .mutex_ty, .cell_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
        else => return false,
    };
    const inner = tc.types.items(.a)[ty];
    const extra = tc.types.items(.b)[ty];
    switch (tag) {
        .string_ty, .vec_ty, .map_ty, .set_ty, .cow_ty => return true,
        .box_ty => return extra == 0 or !root.isPairType(tc, ty),
        .weak_ty => return true,
        .cell_ty => if (tc.isMaybeUninit(ty) or tc.isManuallyDrop(ty)) return false,
        .array, .option_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
        else => return false,
    }
    // Track the active path only. At the depth limit conservatively retain drop glue.
    if (visited_len.* == visited.len) return !scoped;
    visited[visited_len.*] = ty;
    visited_len.* += 1;
    defer visited_len.* -= 1;
    if (tag == .tuple) {
        for (tc.extra_types.items[inner..][0..extra]) |elem|
            if (mayNeedDropDepth(self, elem, visited, visited_len, scoped)) return true;
        return false;
    }
    if (tag != .struct_ty and tag != .enum_ty)
        return mayNeedDropDepth(self, inner, visited, visited_len, scoped) or
            (tag == .result_ty and mayNeedDropDepth(self, extra, visited, visited_len, scoped));

    if (!scoped) {
        inline for (standard_streams) |stream| {
            if (tc.hostType(stream.guard) == ty) return false;
        }
        inline for ([_]resolve.HostType{ .Command, .Stdio, .File, .OwnedFd, .ChildStdin, .ChildStdout, .ChildStderr }) |host| {
            if (tc.hostType(host) == ty) return true;
        }
        if (tc.structNameSym(ty)) |owner| {
            const name = self.ws.interner.get(owner);
            if (std.mem.eql(u8, name, "$mpsc::Sender") or std.mem.eql(u8, name, "$mpsc::Receiver")) return true;
            if (hasDestructor(self, ty)) return true;
        }
    }
    if (tag == .struct_ty) {
        const start = tc.structs.items(.field_start)[inner];
        for (tc.fields.items(.ty)[start..][0..tc.structs.items(.field_len)[inner]]) |field_ty|
            if (mayNeedDropDepth(self, field_ty, visited, visited_len, scoped)) return true;
        return false;
    }
    if (!tc.enumHasPayload(ty)) return false;
    const first = tc.enums.items(.variant_start)[inner];
    for (0..tc.enums.items(.variant_count)[inner]) |i| {
        const start = tc.enum_variants.items(.payload_start)[first + i];
        const len = tc.enum_variants.items(.payload_len)[first + i];
        for (tc.enum_payload_tys.items[start..][0..len]) |payload|
            if (mayNeedDropDepth(self, payload, visited, visited_len, scoped)) return true;
    }
    return false;
}

fn weakRef(self: *FnLowerer, ptr: ValueId, comptime retain: bool) !void {
    const b = &self.b;
    const live = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, ptr, try b.constU64(0)), live, done);
    b.switchToBlock(live);
    try b.sealBlock(live);
    const weak = try b.sub(ptr, try b.constU64(8));
    const one = try b.constU64(1);
    if (retain) {
        _ = try b.atomicRmwAdd(.u64, weak, one);
    } else {
        const free = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.atomicRmwSub(.u64, weak, one), one), free, done);
        b.switchToBlock(free);
        try b.sealBlock(free);
        _ = try b.call(try self.helper(.box_free), .void, &.{try b.sub(ptr, try b.constU64(16))});
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dropValue(self: *FnLowerer, value: Val) anyerror!void {
    if (self.iterators.get(value.val)) |spec| {
        if (self.ownsDeque(spec)) return self.dropDequeIterator(spec);
    }
    const ty = value.ty;
    const tag = self.tctx.types.items(.tag)[ty];
    const inner = self.tctx.types.items(.a)[ty];
    const extra = self.tctx.types.items(.b)[ty];
    const b = &self.b;
    if (self.bufWriterInner(ty)) |writer_ty| {
        const ptr = try b.load64(value.val, 0);
        const release = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, ptr, try b.constU64(0)), done, release);
        b.switchToBlock(release);
        try b.sealBlock(release);
        _ = try self.bufferedWrite(value, writer_ty, null);
        _ = try b.call(try self.helper(.box_free), .void, &.{ptr});
        try self.visitField(null, value.val, 24, writer_ty);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .weak_ty) return weakRef(self, value.val, false);
    if (tag == .box_ty and extra == 1) {
        if (root.isPairType(self.tctx, ty)) return;
        const last = try b.createBlock();
        const done = try b.createBlock();
        const strong = try b.sub(value.val, try b.constU64(16));
        const one = try b.constU64(1);
        try b.branch(try b.cmp(.cmp_eq, try b.atomicRmwSub(.u64, strong, one), one), last, done);
        b.switchToBlock(last);
        try b.sealBlock(last);
        try self.visitField(null, value.val, 0, inner);
        try weakRef(self, value.val, false);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .box_ty and extra == 0) {
        if (value.kind == .slice) {
            if (self.tctx.sliceTail(inner)) |tail| {
                const elem = self.tctx.sliceElemType(tail.ty) orelse return error.UnsupportedConstruct;
                const sid = self.tctx.types.items(.a)[inner];
                for (0..self.tctx.structs.items(.field_len)[sid] - 1) |i| {
                    const field = self.tctx.lookupStructFieldByIndex(inner, @intCast(i)) orelse return error.UnsupportedConstruct;
                    try self.visitField(null, value.val, field.offset, field.ty);
                }
                const data = try b.gep(value.val, try b.constU64(tail.offset), 1);
                try self.dropSequence(data, value.len, null, elem);
                return freeSequenceStorage(self, value.val, if (tail.offset == 0) value.len else try b.constU64(1), 1);
            }
            const elem = self.tctx.sliceElemType(ty) orelse return error.UnsupportedConstruct;
            return self.dropSequence(value.val, value.len, value.len, elem);
        }
        // An erased box stores its vtable separately from the allocation.
        if (self.isBoxedError(ty))
            try self.visitField(null, value.val, 0, try self.tctx.internAnyhowError(self.gpa, self.ws))
        else if (value.kind == .dyn_obj)
            try dropDynObject(self, value)
        else
            try self.visitField(null, value.val, 0, inner);
        _ = try b.call(try self.helper(.box_free), .void, &.{value.val});
        return;
    }
    if (tag == .map_ty or tag == .set_ty) {
        const elem = if (tag == .map_ty) try self.tctx.internTuple(self.gpa, &.{ inner, extra }) else inner;
        return self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), try b.load64(value.val, 16), elem);
    }
    if (tag == .vec_ty and extra == 1) {
        try self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), null, inner);
        return freeSequenceStorage(self, try b.load64(value.val, 24), try b.load64(value.val, 16), self.tctx.layoutOf(inner).size);
    }
    if (tag == .cow_ty) {
        const owned = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(try b.load64(value.val, 0), owned, done);
        b.switchToBlock(owned);
        try b.sealBlock(owned);
        const elem = if (inner == typeck.TY_STR) typeck.TY_U8 else inner;
        try self.dropSequence(try b.load64(value.val, 8), try b.load64(value.val, 16), try b.load64(value.val, 24), elem);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (tag == .vec_ty and self.isDeque(ty)) {
        const runs = try self.dequeSlices(value);
        try self.dropSequence(runs[0].val, runs[0].len, null, inner);
        return self.dropSequence(runs[1].val, runs[1].len, try b.load64(value.val, 16), inner);
    }
    if (tag == .string_ty or (tag == .vec_ty and extra == 0))
        return self.dropSequence(try b.load64(value.val, 0), try b.load64(value.val, 8), try b.load64(value.val, 16), self.bufferElem(ty));
    if (tag == .cell_ty and !self.tctx.isMaybeUninit(ty) and !self.tctx.isManuallyDrop(ty)) return self.visitField(null, value.val, 0, inner);
    if (tag == .array) return self.dropSequence(value.val, try b.constU64(extra), null, inner);
    if (tag == .tuple or tag == .option_ty or tag == .result_ty)
        return self.visitFields(null, value.val, ty);
    if (tag != .struct_ty and tag != .enum_ty) return;
    // Standard stream guards borrow their descriptors. Never close them.
    inline for (standard_streams) |stream| {
        if (self.tctx.hostType(stream.guard) == ty) return;
    }
    // Closing a pipe before wait allows the peer to observe EOF or EPIPE.
    if (self.tctx.hostType(.Command) == ty) return self.dropCommand(value.val);
    if (self.tctx.hostType(.Stdio) == ty or self.tctx.hostType(.File) == ty) return runtime_helpers.closeOwned(b, value.val, 0);
    inline for ([_]resolve.HostType{ .OwnedFd, .ChildStdin, .ChildStdout, .ChildStderr }) |owned| {
        if (self.tctx.hostType(owned) == ty) {
            _ = try self.b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try self.b.load32(value.val, 0)});
            return;
        }
    }
    if (self.tctx.structNameSym(ty)) |sym| {
        const name = self.ws.interner.get(sym);
        if (std.mem.eql(u8, name, "$mpsc::Receiver") or std.mem.eql(u8, name, "$mpsc::Sender")) {
            const ChannelState = @import("../stdlib.zig").ChannelState;
            const queue = if (value.kind == .scalar) value.val else try b.load64(value.val, 0);
            try ChannelState.drop(self, queue, std.mem.eql(u8, name, "$mpsc::Receiver"));
            if (value.kind != .scalar) try b.store64(value.val, try b.constU64(0), 0);
            return;
        }
    }
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    if (self.ws.interner.lookup("Drop")) |trait_sym| {
        if (self.ws.interner.lookup("drop")) |method| {
            if (self.lookupTraitMethod(ty, owner, trait_sym, method)) |item|
                _ = try self.emitGenericItemCall(item, ty, value, &.{}, null, typeck.TY_VOID);
        }
    }
    // Drop sees the intact value. Its mutations determine which fields remain live.
    if (value.kind == .agg_ptr)
        _ = try b.call(try self.structuralHelper(.drop, ty), .void, &.{value.val});
}

fn visitSequence(self: *FnLowerer, dest: ?ValueId, ptr: ValueId, len: ValueId, elem: TypeId, stride: u32) anyerror!void {
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const target = if (dest) |out| try b.gep(out, i, stride) else null;
    try self.visitField(target, try b.gep(ptr, i, stride), 0, elem);
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dropSequence(self: *FnLowerer, ptr: ValueId, len: ValueId, capacity: ?ValueId, elem: TypeId) anyerror!void {
    const stride = self.tctx.layoutOf(elem).size;
    if (self.mayNeedDrop(elem)) try visitSequence(self, null, ptr, len, elem, stride);
    if (capacity) |cap| try freeSequenceStorage(self, ptr, cap, stride);
}

fn freeSequenceStorage(self: *FnLowerer, ptr: ValueId, cap: ValueId, stride: u32) anyerror!void {
    const b = &self.b;
    const bytes = try b.mul(cap, try b.constU64(@max(1, stride)));
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(bytes, release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    _ = try b.call(try self.helper(.box_free), .void, &.{ptr});
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

// A destination requests a deep clone. Without one, consume each live field.
pub fn visitField(self: *FnLowerer, dest: ?ValueId, source: ValueId, offset: u32, ty: TypeId) anyerror!void {
    if (ty == typeck.TY_VOID or (dest == null and !self.mayNeedDrop(ty))) return;
    const child = try self.emitLoadTyped(source, offset, ty);
    if (dest) |out| try self.emitStoreTyped(out, offset, ty, try self.emitDeepClone(child, ty)) else try self.dropValue(child);
}

pub fn visitFields(self: *FnLowerer, dest: ?ValueId, source: ValueId, ty: TypeId) anyerror!void {
    return walkFields(self, if (dest) |out| .{ .clone = out } else .drop, source, ty);
}

pub fn hasDestructor(self: *FnLowerer, ty: TypeId) bool {
    const owner = self.tctx.structNameSym(ty) orelse return false;
    const trait_sym = self.ws.interner.lookup("Drop") orelse return false;
    const method = self.ws.interner.lookup("drop") orelse return false;
    return self.lookupTraitMethod(ty, owner, trait_sym, method) != null;
}

pub fn dropScopedFields(self: *FnLowerer, value: Val) anyerror!void {
    if (self.bufWriterInner(value.ty) != null or hasDestructor(self, value.ty)) return self.dropValue(value);
    const tag = self.tctx.types.items(.tag)[value.ty];
    // Scope guards store the address of a field, including scalar and fat boxes.
    if (tag == .box_ty and value.kind == .agg_ptr) return self.visitField(null, value.val, 0, value.ty);
    switch (tag) {
        .array, .vec_ty, .string_ty, .map_ty, .set_ty, .cow_ty, .box_ty => return self.dropValue(value),
        else => {},
    }
    if (tag == .mutex_ty or tag == .cell_ty) return @as(FieldAction, .scoped).field(self, value.val, if (tag == .mutex_ty) 8 else 0, self.tctx.types.items(.a)[value.ty]);
    try walkFields(self, .scoped, value.val, value.ty);
}

const FieldAction = union(enum) {
    scoped,
    clone: ValueId,
    drop,
    hash: struct { hasher: Val, helpers: *HashHelpers },

    fn field(action: FieldAction, self: *FnLowerer, source: ValueId, offset: u32, ty: TypeId) anyerror!void {
        if (ty == typeck.TY_VOID) return;
        switch (action) {
            .clone => |out| try self.visitField(out, source, offset, ty),
            .drop => try self.visitField(null, source, offset, ty),
            .scoped => if (needsScopeDrop(self, ty)) try dropScopedFields(self, try self.emitLoadTyped(source, offset, ty)),
            .hash => |h| try hashValue(self, try self.emitLoadTyped(source, offset, ty), h.hasher, ty, h.helpers),
        }
    }
};

pub fn walkFields(self: *FnLowerer, action: FieldAction, source: ValueId, ty: TypeId) anyerror!void {
    const tag = self.tctx.types.items(.tag)[ty];
    const data = self.tctx.types.items(.a)[ty];
    const extra = self.tctx.types.items(.b)[ty];
    if (tag == .option_ty or tag == .result_ty or tag == .enum_ty) {
        const discr = try self.b.load64(source, 0);
        switch (action) {
            .clone => |out| try self.b.store64(out, discr, 0),
            .drop, .scoped => {},
            .hash => |h| try hashScalar(self, h.hasher, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = discr }),
        }
        const count: u32 = switch (tag) {
            .option_ty => 1,
            .result_ty => 2,
            else => self.tctx.enums.items(.variant_count)[data],
        };
        const done = try self.b.createBlock();
        for (0..count) |i| {
            const vi = if (tag == .enum_ty) self.tctx.enums.items(.variant_start)[data] + i else 0;
            const len = if (tag == .enum_ty) self.tctx.enum_variants.items(.payload_len)[vi] else 1;
            if (len == 0) continue;
            const expected: u64 = switch (tag) {
                .option_ty => 1,
                .result_ty => i,
                else => self.tctx.enum_variants.items(.discr)[vi],
            };
            const active = try self.b.createBlock();
            const next = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_eq, discr, try self.b.constU64(expected)), active, next);
            self.b.switchToBlock(active);
            try self.b.sealBlock(active);
            var offset: u32 = 8;
            for (0..len) |j| {
                const pt = if (tag == .enum_ty)
                    self.tctx.enum_payload_tys.items[self.tctx.enum_variants.items(.payload_start)[vi] + j]
                else if (i == 0) data else extra;
                const layout = self.tctx.layoutOf(pt);
                offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
                try action.field(self, source, offset, pt);
                offset += layout.size;
            }
            try self.b.jump(done);
            self.b.switchToBlock(next);
            try self.b.sealBlock(next);
        }
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    } else if (tag == .struct_ty or tag == .tuple) {
        const count = if (tag == .tuple) extra else self.tctx.structs.items(.field_len)[data];
        for (0..count) |i| {
            const field = self.tupleField(ty, @intCast(i)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            try action.field(self, source, field.offset, field.ty);
        }
    } else if (action == .clone) {
        const out = action.clone;
        if (tag == .array and !canCopyArrayElement(self, data)) {
            const layout = self.tctx.layoutOf(data);
            const stride = std.mem.alignForward(u32, layout.size, @max(1, layout.@"align"));
            if (extra > 8) return visitSequence(self, out, source, try self.b.constU64(extra), data, stride);
            for (0..extra) |i| try self.visitField(out, source, @as(u32, @intCast(i)) * stride, data);
            return;
        }
        try self.emitCopyBytes(out, source, self.tctx.layoutOf(ty).size);
    }
}

fn canCopyArrayElement(self: *FnLowerer, ty: TypeId) bool {
    const tc = self.tctx;
    if (tc.isInt(ty) or tc.isFloat(ty) or ty == typeck.TY_BOOL or ty == typeck.TY_CHAR or ty == typeck.TY_VOID) return true;
    if (tc.types.items(.tag)[ty] != .enum_ty or tc.enumHasPayload(ty)) return false;
    const owner = tc.structNameSym(ty) orelse return true;
    const sym = self.ws.interner.lookup("clone") orelse return true;
    return self.lookupReceiverMethod(ty, owner, sym) == null;
}

/// Passing a Box transfers ownership even when its ABI is a single pointer.
pub fn movesByValue(tc: *const typeck.TypeContext, ty: typeck.TypeId) bool {
    if (ty >= tc.types.len) return false;
    return switch (tc.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut => false,
        else => true,
    };
}
