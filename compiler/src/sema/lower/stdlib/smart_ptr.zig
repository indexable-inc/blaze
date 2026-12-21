const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const TypeId = root.TypeId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;

pub fn boxValue(self: *FnLowerer, owner: []const u8, value: Val, hint_ty: TypeId, inner_hint: TypeId) anyerror!Val {
    var iv = value;
    if (self.isBoxedError(hint_ty)) return self.boxErrorMessage(hint_ty, iv);
    if (self.tctx.dynIteratorItem(self.ws, inner_hint)) |item| {
        if (iv.ty == hint_ty and iv.kind == .dyn_obj) return iv;
        if (self.iterators.get(iv.val)) |spec|
            return try self.reifyLazyIterator(spec, item) orelse return error.UnsupportedConstruct;
    }
    // A local adapter handle cannot escape its SSA frame in a box.
    if (self.tctx.types.items(.tag)[inner_hint] == .vec_ty and self.tctx.types.items(.b)[inner_hint] == 1) {
        iv = try self.iteratorArgument(iv, self.bufferElem(inner_hint));
        if (iv.ty != inner_hint) return error.UnsupportedConstruct;
    }
    // A function item uses the borrowed callable ABI with no environment.
    if (self.tctx.types.items(.tag)[inner_hint] == .dyn_callable and
        self.tctx.types.items(.tag)[iv.ty] == .fn_ptr and std.mem.eql(u8, owner, "Box"))
    {
        if (iv.ty != self.tctx.types.items(.a)[inner_hint]) return error.UnsupportedConstruct;
        return .{ .kind = .dyn_obj, .ty = hint_ty, .val = try self.b.constU64(0), .len = iv.val };
    }
    // Keep concrete closure identity until a trait-object coercion.
    // A dyn layout cannot hold an arbitrary inline environment.
    if (self.tctx.types.items(.tag)[inner_hint] == .dyn_callable and
        self.tctx.types.items(.tag)[iv.ty] != .closure_ty) return error.UnsupportedConstruct;
    const unsize = self.tctx.types.items(.tag)[inner_hint] == .dyn_trait;
    const inner_ty = if (unsize or self.tctx.types.items(.tag)[iv.ty] == .closure_ty or inner_hint == typeck.TY_ERROR or FnLowerer.typeHasParam(self.tctx, inner_hint)) iv.ty else inner_hint;
    const layout = self.tctx.layoutOf(inner_ty);
    const shared = !std.mem.eql(u8, owner, "Box");
    const header: u64 = if (shared) 16 else 0;
    // Tagged pointers use all low bits guaranteed by the payload layout.
    const mask: u64 = if (layout.@"align" > 16) layout.@"align" - 1 else 0;
    const base = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(mask + header + @max(layout.size, 8))});
    const raw = if (mask == 0) base else blk: {
        const end = try self.b.add(base, try self.b.constU64(mask + header));
        const payload = try self.b.bitAnd(end, try self.b.constU64(~mask));
        break :blk try self.b.sub(payload, try self.b.constU64(header));
    };
    const heap_ptr = if (shared) blk: {
        const one = try self.b.constU64(1);
        try self.b.store64(raw, one, 0);
        try self.b.store64(raw, one, 8);
        break :blk try self.b.gep(raw, try self.b.constU64(header), 1);
    } else raw;
    try self.emitStoreTyped(heap_ptr, 0, inner_ty, iv);
    const boxed_ty = if (shared) try self.tctx.internArc(self.gpa, inner_ty) else try self.tctx.internBox(self.gpa, inner_ty);
    const boxed = Val{ .kind = .scalar, .ty = boxed_ty, .val = heap_ptr };
    if (unsize or self.tctx.types.items(.tag)[inner_hint] == .dyn_callable) return self.coercePair(boxed, hint_ty);
    return boxed;
}

pub fn boxSlice(self: *FnLowerer, input: Val, owner: []const u8, hint: TypeId) anyerror!Val {
    if (self.tctx.types.items(.tag)[input.ty] == .array and (hint == typeck.TY_ERROR or input.ty == hint))
        return boxValue(self, owner, input, typeck.TY_ERROR, input.ty);
    const source = try self.loadThroughRefs(input);
    const tag = self.tctx.types.items(.tag)[source.ty];
    const string = tag == .string_ty or self.tctx.derefAll(source.ty) == typeck.TY_STR;
    const elem = if (string) typeck.TY_U8 else switch (tag) {
        .array, .vec_ty => self.bufferElem(source.ty),
        else => self.tctx.sliceElemType(source.ty) orelse return error.UnsupportedConstruct,
    };
    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const inner = if (string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem);
    if (hint != typeck.TY_ERROR and hint != inner) return error.UnsupportedConstruct;

    var slice = try self.coerceToByteSlice(source);
    const layout = self.tctx.layoutOf(elem);
    const b = &self.b;
    const dangling = try b.constU64(layout.@"align");
    if (input.ty == source.ty and (tag == .vec_ty or tag == .string_ty)) {
        // Move the allocation, preserving a non-null pointer even for empty buffers.
        const empty = try b.cmp(.cmp_eq, slice.val, try b.constU64(0));
        slice.val = try b.select(.ptr, empty, dangling, slice.val);
    } else {
        // Borrowed data may point into the caller's frame. Allocate exactly
        // the owned extent and clone elements using the same rules as Vec.
        const stride = @max(1, layout.size);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, slice.len, try b.constU64(@as(u64, std.math.maxInt(i64)) / stride)));
        const bytes = try b.mul(slice.len, try b.constU64(stride));
        const copy = try b.createBlock();
        const done = try b.createBlock();
        const data = self.allocVarId();
        try b.writeVar(data, b.current_block, dangling);
        try b.branch(bytes, copy, done);
        b.switchToBlock(copy);
        try b.sealBlock(copy);
        const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
        if (self.tctx.types.items(.tag)[elem] == .prim)
            try self.moveBytes(ptr, slice.val, bytes, null)
        else
            try self.transferElements(ptr, slice, elem, .clone);
        try b.writeVar(data, b.current_block, ptr);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        slice.val = try b.readVar(data, done);
    }
    slice.ty = if (std.mem.eql(u8, owner, "Box")) try self.tctx.internBox(self.gpa, inner) else try self.tctx.internArc(self.gpa, inner);
    return slice;
}

pub fn isCopyPayload(self: *FnLowerer, ty: TypeId) !bool {
    if (self.tctx.isManuallyDrop(ty)) return self.isCopyPayload(self.tctx.types.items(.a)[ty]);
    if (self.tctx.wrappingInner(ty)) |inner| return self.isCopyPayload(inner);
    const a = self.tctx.types.items(.a)[ty];
    const b = self.tctx.types.items(.b)[ty];
    switch (self.tctx.types.items(.tag)[ty]) {
        .prim, .ref_imm, .ptr_const, .ptr_mut, .fn_ptr => return true,
        .array, .option_ty => return self.isCopyPayload(a),
        .result_ty => return try self.isCopyPayload(a) and try self.isCopyPayload(b),
        .tuple => {
            for (self.tctx.extra_types.items[a .. a + b]) |elem| {
                if (!try self.isCopyPayload(elem)) return false;
            }
            return true;
        },
        .struct_ty, .enum_ty => {
            const decl = receiverItem(self.tctx, ty);
            if (decl == NONE) return false;
            const derives = self.res.item_derives.get(decl) orelse parser.DeriveFlags{};
            return derives.copy or self.res.hasItemTraitImpl(decl, try self.ws.interner.intern(self.gpa, "Copy"));
        },
        else => return false,
    }
}

pub fn cellValue(self: *FnLowerer, value: Val, ty: TypeId) !Val {
    const inner = self.tctx.types.items(.a)[ty];
    const layout = self.tctx.layoutOf(inner);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
    try self.emitStoreTyped(slot, 0, inner, value);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn needsDrop(self: *FnLowerer, ty: TypeId) !bool {
    var seen: std.AutoHashMapUnmanaged(TypeId, void) = .empty;
    defer seen.deinit(self.gpa);
    return reachesDestructor(self, ty, &seen);
}

// This is a reachability query. Each type's outgoing edges need visiting once,
// even if a recursive field points back to an ancestor still being examined.
fn reachesDestructor(self: *FnLowerer, ty: TypeId, seen: *std.AutoHashMapUnmanaged(TypeId, void)) !bool {
    if (self.bufWriterInner(ty) != null) return true;
    const ctx = self.tctx;
    const row = ctx.types.get(ty);
    switch (row.tag) {
        .prim, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .fn_ptr, .atomic_ty, .metadata_ty => return false,
        .vec_ty, .string_ty, .box_ty, .weak_ty, .map_ty, .set_ty, .cow_ty, .read_dir_ty, .dir_entry_ty, .dyn_trait, .dyn_callable => return true,
        // An unresolved parameter can own resources.
        .generic_param, .type_var => return true,
        .cell_ty => if (ctx.isManuallyDrop(ty) or ctx.isMaybeUninit(ty)) return false,
        .array => if (row.b == 0) return false,
        .via, .slice, .range_ty, .option_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty, .closure_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
    }
    if ((try seen.getOrPut(self.gpa, ty)).found_existing) return false;
    if (row.tag == .struct_ty or row.tag == .enum_ty) {
        for ([_]resolve.HostType{ .OwnedFd, .File, .Stdio, .ChildStdin, .ChildStdout, .ChildStderr, .Command, .Child, .Output }) |kind| {
            if (ctx.hostType(kind) == ty) return true;
        }
        const item = receiverItem(ctx, ty);
        if (item != NONE) {
            if (self.ws.interner.lookup("Drop")) |sym| {
                if (self.res.hasItemTraitImpl(item, sym)) return true;
            }
        }
        if (row.tag == .struct_ty) {
            const record = ctx.structs.get(row.a);
            const name = self.ws.interner.get(record.name);
            if (std.mem.eql(u8, name, "$net::TcpStream") or std.mem.eql(u8, name, "$net::TcpListener")) return true;
            for (ctx.fields.items(.ty)[record.field_start..][0..record.field_len]) |field| {
                if (try reachesDestructor(self, field, seen)) return true;
            }
        } else {
            const record = ctx.enums.get(row.a);
            for (record.variant_start..record.variant_start + record.variant_count) |i| {
                const variant = ctx.enum_variants.get(i);
                for (ctx.enum_payload_tys.items[variant.payload_start..][0..variant.payload_len]) |field| {
                    if (try reachesDestructor(self, field, seen)) return true;
                }
            }
        }
        return false;
    }
    if (row.tag == .tuple) {
        for (ctx.extra_types.items[row.a..][0..row.b]) |elem| {
            if (try reachesDestructor(self, elem, seen)) return true;
        }
        return false;
    }
    if (row.tag == .closure_ty) return reachesDestructor(self, row.b, seen);
    if (row.tag == .result_ty and try reachesDestructor(self, row.b, seen)) return true;
    return reachesDestructor(self, row.a, seen);
}
