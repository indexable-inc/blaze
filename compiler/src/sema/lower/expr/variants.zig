const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const isPairType = root.isPairType;
const FnLowerer = root.FnLowerer;
const typeHasUnknown = FnLowerer.typeHasUnknown;

pub fn zeroedSlot(self: *FnLowerer, ty: TypeId) !ValueId {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(@max(1, layout.size), layout.@"align");
    const zero = try self.b.constU64(0);
    var off: u32 = 0;
    while (layout.size - off >= 8) : (off += 8) try self.b.store64(slot, zero, off);
    while (off < layout.size) : (off += 1) try self.b.store8(slot, zero, off);
    return slot;
}

pub const BoundTag = enum(u64) { Included, Excluded, Unbounded };

// Tuple bounds carry runtime discriminants. Skip absent payloads before
// loading them, since the element may itself contain references.
pub fn tupleBound(self: *FnLowerer, ptr: ValueId, field: typeck.FieldLoc, elem: TypeId, item: ?Val, start: bool) anyerror!Val {
    const b = &self.b;
    const tag = try b.load64(ptr, field.offset);
    const offset = field.offset + std.mem.alignForward(u32, 8, @max(1, self.tctx.layoutOf(elem).@"align"));
    const probe = item orelse {
        const ref = try self.tctx.internRef(self.gpa, elem, false);
        const ty = try self.tctx.internBound(self.gpa, self.ws, ref);
        const slot = try self.emitEnumSlot(ty, 0);
        try b.store64(slot, tag, 0);
        try b.store64(slot, try b.gep(ptr, try b.constU64(offset), 1), 8);
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    };
    const unbounded = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(BoundTag.Unbounded)));
    const result = self.allocVarId();
    const bounded = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(result, b.current_block, unbounded);
    try b.branch(unbounded, done, bounded);
    b.switchToBlock(bounded);
    try b.sealBlock(bounded);
    const value = try self.emitLoadTyped(ptr, offset, elem);
    const order = if (start) try self.compareKeys(value, probe) else try self.compareKeys(probe, value);
    const included = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(BoundTag.Included)));
    try b.writeVar(result, b.current_block, try b.bitOr(order.less, try b.bitAnd(included, order.equal)));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(result, done) };
}

pub fn emitBound(self: *FnLowerer, elem: TypeId, tag: BoundTag, payload: ?Val) !Val {
    const ty = try self.tctx.internBound(self.gpa, self.ws, elem);
    const name = try self.ws.interner.intern(self.gpa, @tagName(tag));
    const loc = self.tctx.lookupEnumVariant(ty, name) orelse return error.UnsupportedConstruct;
    return self.emitEnumVariant(ty, loc, if (payload) |v| &.{v} else &.{});
}

pub fn emitEnumSlot(self: *FnLowerer, enum_ty: TypeId, discr: u64) !ValueId {
    const slot = try self.zeroedSlot(enum_ty);
    try self.b.store64(slot, try self.b.constU64(discr), 0);
    return slot;
}

pub fn emitEnumVariant(self: *FnLowerer, enum_ty: TypeId, vloc: typeck.EnumVariantLoc, arg_vals: []const Val) !Val {
    if (!self.tctx.enumHasPayload(enum_ty)) {
        return .{ .kind = .scalar, .ty = enum_ty, .val = try self.b.constU64(vloc.discr) };
    }
    const slot = try self.emitEnumSlot(enum_ty, vloc.discr);
    var off: u32 = 8;
    for (arg_vals, 0..) |av, idx| {
        const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else av.ty;
        const pl = self.tctx.layoutOf(pt);
        const al = @max(pl.@"align", 1);
        off = (off +| (al - 1)) & ~(al - 1);
        try self.emitStoreTyped(slot, off, pt, av);
        off +|= pl.size;
    }
    return .{ .kind = .agg_ptr, .ty = enum_ty, .val = slot };
}

pub fn emitOptionNone(self: *FnLowerer, hint_ty: TypeId) !Val {
    const opt_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        hint_ty
    else
        try self.tctx.internOption(self.gpa, typeck.TY_USIZE);
    const layout = self.tctx.layoutOf(opt_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const z = try self.b.constU64(0);
    try self.b.store64(slot, z, 0); // tag = 0 (None)
    if (layout.size >= 16) try self.b.store64(slot, z, 8);
    if (isPairType(self.tctx, self.tctx.types.items(.a)[opt_ty])) try self.b.store64(slot, z, 16);
    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
}

pub fn emitOptionSome(self: *FnLowerer, inner_val: Val, hint_ty: TypeId) !Val {
    const inner_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        self.tctx.types.items(.a)[hint_ty]
    else
        inner_val.ty;
    const payload_ty = if (typeHasUnknown(self.tctx, inner_ty)) try self.unifyTypes(inner_ty, inner_val.ty) else inner_ty;
    return self.emitTaggedOption(inner_val, payload_ty, try self.b.constU64(1));
}

fn storeTaggedPayload(self: *FnLowerer, slot: ValueId, size: u64, ty: TypeId, value: Val) !void {
    // Aggregate copies can read the entire word even for narrow literals.
    if (size >= 16 and value.kind == .scalar and self.tctx.layoutOf(ty).size < 8)
        try self.b.store64(slot, try self.b.constU64(0), 8);
    try self.emitStoreTyped(slot, 8, ty, value);
}

pub fn emitTaggedOption(self: *FnLowerer, inner_val: Val, inner_ty: TypeId, present: ValueId) !Val {
    const opt_ty = try self.tctx.internOption(self.gpa, inner_ty);
    const layout = self.tctx.layoutOf(opt_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, present, 0);
    try storeTaggedPayload(self, slot, layout.size, inner_ty, inner_val);
    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
}

pub fn emitResultOk(self: *FnLowerer, ok_val: Val, hint_ty: TypeId) !Val {
    var ok_ty = ok_val.ty;
    var err_ty: TypeId = typeck.TY_VOID;
    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
        const h_ok = self.tctx.types.items(.a)[hint_ty];
        if (h_ok != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_ok] != .generic_param) ok_ty = if (typeHasUnknown(self.tctx, h_ok)) try self.unifyTypes(h_ok, ok_val.ty) else h_ok;
        err_ty = self.tctx.types.items(.b)[hint_ty];
    }
    const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
    const layout = self.tctx.layoutOf(res_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const z = try self.b.constU64(0);
    try self.b.store64(slot, z, 0); // tag = 0 (Ok)
    if (ok_ty != typeck.TY_VOID) {
        try storeTaggedPayload(self, slot, layout.size, ok_ty, ok_val);
    }
    return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
}

pub fn emitResultErr(self: *FnLowerer, err_val: Val, hint_ty: TypeId) !Val {
    var ok_ty: TypeId = typeck.TY_VOID;
    var err_ty = err_val.ty;
    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
        ok_ty = self.tctx.types.items(.a)[hint_ty];
        const h_err = self.tctx.types.items(.b)[hint_ty];
        if (h_err != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_err] != .generic_param) err_ty = if (typeHasUnknown(self.tctx, h_err)) try self.unifyTypes(h_err, err_val.ty) else h_err;
    }
    const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
    const layout = self.tctx.layoutOf(res_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const one = try self.b.constU64(1);
    try self.b.store64(slot, one, 0); // tag = 1 (Err)
    if (err_ty != typeck.TY_VOID) {
        const payload = if (err_val.ty != err_ty and self.isAnyhowError(err_ty))
            try self.eraseError(err_val, err_ty)
        else if (err_val.ty != err_ty and self.isBoxedError(err_ty))
            try self.boxErrorMessage(err_ty, err_val)
        else
            err_val;
        try storeTaggedPayload(self, slot, layout.size, err_ty, payload);
    }
    return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
}
