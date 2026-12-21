const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const lookupIndexImpl = root.lookupIndexImpl;
const ensureMonoFn = root.ensureMonoFn;
const isPtrType = root.isPtrType;
const FnLowerer = root.FnLowerer;
const tuplePatternField = @import("patterns.zig").tuplePatternField;

pub const LvalueAddr = struct {
    ptr: ValueId,
    ty: TypeId,
    // Metadata belongs to the reference, never to the inline tail bytes.
    tail_len: ?ValueId = null,
    deref_string: bool = false,
};

pub fn borrowUnsizedPlace(self: *FnLowerer, place: LvalueAddr, mutable: bool) !Val {
    const ty = try self.tctx.internRef(self.gpa, place.ty, mutable);
    return .{ .kind = .slice, .ty = ty, .val = place.ptr, .len = place.tail_len orelse return error.UnsupportedConstruct };
}

pub const PlaceUse = enum { shared, mutable, receiver };

const MethodRecvPlace = struct {
    owner: ?*FnLowerer = null,
    ptr: ValueId = NONE,
    ty: TypeId = typeck.TY_ERROR,
};

pub threadlocal var method_recv_place: MethodRecvPlace = .{};

pub fn takeMethodRecvPlace(self: *FnLowerer, target: TypeId) ?ValueId {
    const place = method_recv_place;
    if (place.owner != self or place.ty != target or place.ptr == NONE) return null;
    method_recv_place = .{};
    return place.ptr;
}

pub fn lowerPlaceAddr(self: *FnLowerer, node: NodeIndex, use: PlaceUse) anyerror!?LvalueAddr {
    const addr = try lowerPlaceAddrImpl(self, node, use);
    if (use == .receiver) {
        method_recv_place = .{};
        if (addr) |lv| {
            if (self.tctx.types.items(.tag)[lv.ty] == .box_ty and self.tctx.isFatDyn(lv.ty))
                method_recv_place = .{ .owner = self, .ptr = lv.ptr, .ty = lv.ty };
        }
    }
    return addr;
}

fn lowerPlaceAddrImpl(self: *FnLowerer, node: NodeIndex, use: PlaceUse) anyerror!?LvalueAddr {
    const shared = use == .shared;
    const a = self.ast();
    const tag = a.nodes.items(.tag)[node];
    const main_tok = a.nodes.items(.main_tok)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];

    switch (tag) {
        .expr_paren => return self.lowerPlaceAddr(lhs, use),
        .expr_path => {
            const segs = self.collectPathSegments(lhs, rhs);
            if (segs.len == 0) return null;
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
            const local = if (segs.len == 1) self.lookupLocal(sym) else null;
            const loc = local orelse {
                const item = if (segs.len == 1)
                    self.lookupScopedConst(sym) orelse return null
                else blk: {
                    const scope = try self.moduleScope(segs.toks[0 .. segs.len - 1]) orelse return null;
                    break :blk self.res.lookupInScope(scope, sym) orelse return null;
                };
                if (self.res.items.items(.kind)[item] != .static_def) return null;
                const fi = self.res.items.items(.file_id)[item];
                const decl = self.res.items.items(.ast_node)[item];
                const kw = self.ws.files.items(.ast)[fi].nodes.items(.main_tok)[decl];
                if (!shared and self.ws.files.items(.lexed)[fi].tokens.items(.tag)[kw + 1] != .kw_mut) return null;
                const place = try self.lowerItemAccess(item, .address, typeck.TY_ERROR);
                if (place.lazy_payload_ref) return null;
                return .{ .ptr = place.val, .ty = place.ty };
            };
            if (loc.iterator_handle) |ptr| return .{ .ptr = ptr, .ty = self.tctx.derefType(loc.ty) };
            if (loc.kind == .agg_slot or loc.kind == .slice_slot or loc.kind == .dyn_slot) {
                return .{ .ptr = loc.slot_a, .ty = loc.ty };
            }
            // Projecting a raw pointer local here would dispatch methods
            // on its aggregate pointee instead of the pointer itself.
            if (use == .receiver) {
                const local_tag = self.tctx.types.items(.tag)[loc.ty];
                if (local_tag == .ptr_const or local_tag == .ptr_mut) return null;
            }
            if (loc.kind == .scalar_slot) {
                if (isPtrType(self.tctx, loc.ty) and self.tctx.types.items(.tag)[loc.ty] != .box_ty) {
                    return .{
                        .ptr = try self.b.load64(loc.slot_a, 0),
                        .ty = self.tctx.derefType(loc.ty),
                    };
                }
                return .{ .ptr = loc.slot_a, .ty = loc.ty };
            }
            if (loc.kind == .scalar_var and isPtrType(self.tctx, loc.ty)) {
                return .{
                    .ptr = try self.b.readVar(loc.slot_a, self.b.current_block),
                    .ty = self.tctx.derefType(loc.ty),
                };
            }
            return null;
        },
        .expr_unary => {
            if (self.lexed().tokens.items(.tag)[main_tok] == .star) {
                const operand = try self.lowerExpr(lhs);
                const pv = try self.overloadedDeref(operand, use == .mutable) orelse operand;
                if (self.tctx.isDstRef(pv.ty)) return try self.derefPlace(pv);
                if (pv.kind == .slice or (pv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[pv.ty] == .cow_ty)) return null;
                return try self.derefPlace(pv);
            }
            return null;
        },
        .expr_field => {
            const base_lv = (try self.lowerPlaceAddr(lhs, use)) orelse blk: {
                const bv = try self.lowerExpr(lhs);
                if (self.tctx.isDstRef(bv.ty)) break :blk try self.derefPlace(bv);
                break :blk LvalueAddr{ .ptr = try self.toScalar(bv), .ty = self.tctx.derefType(bv.ty) };
            };
            return self.applyFieldOffset(base_lv, main_tok);
        },
        .expr_index => {
            if (a.nodes.items(.tag)[rhs] == .expr_range) return null;
            const reference = try self.lowerIndexReference(lhs, rhs, use == .mutable);
            if (reference.kind == .slice) return null;
            return .{ .ptr = reference.val, .ty = self.tctx.derefType(reference.ty) };
        },
        else => return null,
    }
}

pub fn requireMutablePath(self: *FnLowerer, initial: TypeId, target: TypeId) !void {
    var source = initial;
    while (source != target) {
        switch (self.tctx.types.items(.tag)[source]) {
            .ref_mut => {},
            .box_ty => if (self.tctx.types.items(.b)[source] == 1) return error.UnsupportedConstruct,
            else => return error.UnsupportedConstruct,
        }
        source = self.tctx.derefType(source);
    }
}

pub fn lowerIndexBase(self: *FnLowerer, node: NodeIndex, hint: TypeId, mutable: bool) anyerror!Val {
    var base = try self.lowerExprWithHint(node, hint);
    if (self.recovering and base.ty == typeck.TY_ERROR) return self.poisonVal();
    var depth: usize = 0;
    while (base.kind != .slice) {
        const ty = self.tctx.derefAll(base.ty);
        // derefAll stops at the primitive &[u8], before the unsized slice.
        if (ty == typeck.TY_SLICE_U8 and !mutable) return self.loadThroughRefs(base);
        if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .slice or self.tctx.types.items(.tag)[ty] == .array) {
            if (mutable) try self.requireMutablePath(base.ty, ty);
            return self.loadThroughRefs(base);
        }
        switch (self.tctx.types.items(.tag)[ty]) {
            .struct_ty, .enum_ty => {},
            else => return base,
        }
        if (depth == 8) return error.UnsupportedConstruct;
        base = try self.derefIndexBase(base, ty, mutable);
        depth += 1;
    }
    if (mutable and self.tctx.types.items(.tag)[base.ty] == .box_ty)
        try self.requireMutablePath(base.ty, self.tctx.derefType(base.ty));
    return base;
}

pub fn derefIndexBase(self: *FnLowerer, base: Val, ty: TypeId, mutable: bool) anyerror!Val {
    if (mutable) try self.requireMutablePath(base.ty, ty);
    const receiver = try self.loadThroughRefs(base);
    return self.derefPayload(receiver.val, ty, mutable);
}

pub fn lowerIndexReference(self: *FnLowerer, node: NodeIndex, index: NodeIndex, mutable: bool) anyerror!Val {
    const nodes = self.ast().nodes;
    const base = if (!mutable and nodes.items(.tag)[node] == .expr_path)
        try @import("paths.zig").lowerPathForAccess(self, node, nodes.items(.lhs)[node], nodes.items(.rhs)[node], typeck.TY_ERROR, .read_index)
    else
        try self.lowerExpr(node);
    if (self.recovering and base.ty == typeck.TY_ERROR) return self.poisonVal();
    return self.lowerIndexAddrWithVal(base, try self.lowerExpr(index), mutable);
}

// Q in impl<Q> Index<&Q> need not appear in Self. Match the method's
// borrowed parameter and keep its binding in the specialization key.
fn borrowedIndex(self: *FnLowerer, ty: TypeId, idx: Val, mutable: bool) !?root.FnId {
    const trait = self.ws.interner.lookup(if (mutable) "IndexMut" else "Index") orelse return null;
    const name = self.ws.interner.lookup(if (mutable) "index_mut" else "index") orelse return null;
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const item = self.lookupTraitMethod(ty, owner, trait, name) orelse return null;
    const fi = self.res.items.items(.file_id)[item];
    const ast = &self.ws.files.items(.ast)[fi];
    const info = ast.fnInfo(self.res.items.items(.ast_node)[item]);
    if (info.params.len != 2) return null;
    const param = ast.nodes.items(.rhs)[info.params[1]];
    if (param == parser.null_node or ast.nodes.items(.tag)[param] != .ty_ref) return null;
    var subst = try root.implReceiverSubst(self.gpa, self.ws, self.res, self.tctx, item, ty);
    if (try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, param, &subst) == idx.ty)
        return try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const inner = ast.nodes.get(ast.nodes.items(.lhs)[param]);
    if (inner.tag != .ty_path or inner.rhs != inner.lhs + 1) return null;
    const sym = self.ws.interner.lookup(root.resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], inner.lhs)) orelse return null;
    const generics = try typeck.extractImplGenericParams(self.gpa, self.ws, fi, self.res.items.items(.impl_node)[item]);
    const slot = FnLowerer.genericIndex(generics, sym) orelse return null;
    const q = self.tctx.derefType(idx.ty);
    if (subst.lookup(sym) != null) return null;
    if (subst.len == subst.params.len) return error.TooManyParams;
    subst.add(sym, q);
    if (try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, param, &subst) != idx.ty) return null;
    var args: [4]TypeId = @splat(typeck.TY_ERROR);
    args[slot] = q;
    const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, args);
    // The shared mono resolver only binds impl-only arguments for From.
    var spec = self.out.fn_specs.items[id];
    if (spec.subst.lookup(sym) == null) {
        if (self.out.wave_parent != null) return error.RequiresOwner;
        spec.subst = subst;
        spec.params[1].ty = idx.ty;
        spec.ret_ty = try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, info.ret_ty, &subst);
        self.out.fn_abis.items[id] = try root.computeFnAbiFromSpec(self.tctx, item, id, &spec);
        self.out.fn_specs.items[id] = spec;
    }
    return id;
}

// Keep fat references intact until the caller chooses to borrow, load or store.
pub fn lowerIndexAddrWithVal(self: *FnLowerer, initial: Val, idx: Val, mutable: bool) anyerror!Val {
    if (self.recovering and initial.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.recovering and idx.ty == typeck.TY_ERROR) return self.poisonVal();
    var indexed = initial;
    const idx_ty = self.tctx.derefAll(idx.ty);
    var depth: usize = 0;
    while (true) : (depth += 1) {
        const ty = self.tctx.derefAll(indexed.ty);
        const tag = self.tctx.types.items(.tag)[ty];
        if (ty == typeck.TY_STR or tag == .slice or tag == .array) {
            if (mutable) try self.requireMutablePath(indexed.ty, ty);
            indexed = try self.loadThroughRefs(indexed);
        }
        if (tag == .map_ty) {
            const ptr = try self.collectionAccess(indexed, idx, .index, null, .{});
            return .{ .kind = .scalar, .val = ptr.val, .ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.b)[ty], mutable) };
        }
        const nominal = tag == .struct_ty or tag == .enum_ty;
        if (idx.kind == .agg_ptr and !nominal) {
            if (self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
                var view = try self.sliceAccess(indexed, parser.null_node, .{ .range = idx }, .checked);
                if (mutable) view.ty = try self.mutableSliceRef(view.ty);
                return view;
            }
            const start_sym = try self.ws.interner.intern(self.gpa, "start");
            const end_sym = try self.ws.interner.intern(self.gpa, "end");
            if (self.tctx.lookupStructField(idx.ty, start_sym)) |sf| {
                if (self.tctx.lookupStructField(idx.ty, end_sym)) |ef| {
                    const start_v = try self.toScalar(try self.emitLoadTyped(idx.val, sf.offset, sf.ty));
                    const end_v = try self.toScalar(try self.emitLoadTyped(idx.val, ef.offset, ef.ty));
                    return self.lowerSliceWithBounds(indexed, start_v, end_v);
                }
            }
        }
        if (nominal or !self.tctx.isInt(idx_ty)) {
            if (try lookupIndexImpl(self.gpa, self.ws, self.res, self.tctx, ty, if (nominal) idx.ty else idx_ty, mutable)) |item| {
                if (mutable) try self.requireMutablePath(indexed.ty, ty);
                const ast_file = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
                const info = ast_file.implInfo(self.res.items.items(.impl_node)[item]);
                var recv = indexed;
                var owner = ty;
                if (ast_file.nodes.items(.tag)[info.self_ty] == .ty_slice) {
                    recv = try self.coerceToByteSlice(indexed);
                    const elem = self.tctx.sliceElemType(recv.ty) orelse return error.UnsupportedConstruct;
                    owner = try self.tctx.internSlice(self.gpa, elem);
                    recv.ty = try self.tctx.internRef(self.gpa, owner, mutable);
                }
                const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, owner, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(callee, recv, &.{if (nominal) idx else try self.loadThroughRefs(idx)});
            }
            const key_tag = self.tctx.types.items(.tag)[idx.ty];
            if (nominal and (key_tag == .ref_imm or key_tag == .ref_mut)) {
                if (try borrowedIndex(self, ty, idx, mutable)) |callee| {
                    if (mutable) try self.requireMutablePath(indexed.ty, ty);
                    return self.emitPreEvaluatedCall(callee, indexed, &.{idx});
                }
            }
        }
        if (!nominal) break;
        if (depth == 8) return error.UnsupportedConstruct;
        indexed = try self.derefIndexBase(indexed, ty, mutable);
    }
    if (idx.kind == .agg_ptr) return error.UnsupportedConstruct;
    if (self.isDeque(indexed.ty)) {
        const i = try self.toScalar(idx);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, i, try self.b.load64(indexed.val, 8)));
        const ref = try self.tctx.internRef(self.gpa, self.bufferElem(indexed.ty), mutable);
        return .{ .kind = .scalar, .val = try self.dequePtr(indexed, i), .ty = ref };
    }
    const base = try self.coerceToByteSlice(indexed);
    const idx_v = try self.toScalar(idx);
    try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, base.len));
    const elem = self.tctx.sliceElemType(base.ty) orelse return error.UnsupportedConstruct;
    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
    return .{ .kind = .scalar, .val = try self.b.gep(base.val, idx_v, stride), .ty = try self.tctx.internRef(self.gpa, elem, mutable) };
}

pub fn tupleField(self: *FnLowerer, ty: TypeId, idx: u32) ?typeck.FieldLoc {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .tuple or idx >= self.tctx.types.items(.b)[ty]) return null;
    const start = self.tctx.types.items(.a)[ty];
    var offset: u32 = 0;
    for (self.tctx.extra_types.items[start .. start + idx + 1], 0..) |elem, i| {
        const layout = self.tctx.layoutOf(elem);
        offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
        if (i == idx) return .{ .index = idx, .offset = offset, .ty = elem };
        offset += layout.size;
    }
    return null;
}

fn fieldBase(self: *FnLowerer, base_in: LvalueAddr) !LvalueAddr {
    var cur = base_in;
    cur.ty = self.tctx.resolveType(cur.ty);
    while (isPtrType(self.tctx, cur.ty) or self.tctx.isManuallyDrop(cur.ty)) {
        if (self.tctx.isManuallyDrop(cur.ty)) {
            cur.ty = self.tctx.types.items(.a)[cur.ty];
            continue;
        }
        cur.ptr = try self.b.load64(cur.ptr, 0);
        cur.ty = self.tctx.resolveType(self.tctx.derefType(cur.ty));
    }
    if (self.tctx.isDstRef(cur.ty))
        cur = try self.derefPlace(try self.emitLoadTyped(cur.ptr, 0, cur.ty));
    return cur;
}

pub fn applyFieldOffset(self: *FnLowerer, base_in: LvalueAddr, field_tok: u32) !?LvalueAddr {
    const ftag = self.lexed().tokens.items(.tag)[field_tok];
    const ftxt = self.tokSlice(field_tok);
    var cur = try fieldBase(self, base_in);
    if (cur.ty < self.tctx.types.len and self.tctx.types.items(.tag)[cur.ty] == .range_ty) {
        const shape = self.tctx.rangeKind(cur.ty);
        if (std.mem.eql(u8, ftxt, "end") and shape.hasEnd()) {
            cur.ptr = try self.b.gep(cur.ptr, try self.b.constU64(self.tctx.rangeStride(cur.ty)), 1);
        } else if (!shape.hasStart() or !std.mem.eql(u8, ftxt, "start")) return null;
        cur.ty = self.tctx.types.items(.a)[cur.ty];
        return cur;
    }
    if (ftag == .int_lit or ftag == .float_lit) {
        var it = std.mem.splitScalar(u8, ftxt, '.');
        while (it.next()) |part| {
            // The lexer packs adjacent tuple projections into one float token.
            if (part.ptr != ftxt.ptr) cur = try fieldBase(self, cur);
            const idx = std.math.cast(u32, typeck.parseRustInt(part) orelse return null) orelse return null;
            const floc = self.tupleField(cur.ty, idx) orelse (tuplePatternField(self, cur.ty, idx) catch null) orelse return null;
            if (self.tctx.types.items(.tag)[floc.ty] != .slice) cur.tail_len = null;
            if (floc.offset != 0) {
                const off_v = try self.b.constU64(floc.offset);
                cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
            }
            cur.ty = floc.ty;
        }
        return cur;
    }
    const fsym = try self.ws.interner.intern(self.gpa, ftxt);
    const floc = self.tctx.lookupStructField(cur.ty, fsym) orelse return null;
    if (self.tctx.types.items(.tag)[floc.ty] != .slice) cur.tail_len = null;
    if (floc.offset != 0) {
        const off_v = try self.b.constU64(floc.offset);
        cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
    }
    cur.ty = floc.ty;
    return cur;
}

pub fn lowerFieldExpr(self: *FnLowerer, field_tok: u32, recv_node: NodeIndex) anyerror!Val {
    const base_lv: LvalueAddr = (try self.lowerPlaceAddr(recv_node, .shared)) orelse blk: {
        const rv = try self.lowerExpr(recv_node);
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (self.tctx.isDstRef(rv.ty)) break :blk try self.derefPlace(rv);
        break :blk LvalueAddr{ .ptr = try self.toScalar(rv), .ty = self.tctx.derefType(rv.ty) };
    };
    // Only reads may follow Deref here. Writes require a DerefMut projection.
    var base = base_lv;
    if (self.recovering and base_lv.ty == typeck.TY_ERROR) return self.poisonVal();
    var seen: [64]TypeId = undefined;
    var depth: usize = 0;
    while (true) {
        if (try self.applyFieldOffset(base, field_tok)) |target| {
            if (target.tail_len != null) return self.borrowUnsizedPlace(target, false);
            return self.emitLoadTyped(target.ptr, 0, target.ty);
        }
        while (isPtrType(self.tctx, base.ty)) {
            base.ptr = try self.b.load64(base.ptr, 0);
            base.ty = self.tctx.derefType(base.ty);
        }
        if (depth == seen.len or std.mem.indexOfScalar(TypeId, seen[0..depth], base.ty) != null)
            return error.UnsupportedConstruct;
        seen[depth] = base.ty;
        depth += 1;
        const owner = self.tctx.structNameSym(base.ty) orelse return error.UnsupportedConstruct;
        const method = self.lookupReceiverMethod(base.ty, owner, try self.ws.interner.intern(self.gpa, "deref")) orelse return error.UnsupportedConstruct;
        if (self.res.items.items(.trait_name)[method] != try self.ws.interner.intern(self.gpa, "Deref"))
            return error.UnsupportedConstruct;
        const recv = Val{ .kind = .agg_ptr, .ty = base.ty, .val = base.ptr };
        const projected = try self.emitGenericItemCall(method, base.ty, recv, &.{}, null, typeck.TY_ERROR);
        if (self.tctx.types.items(.tag)[projected.ty] != .ref_imm) return error.UnsupportedConstruct;
        base = .{ .ptr = try self.toScalar(projected), .ty = self.tctx.derefType(projected.ty) };
    }
}

pub fn lowerIndexExpr(self: *FnLowerer, base_node: NodeIndex, idx_node: NodeIndex) anyerror!Val {
    if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) return self.lowerSliceRange(base_node, idx_node);
    const reference = try self.lowerIndexReference(base_node, idx_node, false);
    if (self.recovering and reference.ty == typeck.TY_ERROR) return self.poisonVal();
    if (reference.kind == .slice) return reference;
    return self.emitLoadTyped(reference.val, 0, self.tctx.derefType(reference.ty));
}
