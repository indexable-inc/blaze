const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const Val = root.Val;
const pairKind = root.pairKind;
const appendRuntimeHelper = root.appendRuntimeHelper;
const FnLowerer = root.FnLowerer;
const implReceiverSubst = @import("selection.zig").implReceiverSubst;
const ensureMonoFn = @import("mono.zig").ensureMonoFn;
const walkFields = @import("ownership.zig").walkFields;

pub fn emitDefaultValue(self: *FnLowerer, ty: TypeId) anyerror!Val {
    if (ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = ty };
    if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len) return error.UnsupportedConstruct;
    if (self.tctx.wrappingInner(ty)) |inner|
        return self.wrappingValue(ty, try self.emitDefaultValue(inner));
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .generic_param and std.mem.eql(u8, self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))), "RandomState"))
        return @import("../methods.zig").hashState(self, true, null);
    errdefer {
        const name = if (self.tctx.structNameSym(ty)) |sym| self.ws.interner.get(sym) else @tagName(tag);
        self.noteError("MissingDefault", name, parser.null_node, "cannot construct a default value");
    }
    if (tag == .struct_ty or tag == .enum_ty) {
        const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
        if (self.ws.interner.lookup("default")) |sym| {
            if (self.lookupReceiverMethod(ty, owner, sym)) |method|
                return self.emitGenericItemCall(method, ty, null, &.{}, null, ty);
        }
        const id = self.tctx.types.items(.a)[ty];
        const item = if (tag == .struct_ty) self.tctx.structs.items(.item_id)[id] else self.tctx.enums.items(.item_id)[id];
        if (item >= self.res.items.len) return error.UnsupportedConstruct;
        const syntax = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
        const node = self.res.items.items(.ast_node)[item];
        const derives = syntax.derive_flags.get(node) orelse return error.UnsupportedConstruct;
        if (!derives.default) return error.UnsupportedConstruct;
        if (tag == .enum_ty) {
            const variants = syntax.extra_data.items[syntax.nodes.items(.lhs)[node]..syntax.nodes.items(.rhs)[node]];
            const idx = self.tctx.enums.items(.default_variant_idx)[id];
            if (idx >= variants.len or !syntax.default_nodes.contains(variants[idx])) return error.UnsupportedConstruct;
        }
    }
    switch (self.tctx.types.items(.tag)[ty]) {
        .prim => {
            const zero = try self.b.constU64(0);
            if (self.tctx.isInt128(ty)) return .{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = zero, .len = zero };
            return .{ .kind = .scalar, .ty = ty, .val = zero };
        },
        .array => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const elem = self.tctx.types.items(.a)[ty];
            const count = self.tctx.types.items(.b)[ty];
            if (count > 32) return error.UnsupportedConstruct;
            const stride = self.tctx.layoutOf(elem).size;
            var i: u32 = 0;
            while (i < count) : (i += 1)
                try self.emitStoreTyped(slot, i * stride, elem, try self.emitDefaultValue(elem));
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .tuple => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            for (0..self.tctx.types.items(.b)[ty]) |i| {
                const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.emitStoreTyped(slot, field.offset, field.ty, try self.emitDefaultValue(field.ty));
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .once_lock_ty => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .option_ty => return self.emitOptionNone(ty),
        .mutex_ty => {
            return self.newLock(try self.emitDefaultValue(self.tctx.types.items(.a)[ty]), ty);
        },
        .box_ty => {
            if (self.tctx.isFatSlice(ty)) {
                const zero = try self.b.constU64(0);
                return .{ .kind = .slice, .ty = ty, .val = zero, .len = zero };
            }
            const inner = self.tctx.types.items(.a)[ty];
            const def_val = try self.emitDefaultValue(inner);
            const size = @max(self.tctx.layoutOf(inner).size, 8);
            const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
            try self.emitStoreTyped(ptr, 0, inner, def_val);
            return .{ .kind = .scalar, .ty = ty, .val = ptr };
        },
        .cell_ty, .atomic_ty => {
            const inner = self.tctx.types.items(.a)[ty];
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(slot, 0, inner, try self.emitDefaultValue(inner));
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .vec_ty => return self.newBuffer(ty),
        .string_ty, .map_ty, .set_ty => return self.newBuffer(ty),
        .enum_ty => {
            const eid = self.tctx.types.items(.a)[ty];
            const v_start = self.tctx.enums.items(.variant_start)[eid];
            const v_count = self.tctx.enums.items(.variant_count)[eid];
            const def_idx = self.tctx.enums.items(.default_variant_idx)[eid];
            if (def_idx >= v_count) return error.UnsupportedConstruct;
            const vi = v_start + def_idx;
            if (self.tctx.enum_variants.items(.payload_len)[vi] != 0) return error.UnsupportedConstruct;
            const discr = self.tctx.enum_variants.items(.discr)[vi];
            const vloc = typeck.EnumVariantLoc{ .index = def_idx, .discr = discr, .payload_tys = &.{} };
            return self.emitEnumVariant(ty, vloc, &.{});
        },
        .struct_ty => {
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            const sid = self.tctx.types.items(.a)[ty];
            const f_start = self.tctx.structs.items(.field_start)[sid];
            const f_len = self.tctx.structs.items(.field_len)[sid];
            for (0..f_len) |idx| {
                const fi = f_start + idx;
                const foff = self.tctx.fields.items(.offset)[fi];
                const fty = self.tctx.fields.items(.ty)[fi];
                // Preserve the nested field path when the only expression
                // available to reportLocation is the outer default call.
                errdefer if (self.opts.print_error and !self.opts.json_errors) {
                    const field = self.tctx.fields.items(.name)[fi];
                    std.debug.print("  -> default for {s}.{s} (field {d}, type {d})\n", .{
                        self.ws.interner.get(self.tctx.structs.items(.name)[sid]),
                        if (field == .empty) "" else self.ws.interner.get(field),
                        idx,
                        fty,
                    });
                };
                const fv = try self.emitDefaultValue(fty);
                try self.emitStoreTyped(slot, foff, fty, fv);
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        },
        .ref_imm, .ref_mut => {
            const inner = self.tctx.derefType(ty);
            if (inner == typeck.TY_STR or (inner < self.tctx.types.len and self.tctx.types.items(.tag)[inner] == .slice))
                return self.literalBytes("", ty);
            return error.UnsupportedConstruct;
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn formatDerivedDebug(self: *FnLowerer, dest: Val, value: Val, ty: TypeId) anyerror!void {
    if (self.formatMethod(ty, "Debug")) |id| {
        return self.callFormatter(dest, value, id);
    } else |err| {
        if (err != error.UnknownFunction) return err;
    }

    if (value.kind == .agg_ptr) {
        _ = try self.b.call(try self.structuralHelper(.debug, ty), .void, &.{ dest.val, value.val });
        return;
    }
    return self.emitDebugBody(dest, value, ty);
}

pub fn emitDebugBody(self: *FnLowerer, dest: Val, value: Val, ty: TypeId) anyerror!void {
    const ctx = self.tctx;
    if (ty == typeck.TY_VOID) return self.formatLiteral(dest, "()");
    if (ty == typeck.TY_STR) return self.debugString(dest, value);
    if (ty == typeck.TY_CHAR) {
        try self.formatLiteral(dest, "'");
        var prefix = try self.literalBytes("\\", typeck.TY_SLICE_U8);
        prefix.len = try self.b.constU64(0);
        var cp = value.val;
        inline for ("\x00\n\r\t\\'", "0nrt\\'") |raw, escaped| {
            const matches = try self.b.cmp(.cmp_eq, value.val, try self.b.constU64(raw));
            prefix.len = try self.b.select(.u64, matches, try self.b.constU64(1), prefix.len);
            cp = try self.b.select(.u64, matches, try self.b.constU64(escaped), cp);
        }
        try self.extendVec(dest, prefix);
        try self.pushChar(dest, cp);
        return self.formatLiteral(dest, "'");
    }
    if (ty == typeck.TY_SLICE_U8) return self.debugSequence(dest, value, .list);
    if (ctx.isInt(ty)) return self.formatInteger(dest, value, "?");
    if (ctx.isFloat(ty)) return self.formatFixed(dest, value.val, "");
    if (ty == typeck.TY_DURATION or ty == typeck.TY_INSTANT) return self.formatInteger(dest, value, "?");
    const tag = ctx.types.items(.tag)[ty];
    const data = ctx.types.items(.a)[ty];
    const extra = ctx.types.items(.b)[ty];
    switch (tag) {
        .string_ty, .cow_ty => return self.debugString(dest, value),
        .array, .slice, .vec_ty => return self.debugSequence(dest, value, .list),
        .dyn_trait, .dyn_callable => return self.formatLiteral(dest, "<dyn>"),
        .cell_ty, .atomic_ty, .mutex_ty => {
            const child = try self.emitLoadTyped(value.val, if (tag == .mutex_ty) 8 else 0, data);
            return self.formatValue(dest, child, "?");
        },
        .struct_ty, .tuple => {
            const tuple = tag == .tuple;
            const count = if (tuple) extra else ctx.structs.items(.field_len)[data];
            if (!tuple) {
                if (ctx.hostType(.Command) == ty) {
                    const argv = ctx.lookupStructFieldByIndex(ty, 0) orelse return error.UnsupportedConstruct;
                    return self.debugSequence(dest, try self.emitLoadTyped(value.val, argv.offset, argv.ty), .command);
                }
                try self.formatLiteral(dest, self.ws.interner.get(ctx.structs.items(.name)[data]));
                if (count == 0) return;
            }
            const start = if (tuple) 0 else ctx.structs.items(.field_start)[data];
            const named = !tuple and !ctx.structs.items(.is_tuple)[data] and
                ctx.fields.items(.name)[start] != .empty and
                !std.mem.eql(u8, self.ws.interner.get(ctx.fields.items(.name)[start]), "0");
            try self.formatLiteral(dest, if (named) " { " else "(");
            for (0..count) |i| {
                const field = self.tupleField(ty, @intCast(i)) orelse ctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.debugField(dest, i, if (named) ctx.fields.items(.name)[start + i] else .empty, value.val, field.offset, field.ty);
            }
            if (tuple and count == 1) try self.formatLiteral(dest, ",");
            return self.formatLiteral(dest, if (named) " }" else ")");
        },
        .enum_ty, .option_ty, .result_ty, .once_lock_ty, .lazy_lock_ty => {
            const b = &self.b;
            const discr = if (value.kind == .scalar) value.val else try b.load64(value.val, 0);
            const count = if (tag == .enum_ty) ctx.enums.items(.variant_count)[data] else 2;
            const done = try b.createBlock();
            for (0..count) |i| {
                const vi = if (tag == .enum_ty) ctx.enums.items(.variant_start)[data] + i else 0;
                const expected = if (tag == .enum_ty) ctx.enum_variants.items(.discr)[vi] else i;
                const active = try b.createBlock();
                const next = try b.createBlock();
                const matches = try b.cmp(.cmp_eq, discr, try b.constU64(expected));
                try b.branch(matches, active, next);
                b.switchToBlock(active);
                try b.sealBlock(active);
                if (tag == .enum_ty) {
                    const variant = ctx.enum_variants.get(vi);
                    try self.formatLiteral(dest, self.ws.interner.get(variant.name));
                    if (variant.payload_len != 0) {
                        try self.formatLiteral(dest, if (variant.is_struct) " { " else "(");
                        var offset: u32 = 8;
                        for (0..variant.payload_len) |j| {
                            const index = variant.payload_start + j;
                            const pt = ctx.enum_payload_tys.items[index];
                            const layout = ctx.layoutOf(pt);
                            offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
                            try self.debugField(dest, j, if (variant.is_struct) ctx.enum_payload_field_names.items[index] else .empty, value.val, offset, pt);
                            offset += layout.size;
                        }
                        try self.formatLiteral(dest, if (variant.is_struct) " }" else ")");
                    }
                } else if (tag != .result_ty and i == 0) {
                    try self.formatLiteral(dest, if (tag == .option_ty) "None" else "<uninit>");
                } else {
                    const prefix: []const u8 = switch (tag) {
                        .option_ty => "Some(",
                        .result_ty => if (i == 0) "Ok(" else "Err(",
                        .once_lock_ty => "OnceLock(",
                        .lazy_lock_ty => "LazyLock(",
                        else => unreachable,
                    };
                    try self.formatLiteral(dest, prefix);
                    try self.debugField(dest, 0, .empty, value.val, 8, if (tag == .result_ty and i == 1) extra else data);
                    try self.formatLiteral(dest, ")");
                }
                try b.jump(done);
                b.switchToBlock(next);
                try b.sealBlock(next);
            }
            if (tag == .once_lock_ty or tag == .lazy_lock_ty)
                try self.formatLiteral(dest, "<initializing>")
            else
                try self.emitBoundsCheck(try b.constU64(0));
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn debugField(self: *FnLowerer, dest: Val, index: usize, name: SymId, base: ValueId, offset: u32, ty: TypeId) anyerror!void {
    if (index != 0) try self.formatLiteral(dest, ", ");
    if (name != .empty) {
        try self.formatLiteral(dest, self.ws.interner.get(name));
        try self.formatLiteral(dest, ": ");
    }
    try self.formatValue(dest, try self.emitLoadTyped(base, offset, ty), "?");
}

// The resolver records the impl but arrays have no nominal owner for its members.
pub fn registerArrays(gpa: Allocator, ws: *workspace.Workspace, res: *resolve.ResolveResult) !void {
    var cloned = false;
    errdefer if (cloned) res.items.deinit(gpa);
    for (res.trait_impls.items) |row| {
        if (row.self_type != .empty) continue;
        const fi = row.file_id;
        const ast = &ws.files.items(.ast)[fi];
        const info = ast.implInfo(row.impl_node);
        if (info.self_ty == parser.null_node or ast.nodes.items(.tag)[info.self_ty] != .ty_array) continue;
        for (info.members) |member| {
            if (ast.nodes.items(.tag)[member] != .item_fn) continue;
            const name = resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], ast.fnInfo(member).name_tok);
            if (!cloned) {
                res.items = try res.items.clone(gpa);
                cloned = true;
            }
            try res.items.append(gpa, .{ .kind = .method_def, .name = try ws.interner.intern(gpa, name), .scope = row.scope, .owner_type = .empty, .trait_name = row.trait_name, .file_id = fi, .ast_node = member, .impl_node = row.impl_node, .flags = .{ .resolved = true } });
        }
    }
}

pub fn arrayMethod(self: *FnLowerer, ty: TypeId, trait: ?SymId, name: SymId) !?ItemId {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .array) return null;
    var selected: ?ItemId = null;
    for (self.out.array_methods_start..self.res.items.len) |i| {
        const row = self.res.items.get(i);
        if (row.name != name or (trait != null and trait.? != row.trait_name)) continue;
        const id: ItemId = @intCast(i);
        if (trait == null and !self.takesReceiver(id)) continue;
        const subst = try implReceiverSubst(self.gpa, self.ws, self.res, self.tctx, id, ty);
        const ast = &self.ws.files.items(.ast)[row.file_id];
        const pattern = ast.implInfo(row.impl_node).self_ty;
        if (try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, pattern, &subst) != ty) continue;
        if (selected != null) return error.UnsupportedConstruct;
        selected = id;
    }
    return selected;
}

// Both arguments are already lowered. Hash::hash has one method type
// parameter H, while Hasher::write has none.
fn hashCall(self: *FnLowerer, item: ItemId, ty: TypeId, receiver: Val, arg: Val) anyerror!void {
    const fi = self.res.items.items(.file_id)[item];
    const node = self.res.items.items(.ast_node)[item];
    const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
    const params = if (self.tctx.fn_sigs.get(item)) |sig| try sig.withInputs(declared) else declared;
    var types: [4]TypeId = @splat(typeck.TY_ERROR);
    if (params.len != 0) types[0] = self.tctx.derefAll(arg.ty);
    const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, types);
    _ = try self.emitPreEvaluatedCall(id, receiver, &.{arg});
}

fn hashWriteBytes(self: *FnLowerer, hasher: Val, ptr: ValueId, len: ValueId) anyerror!void {
    const ty = self.tctx.derefAll(hasher.ty);
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    const receiver = try self.loadThroughRefs(hasher);
    if (!std.mem.eql(u8, self.ws.interner.get(owner), "$hash::DefaultHasher")) {
        const write = self.ws.interner.lookup("write") orelse return error.UnsupportedConstruct;
        const item = self.lookupReceiverMethod(ty, owner, write) orelse return error.UnsupportedConstruct;
        const bytes = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len };
        return hashCall(self, item, ty, receiver, bytes);
    }

    const b = &self.b;
    const slot = receiver.val;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try b.load8(try b.gep(ptr, i, 1), 0);
    const x = try b.bitXor(try b.load64(slot, 0), byte);
    try b.store64(slot, try b.mul(x, try b.constU64(0x100000001b3)), 0);
    try b.writeVar(cursor, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn hashScalar(self: *FnLowerer, hasher: Val, value: Val) !void {
    const layout = self.tctx.layoutOf(value.ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
    try self.emitStoreTyped(slot, 0, value.ty, value);
    try hashWriteBytes(self, hasher, slot, try self.b.constU64(layout.size));
}

// A derivation specializes helpers for a single hasher type. Publish each
// aggregate before walking fields so recursive Box and Vec edges terminate.
pub const HashHelpers = std.AutoHashMapUnmanaged(TypeId, FnId);

pub fn emitDerivedHash(self: *FnLowerer, value_in: Val, hasher_in: Val, ty_in: TypeId) anyerror!void {
    var helpers: HashHelpers = .empty;
    defer helpers.deinit(self.gpa);
    try hashValue(self, value_in, hasher_in, ty_in, &helpers);
}

pub fn hashValue(self: *FnLowerer, value_in: Val, hasher: Val, ty_in: TypeId, helpers: *HashHelpers) anyerror!void {
    const tc = self.tctx;
    const b = &self.b;
    var value = value_in;
    var ty = ty_in;
    while (ty < tc.types.len) {
        const kind = tc.types.items(.tag)[ty];
        if (kind != .ref_imm and kind != .ref_mut and kind != .box_ty) break;
        if (tc.isFatDyn(ty)) return error.UnsupportedConstruct;
        const inner = tc.derefType(ty);
        if (!tc.isFatSlice(ty)) value = try self.emitLoadTyped(value.val, 0, inner);
        ty = inner;
    }
    if (ty == typeck.TY_VOID) return;
    if (ty >= tc.types.len) return error.UnsupportedConstruct;
    const tag = tc.types.items(.tag)[ty];
    const data = tc.types.items(.a)[ty];
    const extra = tc.types.items(.b)[ty];
    if (tc.isInt(ty) or ty == typeck.TY_BOOL or ty == typeck.TY_CHAR or ty == typeck.TY_DURATION or ty == typeck.TY_INSTANT)
        return hashScalar(self, hasher, value);
    if (ty == typeck.TY_STR or tag == .string_ty or (tag == .cow_ty and data == typeck.TY_STR)) {
        const bytes = try self.coerceToByteSlice(value);
        try hashWriteBytes(self, hasher, bytes.val, bytes.len);
        return hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try b.constU64(0xff) });
    }
    if (ty == typeck.TY_SLICE_U8 or tag == .slice or tag == .vec_ty or tag == .cow_ty) {
        const elem = if (ty == typeck.TY_SLICE_U8) typeck.TY_U8 else data;
        if (tag == .vec_ty and self.isDeque(ty)) {
            const runs = try self.dequeSlices(value);
            try hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.load64(value.val, 8) });
            for (runs) |run| try hashElements(self, hasher, run.val, run.len, elem, helpers);
            return;
        }
        const slice = try self.coerceToByteSlice(value);
        try hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = slice.len });
        return hashElements(self, hasher, slice.val, slice.len, elem, helpers);
    }
    if (tag == .array) return hashElements(self, hasher, value.val, try b.constU64(extra), data, helpers);
    if (tag == .struct_ty or tag == .enum_ty) {
        const owner = tc.structNameSym(ty) orelse return error.UnsupportedConstruct;
        if (self.ws.interner.lookup("Hash")) |trait_sym| {
            if (self.ws.interner.lookup("hash")) |method| {
                if (self.lookupTraitMethod(ty, owner, trait_sym, method)) |item| {
                    return hashCall(self, item, ty, value, hasher);
                }
            }
        }
        const item = if (tag == .struct_ty) tc.structs.items(.item_id)[data] else tc.enums.items(.item_id)[data];
        if (item >= self.res.items.len) return error.UnsupportedConstruct;
        const syntax = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
        const node = self.res.items.items(.ast_node)[item];
        const derives = syntax.derive_flags.get(node) orelse return error.UnsupportedConstruct;
        if (!derives.hash) return error.UnsupportedConstruct;
        if (tag == .enum_ty and !tc.enumHasPayload(ty))
            return hashScalar(self, hasher, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.toScalar(value) });

        const id = helpers.get(ty) orelse blk: {
            const name = "__blaze_hash";
            const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
            try helpers.put(self.gpa, ty, id);
            var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr });
            defer child.deinit();
            const source = try child.b.param(0);
            var target = hasher;
            target.val = try child.b.param(1);
            child.b.switchToBlock(child.body_entry);
            try walkFields(&child, .{ .hash = .{ .hasher = target, .helpers = helpers } }, source, ty);
            break :blk try child.finishHelperBody(id, null);
        };
        _ = try b.call(id, .void, &.{ value.val, hasher.val });
        return;
    }
    if (tag == .tuple or tag == .result_ty or tag == .option_ty)
        return walkFields(self, .{ .hash = .{ .hasher = hasher, .helpers = helpers } }, value.val, ty);
    return error.UnsupportedConstruct;
}

fn hashElements(self: *FnLowerer, hasher: Val, ptr: ValueId, len: ValueId, elem: TypeId, helpers: *HashHelpers) anyerror!void {
    if (elem == typeck.TY_U8) return hashWriteBytes(self, hasher, ptr, len);
    if (elem == typeck.TY_VOID) return;
    const layout = self.tctx.layoutOf(elem);
    const stride = std.mem.alignForward(u32, layout.size, @max(1, layout.@"align"));
    const b = &self.b;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const value = try self.emitLoadTyped(try b.gep(ptr, i, stride), 0, elem);
    try hashValue(self, value, hasher, elem, helpers);
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
}
