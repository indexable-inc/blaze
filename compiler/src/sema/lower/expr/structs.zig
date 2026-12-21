const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const typeck = root.typeck;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const max_params = root.max_params;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const typeHasUnknown = FnLowerer.typeHasUnknown;
const inferCallType = FnLowerer.inferCallType;
const PathSegs = FnLowerer.PathSegs;
const scopedVariant = @import("paths.zig").scopedVariant;

// A unit variant has a constant image even if siblings carry payloads.
pub fn appendUnitVariant(self: *FnLowerer, node: NodeIndex, ty: TypeId, image: *std.ArrayList(u8)) !bool {
    const a = self.ast();
    if (a.nodes.items(.tag)[node] != .expr_path) return false;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
    if (path.len == 0) return false;
    const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(path.toks[path.len - 1]));
    if (path.len == 1) {
        if (self.lookupLocal(sym) != null or self.subst.lookupConst(sym) != null or self.lookupScopedConst(sym) != null) return false;
        const found = scopedVariant(self, sym) orelse return false;
        if (found.enum_ty != ty) return false;
    } else {
        const owner = try self.ws.interner.intern(self.gpa, self.tokSlice(path.toks[path.len - 2]));
        if (try self.associatedOwner(path, owner) != ty) return false;
    }
    const variant = self.tctx.lookupEnumVariant(ty, sym) orelse return false;
    if (variant.payload_tys.len != 0) return false;
    var discr = variant.discr;
    for (0..self.tctx.layoutOf(ty).size) |_| {
        try image.append(self.gpa, @truncate(discr));
        discr >>= 8;
    }
    return true;
}

pub fn borrowTailLiteral(self: *FnLowerer, ref_ty: TypeId, nodes: []const NodeIndex) anyerror!Val {
    const ty = self.tctx.derefType(ref_ty);
    const tail = self.tctx.sliceTail(ty) orelse return error.UnsupportedConstruct;
    const elem = self.tctx.types.items(.a)[tail.ty];
    const alignment = @max(self.tctx.layoutOf(ty).@"align", 8);
    if (nodes.len != tail.index + 1) return error.UnsupportedConstruct;
    const fields = try self.gpa.alloc(typeck.FieldLoc, nodes.len);
    defer self.gpa.free(fields);
    const a = self.ast();
    var image: std.ArrayList(u8) = .empty;
    defer image.deinit(self.gpa);
    const stride = self.tctx.layoutOf(elem).size;
    var promote = stride != 0 and self.tctx.types.items(.tag)[ref_ty] == .ref_imm;
    if (promote) {
        try image.resize(self.gpa, tail.offset);
        @memset(image.items, 0);
    }
    for (nodes, fields, 0..) |node, *field, i| {
        if (a.nodes.items(.tag)[node] != .expr_struct_field) return error.UnsupportedConstruct;
        const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[node]));
        field.* = self.tctx.lookupStructField(ty, sym) orelse return error.UnsupportedConstruct;
        for (fields[0..i]) |prev| if (prev.index == field.index) return error.UnsupportedConstruct;
        if (!promote) continue;
        const init = a.nodes.items(.rhs)[node];
        const start = image.items.len;
        promote = try self.literalImage(init, field.ty, &image);
        if (promote and field.index != tail.index) {
            const bytes = image.items[start..];
            if (field.offset > tail.offset or bytes.len > tail.offset - field.offset) return error.UnsupportedConstruct;
            @memcpy(image.items[field.offset..][0..bytes.len], bytes);
            image.shrinkRetainingCapacity(start);
        }
    }
    if (promote) {
        const count = (image.items.len - tail.offset) / stride;
        const end = image.items.len;
        try image.resize(self.gpa, std.mem.alignForward(usize, @max(end, 1), alignment));
        @memset(image.items[end..], 0);
        const off = try self.out.module.addAlignedRodata(self.gpa, image.items, alignment);
        return .{ .kind = .slice, .ty = ref_ty, .val = try self.b.strPtr(off, @intCast(image.items.len)), .len = try self.b.constU64(count) };
    }

    // Nonliteral fields must still be evaluated once, in source order.
    const values = try self.gpa.alloc(Val, nodes.len);
    defer self.gpa.free(values);
    var count: ?u32 = null;
    for (nodes, fields, values) |node, field, *value| {
        const init = a.nodes.items(.rhs)[node];
        value.* = if (init != parser.null_node)
            try self.lowerExprWithHint(init, field.ty)
        else blk: {
            const tok = a.nodes.items(.main_tok)[node];
            break :blk try self.lowerPathExpr(node, tok, tok + 1, field.ty);
        };
        if (self.recovering and value.ty == typeck.TY_ERROR) return self.poisonVal();
        if (field.index == tail.index) {
            if (self.tctx.types.items(.tag)[value.ty] != .array or self.tctx.types.items(.a)[value.ty] != elem) return error.UnsupportedConstruct;
            count = self.tctx.types.items(.b)[value.ty];
        }
    }
    const len = count orelse return error.UnsupportedConstruct;
    const end = @as(u64, len) * stride + tail.offset;
    const size = std.math.cast(u32, std.mem.alignForward(u64, @max(end, 1), alignment)) orelse return error.UnsupportedConstruct;
    const ptr = if (self.active_const != null)
        try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)})
    else
        try self.emitEntryAlloca(size, alignment);
    for (fields, values, nodes) |field, value, node| {
        try self.emitStoreTyped(ptr, field.offset, if (field.index == tail.index) value.ty else field.ty, value);
        try consumeField(self, node);
    }
    return .{ .kind = .slice, .ty = ref_ty, .val = ptr, .len = try self.b.constU64(len) };
}

pub fn structLiteralPath(self: *FnLowerer, path_tok: u32) PathSegs {
    const tok_tags = self.lexed().tokens.items(.tag);
    var end_tok = path_tok;
    while (end_tok < tok_tags.len and tok_tags[end_tok] != .l_brace and tok_tags[end_tok] != .eof) : (end_tok += 1) {}
    return self.collectPathSegments(path_tok, end_tok);
}

pub fn structLiteralItem(self: *FnLowerer, path: PathSegs) Allocator.Error!?ItemId {
    const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(path.toks[path.len - 1]));
    if (path.len == 1)
        return self.lookupBlockUse(sym) orelse self.res.scopedType(self.scope, sym) orelse self.res.lookupType(sym);
    const scope = try self.moduleScope(path.toks[0 .. path.len - 1]) orelse return null;
    return self.res.scopedType(scope, sym);
}

pub fn lowerStructLit(self: *FnLowerer, path_tok: u32, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
    const tok_tags = self.lexed().tokens.items(.tag);
    const segs = self.structLiteralPath(path_tok);
    const seg_len = segs.len;
    const seg_toks = segs.toks;
    if (seg_len == 0) return error.UnsupportedConstruct;
    const name_str = self.tokSlice(seg_toks[seg_len - 1]);
    const a = self.ast();
    const field_nodes = a.extra_data.items[span_s..span_e];

    // Check struct-like enum variant construction: `EnumName::Variant { field: val, ... }`!
    {
        const owner_str = if (seg_len >= 2) self.tokSlice(seg_toks[seg_len - 2]) else "";
        const enum_ty_opt: ?TypeId = if (seg_len == 1) blk: {
            const sym = try self.ws.interner.intern(self.gpa, name_str);
            if (self.lookupBlockUse(sym) != null or self.res.lookupType(sym) != null) break :blk null;
            const found = scopedVariant(self, sym) orelse break :blk null;
            break :blk found.enum_ty;
        } else blk: {
            const osym = try self.ws.interner.intern(self.gpa, owner_str);
            const ety = try self.associatedOwner(segs, osym);
            break :blk if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) ety else null;
        };
        if (enum_ty_opt) |owner| {
            const vsym = try self.ws.interner.intern(self.gpa, name_str);
            const item = receiverItem(self.tctx, owner);
            const declared = item != NONE and self.tctx.item_to_type.get(item) == owner;
            var ety = if (declared) self.instantiatedOwner(item, hint_ty) orelse owner else owner;
            if (self.tctx.lookupEnumVariant(ety, vsym)) |variant| {
                if (!self.tctx.enumHasPayload(ety)) return self.emitEnumVariant(ety, variant, &.{});
                if (field_nodes.len != variant.payload_tys.len) return error.UnsupportedConstruct;
                const params = if (declared and ety == owner)
                    try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item], self.res.items.items(.ast_node)[item])
                else
                    typeck.GenericParamList{};
                var key = typeck.GenericTypeKey{ .item_id = item };

                // Evaluate once in source order. Substitution must precede layout.
                var small: [max_params]Val = undefined;
                const values = if (field_nodes.len <= small.len) small[0..field_nodes.len] else try self.gpa.alloc(Val, field_nodes.len);
                defer if (field_nodes.len > small.len) self.gpa.free(values);
                for (values) |*value| value.ty = typeck.TY_ERROR;
                for (field_nodes) |field| {
                    if (a.nodes.items(.tag)[field] != .expr_struct_field) return error.UnsupportedConstruct;
                    const tok = a.nodes.items(.main_tok)[field];
                    const name = try self.ws.interner.intern(self.gpa, self.tokSlice(tok));
                    // Recursive lowering can grow the enum payload tables.
                    const loc = self.tctx.lookupEnumVariant(ety, vsym) orelse return error.UnsupportedConstruct;
                    const idx = for (loc.field_names, 0..) |sym, i| {
                        if (sym == name) break i;
                    } else return error.UnsupportedConstruct;
                    if (values[idx].ty != typeck.TY_ERROR) return error.UnsupportedConstruct;
                    const formal = loc.payload_tys[idx];
                    const field_ty = if (params.len == 0 or !typeHasUnknown(self.tctx, formal)) formal else typeck.TY_ERROR;
                    const init = a.nodes.items(.rhs)[field];
                    values[idx] = if (init == parser.null_node)
                        try self.lowerPathExpr(field, tok, tok + 1, field_ty)
                    else
                        try self.lowerExprWithHint(init, field_ty);
                    if (values[idx].ty == typeck.TY_ERROR) {
                        if (self.recovering) return self.poisonVal();
                        return error.UnsupportedConstruct;
                    }
                    if (params.len != 0) inferCallType(self.tctx, params, &key.type_args, formal, values[idx].ty, false);
                }
                if (params.len != 0) {
                    var subst = typeck.TypeSubst{ .self_owner_sym = self.res.items.items(.name)[item] };
                    for (0..params.len) |i| {
                        if (params.is_const[i] or i >= key.type_args.len or key.type_args[i] == typeck.TY_ERROR)
                            return error.UnsupportedConstruct;
                        subst.add(params.syms[i], key.type_args[i]);
                    }
                    ety = try typeck.instantiateGenericType(self.gpa, self.ws, self.res, self.tctx, key, subst);
                }
                const concrete = self.tctx.lookupEnumVariant(ety, vsym) orelse return error.UnsupportedConstruct;
                const result = try self.emitEnumVariant(ety, concrete, values);
                for (field_nodes) |field| try consumeField(self, field);
                return result;
            }
        }
    }

    const struct_ty: TypeId = if (std.mem.eql(u8, name_str, "Self"))
        self.self_ty
    else blk: {
        const item_id = try self.structLiteralItem(segs) orelse {
            const starts = self.lexed().tokens.items(.start);
            const full = self.src()[starts[path_tok] .. starts[seg_toks[seg_len - 1]] + name_str.len];
            self.noteError("UnresolvedPath", full, parser.null_node, "unresolved struct literal");
            return error.UnsupportedConstruct;
        };
        if (self.tctx.isDstRef(hint_ty)) {
            if (receiverItem(self.tctx, self.tctx.derefType(hint_ty)) != item_id) return error.UnsupportedConstruct;
            return self.borrowTailLiteral(hint_ty, field_nodes);
        }
        // A concrete expected owner fixes field layouts even when initializers
        // such as vec![...] have no local binding to infer from.
        if (self.instantiatedOwner(item_id, hint_ty)) |expected| break :blk expected;
        if (self.self_ty < self.tctx.types.len and self.tctx.types.items(.tag)[self.self_ty] == .struct_ty and
            self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[self.self_ty]] == item_id)
            break :blk self.self_ty;
        const declared = self.tctx.item_to_type.get(item_id) orelse return error.UnsupportedConstruct;
        // Infer the owner before choosing offsets, without emitting field effects.
        if (self.res.items.items(.kind)[item_id] != .struct_def) break :blk declared;
        const params = try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item_id], self.res.items.items(.ast_node)[item_id]);
        var key = typeck.GenericTypeKey{ .item_id = item_id };
        if (params.len == 0 or params.len > key.type_args.len) break :blk declared;
        for (field_nodes) |field| {
            if (a.nodes.items(.tag)[field] != .expr_struct_field) continue;
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[field]));
            const init = a.nodes.items(.rhs)[field];
            // Project built-in dereferences without evaluating the initializer.
            var base = init;
            const borrow = base != parser.null_node and a.nodes.items(.tag)[base] == .expr_unary and
                tok_tags[a.nodes.items(.main_tok)[base]] == .amp;
            if (borrow) base = a.nodes.items(.lhs)[base];
            var depth: usize = 0;
            while (base != parser.null_node and a.nodes.items(.tag)[base] == .expr_unary and
                tok_tags[a.nodes.items(.main_tok)[base]] == .star) : (depth += 1)
                base = a.nodes.items(.lhs)[base];
            var actual = if (init == parser.null_node)
                (self.lookupLocal(name) orelse continue).ty
            else
                try self.hintReceiverType(base, &.{}, init) orelse continue;
            while (depth != 0) : (depth -= 1) {
                const inner = self.tctx.derefType(actual);
                if (inner == actual) break;
                actual = inner;
            }
            if (depth != 0) continue;
            if (borrow) actual = try self.tctx.internRef(self.gpa, actual, a.nodes.items(.rhs)[init] == 1);
            const formal = self.tctx.lookupStructField(declared, name) orelse continue;
            inferCallType(self.tctx, params, &key.type_args, formal.ty, actual, false);
        }
        if (key.type_args[0] == typeck.TY_ERROR) {
            if (self.fieldOwner(item_id)) |owner| break :blk owner;
        }
        break :blk try self.inferredStructType(declared, params, key);
    };

    const layout = self.tctx.layoutOf(struct_ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));

    for (field_nodes) |fnode| {
        if (a.nodes.items(.tag)[fnode] != .expr_struct_field) {
            const base_val = try self.lowerExprWithHint(fnode, struct_ty);
            if (self.recovering and base_val.ty == typeck.TY_ERROR) return self.poisonVal();
            try self.emitStoreTyped(slot, 0, struct_ty, base_val);
        }
    }

    for (field_nodes) |fnode| {
        if (a.nodes.items(.tag)[fnode] != .expr_struct_field) continue;
        const ftok = a.nodes.items(.main_tok)[fnode];
        const val_expr = a.nodes.items(.rhs)[fnode];
        const fsym = try self.ws.interner.intern(self.gpa, self.tokSlice(ftok));
        const floc = self.tctx.lookupStructField(struct_ty, fsym) orelse continue;

        const fval: Val = if (val_expr != parser.null_node)
            try self.lowerExprWithHint(val_expr, floc.ty)
        else
            try self.lowerPathExpr(fnode, ftok, ftok + 1, floc.ty);
        if (self.recovering and fval.ty == typeck.TY_ERROR) return self.poisonVal();
        try self.emitStoreTyped(slot, floc.offset, floc.ty, fval);
        try consumeField(self, fnode);
    }

    return .{ .kind = .agg_ptr, .ty = struct_ty, .val = slot };
}

fn consumeField(self: *FnLowerer, field: NodeIndex) !void {
    const nodes = self.ast().nodes;
    const init = nodes.items(.rhs)[field];
    if (init != parser.null_node) return self.consumeLocal(init, .move);
    const name = try self.ws.interner.intern(self.gpa, self.tokSlice(nodes.items(.main_tok)[field]));
    if (self.localIndex(name)) |index| try self.consumeBinding(index);
}
