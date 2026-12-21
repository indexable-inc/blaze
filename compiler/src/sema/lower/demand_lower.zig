const root = @import("../lower.zig");
const std = root.std;
const typeck = root.typeck;
const parser = root.parser;
const FnLowerer = root.FnLowerer;
const TypeId = root.TypeId;
const NodeIndex = root.NodeIndex;

fn itemContext(self: *FnLowerer, item: root.ItemId) FnLowerer {
    var ctx = self.*;
    ctx.file_id = self.res.items.items(.file_id)[item];
    ctx.scope = self.res.items.items(.scope)[item];
    ctx.macro_ast = null;
    ctx.self_ty = typeck.TY_ERROR;
    ctx.subst = .{};
    ctx.subst.setItemScope(self.res, item);
    ctx.locals = .empty;
    ctx.use_aliases = .empty;
    ctx.local_glob_enums = .empty;
    return ctx;
}

fn endContext(ctx: *FnLowerer) void {
    ctx.locals.deinit(ctx.gpa);
    ctx.use_aliases.deinit(ctx.gpa);
    ctx.local_glob_enums.deinit(ctx.gpa);
}

pub fn isFlatConstantType(tc: *typeck.TypeContext, ty: TypeId) bool {
    return flat(tc, ty, 0);
}

fn flat(tc: *typeck.TypeContext, ty: TypeId, depth: u32) bool {
    if (ty >= tc.types.len or depth > 32) return false;
    const a = tc.types.items(.a)[ty];
    switch (tc.types.items(.tag)[ty]) {
        .prim => return tc.isInt(ty) or tc.isFloat(ty) or ty == typeck.TY_CHAR or ty == typeck.TY_BOOL,
        .enum_ty => {
            _ = tc.layoutOf(ty);
            return tc.enums.items(.layout_state)[a] == .done and !tc.enumHasPayload(ty);
        },
        .array => return flat(tc, a, depth + 1),
        .tuple => for (tc.extra_types.items[a..][0..tc.types.items(.b)[ty]]) |field| {
            if (!flat(tc, field, depth + 1)) return false;
        },
        .struct_ty => {
            const start = tc.structs.items(.field_start)[a];
            const count = tc.structs.items(.field_len)[a];
            if (count == 0) return false;
            for (tc.fields.items(.ty)[start..][0..count]) |field| {
                if (!flat(tc, field, depth + 1)) return false;
            }
        },
        else => return false,
    }
    return true;
}

const Image = std.ArrayList(u8);

fn fitsIntegerWidth(tc: *typeck.TypeContext, ty: TypeId, size: u32, mag: u128, neg: bool) bool {
    if (!tc.isInt(ty) or size == 0 or size > 16) return false;
    const bits: u8 = @intCast(size * 8);
    if (tc.isSigned(ty)) {
        const limit: u128 = @as(u128, 1) << @intCast(bits - 1);
        return if (neg) mag <= limit else mag < limit;
    }
    if (neg) return false;
    if (bits == 128) return true;
    const max_u: u128 = (@as(u128, 1) << @intCast(bits)) - 1;
    return mag <= max_u;
}

fn parseIntMagnitude(txt: []const u8) ?u128 {
    var digits = txt;
    for ([_][]const u8{ "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize" }) |suffix| {
        if (std.mem.endsWith(u8, txt, suffix)) {
            digits = txt[0 .. txt.len - suffix.len];
            break;
        }
    }
    const radix: u8 = if (digits.len >= 2 and digits[0] == '0') switch (digits[1]) {
        'x' => 16,
        'o' => 8,
        'b' => 2,
        else => 10,
    } else 10;
    if (radix != 10) digits = digits[2..];
    var value: u128 = 0;
    var seen = false;
    for (digits) |c| {
        if (c == '_') continue;
        const digit = std.fmt.charToDigit(c, radix) catch return null;
        value = std.math.mul(u128, value, radix) catch return null;
        value = std.math.add(u128, value, digit) catch return null;
        seen = true;
    }
    return if (seen) value else null;
}

inline fn parseCharLit(txt: []const u8) ?u64 {
    if (!std.mem.startsWith(u8, txt, "'\\u{")) return root.parseByteOrCharLit(txt);
    if (txt.len < 7 or !std.mem.endsWith(u8, txt, "}'")) return null;
    const cp = std.fmt.parseInt(u32, txt[4 .. txt.len - 2], 16) catch return null;
    return if (cp > 0x10ffff or (cp >= 0xd800 and cp <= 0xdfff)) null else cp;
}

fn fillArray(self: *FnLowerer, elems: []const NodeIndex, elem: TypeId, image: *Image, stride: usize, size: u32) anyerror!bool {
    const tc = self.tctx;
    const a = self.ast();
    const lex = self.lexed();
    const src = self.src();
    const tags = a.nodes.items(.tag);
    const toks = a.nodes.items(.main_tok);
    const kinds = lex.tokens.items(.tag);
    const pair = tc.types.items(.tag)[elem] == .tuple and tc.types.items(.b)[elem] == 2 and
        std.mem.eql(TypeId, tc.extra_types.items[tc.types.items(.a)[elem]..][0..2], &.{ typeck.TY_CHAR, typeck.TY_CHAR });
    const scalar = (tc.isInt(elem) or elem == typeck.TY_CHAR) and size <= 8;
    const start = image.items.len;
    try image.resize(self.gpa, start + stride * elems.len);
    for (elems, 0..) |node, i| {
        if (node == parser.null_node) return false;
        const off = start + i * stride;
        const dst = image.items[off..][0..stride];
        if (pair and tags[node] == .expr_tuple) fast: {
            const fields = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
            if (fields.len != 2) return false;
            for (fields, 0..) |f, j| {
                if (f == parser.null_node or tags[f] != .expr_literal or kinds[toks[f]] != .char_lit) break :fast;
                const cp = parseCharLit(root.resolve.tokText(src, lex, toks[f])) orelse return false;
                std.mem.writeInt(u32, dst[j * 4 ..][0..4], @intCast(cp), .little);
            }
            continue;
        }
        if (scalar and tags[node] == .expr_literal) fast: {
            const t = toks[node];
            const txt = root.resolve.tokText(src, lex, t);
            const bits: u128 = switch (kinds[t]) {
                .int_lit => blk: {
                    if (elem == typeck.TY_CHAR) return false;
                    const mag = parseIntMagnitude(txt) orelse return error.InvalidLiteral;
                    if (!fitsIntegerWidth(tc, elem, size, mag, false)) return error.InvalidLiteral;
                    break :blk mag;
                },
                .byte_lit, .char_lit => |k| if (elem == (if (k == .char_lit) typeck.TY_CHAR else typeck.TY_U8)) parseCharLit(txt) orelse return false else return false,
                else => break :fast,
            };
            inline for (.{ 1, 2, 4, 8 }) |n| if (size == n) {
                std.mem.writeInt(@Int(.unsigned, n * 8), dst[0..n], @truncate(bits), .little);
            };
            continue;
        }
        image.items.len = off;
        if (!try encode(self, node, elem, image)) return false;
        @memset(try image.addManyAsSlice(self.gpa, stride - size), 0);
        image.items.len = start + stride * elems.len;
    }
    return true;
}

pub fn arrayImage(self: *FnLowerer, elems: []const NodeIndex, elem: TypeId, image: *Image) anyerror!bool {
    if (!isFlatConstantType(self.tctx, elem)) return false;
    const layout = self.tctx.layoutOf(elem);
    if (layout.size == 0) return false;
    const stride = std.mem.alignForward(usize, layout.size, layout.@"align");
    if (elems.len > std.math.maxInt(u32) / stride) return false;
    return fillArray(self, elems, elem, image, stride, layout.size);
}

pub fn literalImage(self: *FnLowerer, node: NodeIndex, ty: TypeId, image: *Image) anyerror!bool {
    if (ty >= self.tctx.types.len) return false;
    const flat_ty = if (self.tctx.types.items(.tag)[ty] == .slice) self.tctx.types.items(.a)[ty] else ty;
    if (!isFlatConstantType(self.tctx, flat_ty)) return false;
    const start = image.items.len;
    if (try encode(self, node, ty, image)) return true;
    image.shrinkRetainingCapacity(start);
    return false;
}

fn unparen(self: *FnLowerer, node: NodeIndex) NodeIndex {
    const nodes = &self.ast().nodes;
    var n = node;
    while (n != parser.null_node and nodes.items(.tag)[n] == .expr_paren) n = nodes.items(.lhs)[n];
    return n;
}

fn signedOperand(self: *FnLowerer, node: NodeIndex) struct { lit: NodeIndex, neg: bool } {
    const n = unparen(self, node);
    const nodes = &self.ast().nodes;
    if (n != parser.null_node and nodes.items(.tag)[n] == .expr_unary and
        self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[n]] == .minus)
        return .{ .lit = unparen(self, nodes.items(.lhs)[n]), .neg = true };
    return .{ .lit = n, .neg = false };
}

fn encode(self: *FnLowerer, node: NodeIndex, ty: TypeId, image: *Image) anyerror!bool {
    if (node == parser.null_node) return false;
    const a = self.ast();
    const tc = self.tctx;
    const tag = a.nodes.items(.tag)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];
    if (tag == .expr_paren) return encode(self, lhs, ty, image);
    const kind = tc.types.items(.tag)[ty];
    const data = tc.types.items(.a)[ty];
    const count = tc.types.items(.b)[ty];
    const size = tc.layoutOf(ty).size;
    const start = image.items.len;
    const tok = a.nodes.items(.main_tok)[node];
    const token = self.lexed().tokens.items(.tag)[tok];
    if (tag == .expr_path) {
        const path = self.collectPathSegments(lhs, rhs);
        if (path.len == 0) return false;
        const sym = self.ws.interner.lookup(self.tokSlice(path.toks[path.len - 1])) orelse return false;
        if (path.len == 1 and (self.lookupLocal(sym) != null or self.subst.lookupConst(sym) != null)) return false;
        if (kind == .enum_ty) {
            if (path.len == 1) {
                if (self.lookupScopedEnumVariant(sym)) |found| {
                    if (found.enum_ty == ty) return writeBits(self, image, found.vloc.discr, size);
                }
            } else variant_path: {
                const enum_name = self.tokSlice(path.toks[path.len - 2]);
                if (path.len == 2 and std.mem.eql(u8, enum_name, "Self")) {
                    if (self.self_ty != ty) return false;
                } else {
                    const enum_sym = self.ws.interner.lookup(enum_name) orelse break :variant_path;
                    const res = self.res;
                    const enum_item: ?root.ItemId = if (path.len == 2)
                        self.lookupBlockUse(enum_sym) orelse res.scopedType(self.scope, enum_sym) orelse
                            (if (self.file_id < res.file_scopes.items.len)
                                res.lookupInScope(res.file_scopes.items[self.file_id], enum_sym)
                            else
                                null) orelse res.lookupType(enum_sym)
                    else if (try self.moduleScope(path.toks[0 .. path.len - 2])) |mod_scope|
                        res.lookupInScope(mod_scope, enum_sym)
                    else
                        null;
                    const owner = enum_item orelse break :variant_path;
                    switch (res.items.items(.kind)[owner]) {
                        .enum_def => if (tc.item_to_type.get(owner) != ty and tc.enums.items(.item_id)[data] != owner) return error.InvalidLiteral,
                        .type_alias => if (tc.item_to_type.get(owner) != ty) return false,
                        else => break :variant_path,
                    }
                }
                const variant = tc.lookupEnumVariant(ty, sym) orelse return false;
                return writeBits(self, image, variant.discr, size);
            }
        }
        const item = (if (path.len == 1) self.lookupScopedConst(sym) else self.res.lookupInScope(try self.moduleScope(path.toks[0 .. path.len - 1]) orelse return false, sym)) orelse return false;
        const items = &self.res.items;
        if (items.items(.kind)[item] != .const_def or items.items(.owner_type)[item] != .empty) return false;
        var cursor = self.active_const;
        while (cursor) |c| : (cursor = c.previous) if (c.item == item) return error.ConstCycle;
        const frame = FnLowerer.ConstFrame{ .item = item, .previous = self.active_const };
        var ctx = itemContext(self, item);
        defer endContext(&ctx);
        ctx.active_const = &frame;
        if (self.res.declaring_block.get(item)) |block| try ctx.bindEnclosingItems(block);
        const decl = items.items(.ast_node)[item];
        if (try root.resolveLowerType(ctx.gpa, ctx.ws, ctx.res, tc, ctx.file_id, ctx.ast().nodes.items(.lhs)[decl], &ctx.localSubst()) != ty) return false;
        return encode(&ctx, ctx.ast().nodes.items(.rhs)[decl], ty, image);
    }
    if (kind == .array or kind == .slice) {
        if (tag == .expr_array) {
            if (kind == .array and rhs - lhs != count) return false;
            return arrayImage(self, a.extra_data.items[lhs..rhs], data, image);
        }
        if (tag == .expr_array_repeat) {
            const n = typeck.evalConstInAst(a, self.ws, self.res, tc, self.file_id, rhs, &self.subst, 0) orelse return false;
            if (kind == .array and n != count) return false;
            if (!try arrayImage(self, &.{lhs}, data, image)) return false;
            const stride = image.items.len - start;
            if (n > std.math.maxInt(u32) / stride) return false;
            try image.resize(self.gpa, start + n * stride);
            for (1..@max(n, 1)) |i| @memcpy(image.items[start + i * stride ..][0..stride], image.items[start..][0..stride]);
            return true;
        }
        if (data != typeck.TY_U8) return false;
        const bytes = if (tag == .expr_literal and (token == .byte_str_lit or token == .raw_byte_str_lit))
            try root.lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), token)
        else if (tag == .expr_unary) try self.byteArrayLiteral(node) orelse return false else return false;
        defer self.gpa.free(bytes);
        if (kind == .array and bytes.len != count) return false;
        try image.appendSlice(self.gpa, bytes);
        return true;
    }
    if (kind == .tuple or kind == .struct_ty) {
        const named = tag == .expr_struct_lit;
        if (kind == .tuple) {
            if (tag != .expr_tuple) return false;
        } else if (!named) {
            if (tag != .expr_call or a.nodes.items(.tag)[lhs] != .expr_path) return false;
            const path = self.collectPathSegments(a.nodes.items(.lhs)[lhs], a.nodes.items(.rhs)[lhs]);
            if (path.len != 1 or try self.tupleConstructorType(self.tokSlice(path.toks[0]), ty) != ty) return false;
        }
        const fields = if (tag == .expr_call) a.callArgs(node) else a.extra_data.items[lhs..rhs];
        if (fields.len != (if (kind == .tuple) count else tc.structs.items(.field_len)[data])) return false;
        @memset(try image.addManyAsSlice(self.gpa, size), 0);
        var seen: u128 = 0;
        for (fields, 0..) |f, i| {
            const field = if (named) blk: {
                if (a.nodes.items(.tag)[f] != .expr_struct_field) return false;
                const name = self.ws.interner.lookup(self.tokSlice(a.nodes.items(.main_tok)[f])) orelse return false;
                break :blk tc.lookupStructField(ty, name) orelse return false;
            } else if (kind == .tuple) self.tupleField(ty, @intCast(i)) orelse return false else tc.lookupStructFieldByIndex(ty, @intCast(i)) orelse return false;
            if (named) {
                if (field.index >= 128) return false;
                const mask = @as(u128, 1) << @intCast(field.index);
                if (seen & mask != 0) return false;
                seen |= mask;
            }
            const end = image.items.len;
            if (!try encode(self, if (named) a.nodes.items(.rhs)[f] else f, field.ty, image)) return false;
            const bytes = image.items[end..];
            if (field.offset +| bytes.len > size) return false;
            @memcpy(image.items[start + field.offset ..][0..bytes.len], bytes);
            image.shrinkRetainingCapacity(end);
        }
        return true;
    }
    const cast = tag == .expr_cast and tc.isInt(ty);
    if (cast and try root.resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, tc, self.file_id, rhs, &self.localSubst()) != ty) return false;
    const operand = signedOperand(self, if (cast) lhs else node);
    const neg = operand.neg;
    const lit = operand.lit;
    if (lit == parser.null_node or a.nodes.items(.tag)[lit] != .expr_literal) return false;
    const t = a.nodes.items(.main_tok)[lit];
    const txt = self.tokSlice(t);
    const bits: u128 = switch (self.lexed().tokens.items(.tag)[t]) {
        .kw_true, .kw_false => |k| if (ty == typeck.TY_BOOL and !neg) @intFromBool(k == .kw_true) else return false,
        .char_lit, .byte_lit => |k| blk: {
            if (neg or (!cast and ty != (if (k == .char_lit) typeck.TY_CHAR else typeck.TY_U8))) return false;
            break :blk parseCharLit(txt) orelse return false;
        },
        .int_lit => blk: {
            if (!tc.isInt(ty)) return false;
            if (!cast and neg and !tc.isSigned(ty)) return error.InvalidLiteral;
            const v = parseIntMagnitude(txt) orelse return false;
            if (!cast and !fitsIntegerWidth(tc, ty, size, v, neg)) return error.InvalidLiteral;
            break :blk if (neg) 0 -% v else v;
        },
        .float_lit => blk: {
            if (!tc.isFloat(ty)) return false;
            const digits = if (std.mem.endsWith(u8, txt, "f32") or std.mem.endsWith(u8, txt, "f64")) std.mem.trimEnd(u8, txt[0 .. txt.len - 3], "_") else txt;
            if (ty == typeck.TY_F32) {
                const v = std.fmt.parseFloat(f32, digits) catch return false;
                break :blk @as(u32, @bitCast(if (neg) -v else v));
            }
            const v = std.fmt.parseFloat(f64, digits) catch return false;
            break :blk @as(u64, @bitCast(if (neg) -v else v));
        },
        else => return false,
    };
    return writeBits(self, image, bits, size);
}

fn writeBits(self: *FnLowerer, image: *Image, bits: u128, size: u32) !bool {
    var buf: [16]u8 = undefined;
    std.mem.writeInt(u128, &buf, bits, .little);
    try image.appendSlice(self.gpa, buf[0..size]);
    return true;
}

const expr = @import("expr.zig");
pub const ConstRodataKey = root.ItemId;
const SliceGetter = struct { fn_id: root.FnId, ty: TypeId, count: ?u32 };
pub const ConstRodataVal = union(enum) {
    rodata: RodataData,
    slice_getter: SliceGetter,
    none,
    fn emit(data: @This(), self: *FnLowerer, item: root.ItemId, access: Access) anyerror!root.Val {
        switch (data) {
            .none => return expr.lowerItemAccess(self, item, access == .address, typeck.TY_ERROR),
            .rodata => |d| return d.emit(self, access),
            .slice_getter => |g| {
                const ptr = try self.b.call(g.fn_id, .ptr, &.{});
                if (g.count) |n| return .{ .kind = .slice, .ty = g.ty, .val = ptr, .len = try self.b.constU64(n) };
                return .{ .kind = .scalar, .ty = g.ty, .val = ptr };
            },
        }
    }
};
const RodataData = struct {
    ty: TypeId,
    off: u32,
    bytes: u32,
    count: ?u32,
    mode: enum { value, reference, static },
    fn emit(data: @This(), self: *FnLowerer, access: Access) !root.Val {
        const ptr = try self.b.strPtr(data.off, data.bytes);
        if (data.mode == .value) {
            // Reading a primitive array element cannot mutate or move the table.
            const tc = self.tctx;
            if (access == .read_index and tc.types.items(.tag)[data.ty] == .array and tc.isInt(tc.types.items(.a)[data.ty]))
                return .{ .kind = .agg_ptr, .ty = data.ty, .val = ptr };
            // Each use of a by-value constant can be mutated independently.
            const layout = self.tctx.layoutOf(data.ty);
            const slot = try self.emitEntryAlloca(@max(8, layout.size), @max(8, layout.@"align"));
            try self.emitCopyBytes(slot, ptr, data.bytes);
            return .{ .kind = .agg_ptr, .ty = data.ty, .val = slot };
        }
        if (data.count) |n| return .{ .kind = .slice, .ty = data.ty, .val = ptr, .len = try self.b.constU64(n) };
        if (data.mode == .reference) return .{ .kind = .scalar, .ty = data.ty, .val = ptr };
        if (data.mode == .static and access != .address) return self.emitLoadTyped(ptr, 0, data.ty);
        return .{ .kind = .agg_ptr, .ty = data.ty, .val = ptr };
    }
};

fn buffer(ctx: *FnLowerer) *Image {
    const image = &ctx.out.image_buf;
    if (image.capacity > 262144) image.clearAndFree(ctx.gpa) else image.clearRetainingCapacity();
    return image;
}
fn promote(ctx: *FnLowerer, ty: TypeId, init: NodeIndex, static: bool) !?RodataData {
    const tc = ctx.tctx;
    const tag = tc.types.items(.tag)[ty];
    var target = ty;
    var node = init;
    const borrowed = !static and (ty == typeck.TY_SLICE_U8 or tag == .ref_imm);
    if (borrowed) {
        target = if (ty == typeck.TY_SLICE_U8) try tc.internSlice(ctx.gpa, typeck.TY_U8) else tc.derefType(ty);
        const a = ctx.ast();
        if (a.nodes.items(.tag)[node] == .expr_unary and ctx.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[node]] == .amp) {
            node = a.nodes.items(.lhs)[node];
        } else if (a.nodes.items(.tag)[node] != .expr_literal) return null;
        const inner = tc.types.items(.tag)[target];
        if (inner != .array and inner != .slice) return null;
    } else if (!static and tag != .array and tag != .tuple and tag != .struct_ty) return null;

    const slice = tc.types.items(.tag)[target] == .slice;
    const flat_ty = if (slice) tc.types.items(.a)[target] else target;
    if (!isFlatConstantType(tc, flat_ty)) return null;
    const layout = tc.layoutOf(flat_ty);
    if (layout.size == 0 or (!static and !borrowed and layout.size < 8)) return null;
    const image = buffer(ctx);
    if (!try ctx.literalImage(node, target, image)) return null;
    const bytes = std.math.cast(u32, image.items.len) orelse return error.UnsupportedConstruct;
    const stride = std.mem.alignForward(u32, layout.size, layout.@"align");
    if (if (slice) bytes % stride != 0 else bytes != layout.size) return null;
    return .{
        .ty = ty,
        .bytes = bytes,
        .off = try ctx.out.module.addAlignedRodata(ctx.gpa, image.items, layout.@"align"),
        .count = if (slice) bytes / stride else null,
        .mode = if (static) .static else if (borrowed) .reference else .value,
    };
}

const Table = struct { elems: []const NodeIndex, elem: TypeId, stride: u32, payload: u32, start: u32 };
const capacity = root.LoweredModule.static_capacity;
fn tableGetter(ctx: *FnLowerer, item: root.ItemId, ty: TypeId, init: NodeIndex) anyerror!ConstRodataVal {
    const tc = ctx.tctx;
    const a = ctx.ast();
    if (ty == typeck.TY_SLICE_U8 or tc.types.items(.tag)[ty] != .ref_imm or a.nodes.items(.tag)[init] != .expr_unary or ctx.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[init]] != .amp) return .none;
    const node = a.nodes.items(.lhs)[init];
    if (a.nodes.items(.tag)[node] != .expr_array) return .none;
    const elems = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
    const target = tc.derefType(ty);
    const slice = tc.types.items(.tag)[target] == .slice;
    if (elems.len < 4 or (!slice and (tc.types.items(.tag)[target] != .array or tc.types.items(.b)[target] != elems.len))) return .none;
    const elem = tc.types.items(.a)[target];
    if (isFlatConstantType(tc, elem)) return .none;
    const el = tc.layoutOf(elem);
    const stride = std.mem.alignForward(u32, el.size, el.@"align");
    if (stride == 0 or elems.len > 262136 / stride) return .none;
    const payload = std.mem.alignForward(u32, @as(u32, @intCast(elems.len)) * stride, 8);
    const start = std.mem.alignForward(u32, ctx.out.static_end, @max(8, el.@"align"));
    if (start + payload + 8 > capacity - 131072) return .none;
    ctx.out.static_end = start + payload + 8;
    const id = try makeGetter(ctx, item, ty, .{ .elems = elems, .elem = elem, .stride = stride, .payload = payload, .start = start });
    return .{ .slice_getter = .{ .fn_id = id, .ty = ty, .count = if (slice) @intCast(elems.len) else null } };
}
fn initialize(b: *FnLowerer, t: Table) anyerror!root.ValueId {
    const base = try b.b.globalAddr(24);
    const zero = try b.b.constU64(0);
    const one = try b.b.constU64(1);
    const busy = try b.b.constU64(2);
    const arena_retry = try b.b.createBlock();
    const arena_check = try b.b.createBlock();
    const alloc = try b.b.createBlock();
    const done = try b.b.createBlock();
    try b.b.branch(try b.b.cmp(.cmp_ult, one, try b.b.atomicLoad(.u64, base)), done, arena_retry);
    b.b.switchToBlock(arena_retry);
    const arena_prior = try b.b.atomicCas(.u64, base, zero, one);
    try b.b.branch(try b.b.cmp(.cmp_eq, arena_prior, zero), alloc, arena_check);
    b.b.switchToBlock(arena_check);
    try b.b.sealBlock(arena_check);
    try b.b.branch(try b.b.cmp(.cmp_eq, arena_prior, one), arena_retry, done);
    try b.b.sealBlock(arena_retry);
    b.b.switchToBlock(alloc);
    try b.b.sealBlock(alloc);
    try b.b.atomicStore(.u64, base, try b.b.call(try b.helper(.box_alloc), .ptr, &.{try b.b.constU64(capacity)}));
    try b.b.jump(done);
    b.b.switchToBlock(done);
    try b.b.sealBlock(done);
    b.table_arena = try b.b.atomicLoad(.u64, base);
    const ptr = try b.b.gep(b.table_arena.?, try b.b.constU64(t.start), 1);
    const guard = try b.b.gep(ptr, try b.b.constU64(t.payload), 1);
    const retry = try b.b.createBlock();
    const check = try b.b.createBlock();
    const write = try b.b.createBlock();
    const ready = try b.b.createBlock();
    try b.b.branch(try b.b.cmp(.cmp_eq, try b.b.atomicLoad(.u64, guard), one), ready, retry);
    b.b.switchToBlock(retry);
    const prior = try b.b.atomicCas(.u64, guard, zero, busy);
    try b.b.branch(try b.b.cmp(.cmp_eq, prior, zero), write, check);
    b.b.switchToBlock(check);
    try b.b.sealBlock(check);
    try b.b.branch(try b.b.cmp(.cmp_eq, prior, one), ready, retry);
    try b.b.sealBlock(retry);
    b.b.switchToBlock(write);
    try b.b.sealBlock(write);
    for (t.elems, 0..) |node, i| try b.emitStoreTyped(ptr, @intCast(i * t.stride), t.elem, try b.lowerExprWithHint(node, t.elem));
    try b.b.atomicStore(.u64, guard, one);
    try b.b.jump(ready);
    b.b.switchToBlock(ready);
    try b.b.sealBlock(ready);
    return ptr;
}
fn makeGetter(self: *FnLowerer, item: root.ItemId, ty: TypeId, table: ?Table) anyerror!root.FnId {
    var buf: [48]u8 = undefined;
    const name = try self.ws.interner.intern(self.gpa, try std.fmt.bufPrint(&buf, "__blaze_{s}_{d}", .{ if (table != null) "const" else "static", item }));
    var child = FnLowerer{
        .gpa = self.gpa,
        .ws = self.ws,
        .res = self.res,
        .tctx = self.tctx,
        .out = self.out,
        .opts = self.opts,
        .active_const = self.active_const,
        .file_id = self.res.items.items(.file_id)[item],
        .item_id = item,
        .self_ty = typeck.TY_ERROR,
        .subst = .{},
        .abi = .{ .item_id = item, .fn_id = root.NONE, .has_sret = false, .ret_ty = ty, .ssa_param_count = 0, .ssa_ret_type = .ptr },
        .b = try root.ssa.SsaBuilder.init(self.b.allocator, self.ws.interner.get(name), &.{}, .ptr),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer child.deinit();
    child.alloca_blk = try child.b.createBlock();
    child.body_entry = try child.b.createBlock();
    try child.b.sealBlock(child.alloca_blk);
    child.b.switchToBlock(child.body_entry);
    if (table) |t| {
        child.scope = self.scope;
        child.subst.setItemScope(self.res, item);
        if (self.res.declaring_block.get(item)) |block| try child.bindEnclosingItems(block);
        try child.b.ret(try initialize(&child, t));
    } else try child.b.ret((try expr.lowerItemAccess(&child, item, true, typeck.TY_ERROR)).val);

    child.b.switchToBlock(child.alloca_blk);
    try child.b.jump(child.body_entry);
    try child.b.sealBlock(child.body_entry);
    const id = try root.appendRuntimeHelper(self.gpa, self.out, try root.finishBuilderFromArena(&child.b, self.gpa), 0, .ptr);
    if (table == null) try self.out.static_getter_fns.put(self.gpa, item, id);
    return id;
}

pub const Access = enum { value, address, read_index };

pub fn lowerItemAccess(self: *FnLowerer, item: root.ItemId, access: Access, receiver: TypeId) anyerror!root.Val {
    // Associated constants can depend on the entire impl substitution.
    if (receiver != typeck.TY_ERROR or self.res.items.items(.owner_type)[item] != .empty)
        return expr.lowerItemAccess(self, item, access == .address, receiver);
    if (self.out.wave_parent) |parent| {
        if (parent.const_rodata_cache.get(item)) |data| {
            var inherited = data;
            switch (inherited) {
                .none => {},
                .rodata => |*d| d.off |= root.LoweredModule.published,
                .slice_getter => |*getter| getter.fn_id |= root.LoweredModule.published,
            }
            return inherited.emit(self, item, access);
        }
    }
    if (self.out.const_rodata_cache.get(item)) |data| return data.emit(self, item, access);
    var cursor = self.active_const;
    while (cursor) |active| : (cursor = active.previous) {
        if (active.item == item) return error.ConstCycle;
    }
    var ctx = itemContext(self, item);
    defer endContext(&ctx);
    const frame = FnLowerer.ConstFrame{ .item = item, .previous = self.active_const };
    ctx.active_const = &frame;
    const node = self.res.items.items(.ast_node)[item];
    const a = ctx.ast();
    const init = a.nodes.items(.rhs)[node];
    const type_node = a.nodes.items(.lhs)[node];
    if (init == parser.null_node or type_node == parser.null_node) return expr.lowerItemAccess(self, item, access == .address, receiver);
    if (self.res.declaring_block.get(item)) |block| try ctx.bindEnclosingItems(block);
    const ty = try root.resolveLowerType(self.gpa, self.ws, self.res, self.tctx, ctx.file_id, type_node, &ctx.localSubst());
    if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len) return expr.lowerItemAccess(self, item, access == .address, receiver);
    const tc = ctx.tctx;
    if (tc.isInt(ty)) {
        const operand = signedOperand(&ctx, init);
        const lit_node = operand.lit;
        if (lit_node != parser.null_node and a.nodes.items(.tag)[lit_node] == .expr_literal) {
            const t = a.nodes.items(.main_tok)[lit_node];
            if (ctx.lexed().tokens.items(.tag)[t] == .int_lit) {
                const txt = ctx.tokSlice(t);
                const mag = parseIntMagnitude(txt);
                if (mag == null or !fitsIntegerWidth(tc, ty, tc.layoutOf(ty).size, mag.?, operand.neg)) {
                    self.noteError("InvalidLiteral", txt, lit_node, "integer literal out of range for constant type");
                    return error.InvalidLiteral;
                }
            }
        }
    }
    const static = a.nodes.items(.tag)[node] == .item_static;
    const tag = self.tctx.types.items(.tag)[ty];
    if (!tc.isInt(ty) and isFlatConstantType(tc, ty) and (tag == .enum_ty or tc.layoutOf(ty).size < 8)) {
        _ = try literalImage(&ctx, init, ty, buffer(&ctx));
    }
    if (static and tag == .lazy_lock_ty) return expr.lowerItemAccess(self, item, access == .address, receiver);
    const existing = self.out.static_getter_fns.get(item) orelse blk: {
        const parent = self.out.wave_parent orelse break :blk null;
        const id = parent.static_getter_fns.get(item) orelse break :blk null;
        break :blk id | root.LoweredModule.published;
    };
    if (existing == null and (!static or ctx.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[node] + 1] != .kw_mut)) {
        if (try promote(&ctx, ty, init, static)) |data| {
            // Each static must have one address across every body.
            if (static and self.out.wave_parent != null) return error.RequiresOwner;
            try self.out.const_rodata_cache.put(self.gpa, item, .{ .rodata = data });
            return data.emit(self, access);
        }
    }
    if (!static) {
        const data = try tableGetter(&ctx, item, ty, init);
        try self.out.const_rodata_cache.put(self.gpa, item, data);
        return data.emit(self, item, access);
    }
    const getter = existing orelse try makeGetter(self, item, ty, null);
    const ptr = try self.b.call(getter, .ptr, &.{});
    if (access != .address and tag != .atomic_ty and tag != .once_lock_ty) return self.emitLoadTyped(ptr, 0, ty);
    return .{ .kind = .agg_ptr, .ty = ty, .val = ptr };
}

pub fn lowerArrayLit(self: *FnLowerer, start: u32, end: u32, hint: TypeId) anyerror!root.Val {
    if (end - start >= 8) {
        const elem = self.arrayElemHint(hint);
        if (isFlatConstantType(self.tctx, elem)) {
            const image = buffer(self);
            const elems = self.ast().extra_data.items[start..end];
            if (try arrayImage(self, elems, elem, image)) {
                const ty = try self.tctx.internArray(self.gpa, elem, end - start);
                const layout = self.tctx.layoutOf(ty);
                if (layout.size != 0 and layout.size == image.items.len) {
                    const off = try self.out.module.addAlignedRodata(self.gpa, image.items, layout.@"align");
                    const slot = try self.emitEntryAlloca(@max(8, layout.size), @max(8, layout.@"align"));
                    try self.emitCopyBytes(slot, try self.b.strPtr(off, layout.size), layout.size);
                    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
                }
            }
        }
    }
    return expr.lowerArrayLit(self, start, end, hint);
}
