const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const inferIntLitType = root.inferIntLitType;
const parseByteOrCharLit = root.parseByteOrCharLit;

pub fn lowerLiteral(self: *FnLowerer, tok: u32, hint_ty: TypeId) !Val {
    const ttag = self.lexed().tokens.items(.tag)[tok];
    const text = self.tokSlice(tok);
    switch (ttag) {
        .kw_true => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(1) },
        .kw_false => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) },
        .int_lit => {
            const ty = inferIntLitType(text, hint_ty);
            if (self.tctx.isInt128(ty)) {
                const suffix = std.mem.endsWith(u8, text, "u128") or std.mem.endsWith(u8, text, "i128");
                const digits = std.mem.trimEnd(u8, if (suffix) text[0 .. text.len - 4] else text, "_");
                return self.const128(ty, std.fmt.parseInt(u128, digits, 0) catch return error.InvalidLiteral);
            }
            const v = typeck.parseRustInt(text) orelse return error.InvalidLiteral;

            return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(v) };
        },
        .float_lit => {
            const trimmed = if (std.mem.endsWith(u8, text, "f64") or std.mem.endsWith(u8, text, "f32"))
                text[0 .. text.len - 3]
            else
                text;
            var clean_buf: [128]u8 = undefined;
            var clean_len: usize = 0;
            for (trimmed) |c| {
                if (c != '_' and clean_len < clean_buf.len) {
                    clean_buf[clean_len] = c;
                    clean_len += 1;
                }
            }
            if (std.mem.endsWith(u8, text, "f32") or (hint_ty == typeck.TY_F32 and !std.mem.endsWith(u8, text, "f64"))) {
                const small = std.fmt.parseFloat(f32, clean_buf[0..clean_len]) catch return error.InvalidLiteral;
                return .{ .kind = .scalar, .ty = typeck.TY_F32, .val = try self.b.constU64(@bitCast(@as(f64, small))) };
            }
            const fv = std.fmt.parseFloat(f64, clean_buf[0..clean_len]) catch return error.InvalidLiteral;
            return .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.constU64(@bitCast(fv)) };
        },
        .byte_lit => {
            const bval = parseByteOrCharLit(text);
            return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(bval) };
        },
        .char_lit => {
            const cval = if (std.mem.startsWith(u8, text, "'\\u{")) blk: {
                if (!std.mem.endsWith(u8, text, "}'")) return error.InvalidLiteral;
                const cp = std.fmt.parseInt(u32, text[4 .. text.len - 2], 16) catch return error.InvalidLiteral;
                if (cp > 0x10ffff or (cp >= 0xd800 and cp <= 0xdfff)) return error.InvalidLiteral;
                break :blk cp;
            } else parseByteOrCharLit(text);
            return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64(cval) };
        },
        .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit => {
            const bytes = try lexer.unescapeStringLit(self.gpa, text, ttag);
            defer self.gpa.free(bytes);
            if (ttag == .c_str_lit or ttag == .raw_c_str_lit) return self.literalBytes(bytes, try cStrRef(self.tctx, self.gpa));
            if (ttag == .byte_str_lit or ttag == .raw_byte_str_lit) {
                const ty = try self.byteStringType(bytes.len);
                const off = try self.out.module.addAlignedRodata(self.gpa, bytes, 8);
                return .{ .kind = .scalar, .ty = ty, .val = try self.b.strPtr(off, @intCast(bytes.len)) };
            }
            return self.literalBytes(bytes, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
        },
        else => return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) },
    }
}

// include_bytes! has already expanded to a byte literal in the defining
// file. Decode the same token for promoted arrays as for runtime values.
pub fn byteArrayLiteral(self: *FnLowerer, node: NodeIndex) !?[]u8 {
    const a = self.ast();
    const l = self.lexed();
    if (l.tokens.items(.tag)[a.nodes.items(.main_tok)[node]] != .star) return null;
    const literal = a.nodes.items(.lhs)[node];
    if (literal == parser.null_node or a.nodes.items(.tag)[literal] != .expr_literal) return null;
    const tok = a.nodes.items(.main_tok)[literal];
    const tag = l.tokens.items(.tag)[tok];
    if (tag != .byte_str_lit and tag != .raw_byte_str_lit) return null;
    return try lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
}

pub fn byteStringType(self: *FnLowerer, len: usize) !TypeId {
    const array_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, @intCast(len));
    return self.tctx.internRef(self.gpa, array_ty, false);
}

pub fn copyArray(self: *FnLowerer, src_ptr: ValueId, array_ty: TypeId) !Val {
    const layout = self.tctx.layoutOf(array_ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
    try self.emitCopyBytes(slot, src_ptr, layout.size);
    return .{ .kind = .agg_ptr, .ty = array_ty, .val = slot };
}

// Like &Path, &CStr has a distinct reference identity but shares a
// slice ABI. Its metadata counts the terminating NUL.
pub fn cStrRef(tc: *typeck.TypeContext, gpa: std.mem.Allocator) !TypeId {
    const bytes = try tc.internSlice(gpa, typeck.TY_U8);
    return @import("../../typeck/intern.zig").internRaw(tc, gpa, .ref_imm, bytes, 1);
}

pub fn lowerCStrMethod(self: *FnLowerer, node: NodeIndex, name: []const u8) anyerror!?Val {
    const pointer = std.mem.eql(u8, name, "as_ptr");
    const bytes = std.mem.eql(u8, name, "to_bytes");
    if (!pointer and !bytes and !std.mem.eql(u8, name, "to_bytes_with_nul")) return null;
    if (self.ast().nodes.items(.tag)[node] == .expr_literal) {
        const tok = self.ast().nodes.items(.main_tok)[node];
        const tag = self.lexed().tokens.items(.tag)[tok];
        if (tag != .c_str_lit and tag != .raw_c_str_lit) return null;
    } else {
        const sym = try self.localPathSym(node);
        if (sym == .empty) return null;
        const loc = self.lookupLocal(sym) orelse return null;
        if (!self.tctx.isFatSlice(loc.ty) or self.tctx.types.items(.b)[loc.ty] != 1 or loc.ty != try cStrRef(self.tctx, self.gpa)) return null;
    }
    var recv = try self.lowerExprWithHint(node, typeck.TY_ERROR);
    if (pointer) return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, typeck.TY_I8, false), .val = recv.val };
    recv.ty = typeck.TY_SLICE_U8;
    if (bytes) recv.len = try self.b.sub(recv.len, try self.b.constU64(1));
    return recv;
}
