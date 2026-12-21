const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const typeck = root.typeck;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const isPairType = root.isPairType;
const FnLowerer = root.FnLowerer;
const orderingCode = FnLowerer.orderingCode;
const FpCategory = FnLowerer.FpCategory;
const AtomicOrdering = FnLowerer.AtomicOrdering;
const scopedVariant = @import("paths.zig").scopedVariant;

// =========================================================================
// Calls, Methods, Closures, Trait Defaults, Blanket `&'a M`, Std Intrinsics
// =========================================================================

pub fn patternLeafToken(self: *const FnLowerer, pat: NodeIndex) u32 {
    return patternLeafInAst(self.ast(), self.lexed(), pat);
}

pub fn patternLeafInAst(a: *const parser.Ast, l: *const lexer.LexResult, pat: NodeIndex) u32 {
    const start = a.nodes.items(.main_tok)[pat];
    const tags = l.tokens.items(.tag);
    const end: @TypeOf(tags[start]) = switch (a.nodes.items(.tag)[pat]) {
        .pat_path => return if (a.nodes.items(.rhs)[pat] > a.nodes.items(.lhs)[pat]) a.nodes.items(.rhs)[pat] - 1 else start,
        .pat_tuple_struct => .l_paren,
        .pat_struct => .l_brace,
        else => return start,
    };
    var t = start;
    var leaf = start;
    while (t < tags.len and tags[t] != end and tags[t] != .eof) : (t += 1) {
        if (tags[t].isAnyKeywordOrIdent()) leaf = t;
    }
    return leaf;
}

pub fn patternHint(self: *FnLowerer, pat: NodeIndex) Allocator.Error!TypeId {
    const a = self.ast();
    if (pat == parser.null_node) return typeck.TY_ERROR;
    const tag = a.nodes.items(.tag)[pat];
    switch (tag) {
        .pat_slice => {
            const elems = a.extra_data.items[a.nodes.items(.lhs)[pat]..a.nodes.items(.rhs)[pat]];
            if (sliceRestIndex(self, elems) != null) return typeck.TY_ERROR;
            return self.tctx.internArray(self.gpa, typeck.TY_ERROR, @intCast(elems.len));
        },
        .pat_or => {
            const left = try self.patternHint(a.nodes.items(.lhs)[pat]);
            if (left != typeck.TY_ERROR) return left;
            return self.patternHint(a.nodes.items(.rhs)[pat]);
        },
        .pat_path, .pat_ident, .pat_tuple_struct, .pat_struct => {},
        else => return typeck.TY_ERROR,
    }
    const start = if (tag == .pat_path) a.nodes.items(.lhs)[pat] else a.nodes.items(.main_tok)[pat];
    const leaf = self.patternLeafToken(pat);
    const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(leaf));
    const path = self.collectPathSegments(start, leaf + 1);
    if (tag == .pat_tuple_struct and std.mem.eql(u8, self.tokSlice(leaf), "Some")) {
        const pats = a.extra_data.items[a.nodes.items(.lhs)[pat]..a.nodes.items(.rhs)[pat]];
        if (pats.len == 1) {
            const inner = try self.patternHint(pats[0]);
            if (inner != typeck.TY_ERROR) return self.tctx.internOption(self.gpa, inner);
        }
    }
    if (path.len >= 2) {
        const owner = try self.ws.interner.intern(self.gpa, self.tokSlice(path.toks[path.len - 2]));
        const ty = try self.associatedOwner(path, owner);
        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty and
            self.tctx.lookupEnumVariant(ty, sym) != null) return ty;
    } else if (scopedVariant(self, sym)) |found| return found.enum_ty;
    if (tag != .pat_struct and tag != .pat_tuple_struct) return typeck.TY_ERROR;
    const item = if (path.len >= 2) blk: {
        const scope = try self.moduleScope(path.toks[0 .. path.len - 1]) orelse return typeck.TY_ERROR;
        break :blk self.res.scopedType(scope, sym);
    } else self.lookupBlockUse(sym) orelse self.res.scopedType(self.scope, sym);
    const ty = self.tctx.item_to_type.get(item orelse return typeck.TY_ERROR) orelse return typeck.TY_ERROR;
    return if (self.tctx.types.items(.tag)[ty] == .struct_ty) ty else typeck.TY_ERROR;
}

pub fn lowerPatLitVal(self: *FnLowerer, pat_node: NodeIndex, target_ty: TypeId) anyerror!ValueId {
    const a = self.ast();
    const tok = a.nodes.items(.main_tok)[pat_node];
    const is_neg = a.nodes.items(.lhs)[pat_node] == 1;
    const lv = try self.toScalar(try self.lowerLiteral(tok, target_ty));
    return if (is_neg) try self.b.sub(try self.b.constU64(0), lv) else lv;
}

const ReceiveError = enum { RecvError, RecvTimeoutError, TryRecvError };

pub fn receiveError(self: *FnLowerer, ty: TypeId) ?ReceiveError {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = self.tctx.types.items(.a)[ty];
    if (self.tctx.structs.items(.item_id)[sid] != NONE) return null;
    return std.meta.stringToEnum(ReceiveError, self.ws.interner.get(self.tctx.structs.items(.name)[sid]));
}

pub fn sliceRestIndex(self: *FnLowerer, pats: []const NodeIndex) ?usize {
    for (pats, 0..) |pat, i| {
        if (self.ast().nodes.items(.tag)[pat] == .pat_rest) return i;
    }
    return null;
}

// The parser represents both (p) and (p,) as singleton tuples.
pub fn groupedPattern(self: *FnLowerer, pat: NodeIndex) ?NodeIndex {
    const a = self.ast();
    const start = a.nodes.items(.lhs)[pat];
    if (a.nodes.items(.rhs)[pat] != start + 1) return null;
    const tags = self.lexed().tokens.items(.tag);
    var depth: usize = 1;
    var i = a.nodes.items(.main_tok)[pat] + 1;
    while (i < tags.len) : (i += 1) {
        switch (tags[i]) {
            .l_paren => depth += 1,
            .r_paren => {
                depth -= 1;
                if (depth == 0) return if (tags[i - 1] == .comma) null else a.extra_data.items[start];
            },
            .eof => return null,
            else => {},
        }
    }
    return null;
}

pub fn tuplePatternField(self: *FnLowerer, sty: TypeId, idx: usize) !typeck.FieldLoc {
    const name = self.tctx.structNameSym(sty) orelse return error.UnsupportedConstruct;
    if (std.mem.startsWith(u8, self.ws.interner.get(name), "$cmp::Reverse")) {
        if (idx != 0) return error.UnsupportedConstruct;
        const inner = try self.ws.interner.intern(self.gpa, "0");
        return self.tctx.lookupStructField(sty, inner) orelse return error.UnsupportedConstruct;
    }
    return self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse return error.UnsupportedConstruct;
}

// The built-in address constructors return the payload directly. Its type
// selects the family, so the first bytes are address data, never a tag.
pub fn addressPattern(self: *FnLowerer, pat: NodeIndex, ty: TypeId) ?bool {
    const a = self.ast();
    if (pat == parser.null_node or a.nodes.items(.tag)[pat] != .pat_tuple_struct) return null;
    const leaf = self.patternLeafToken(pat);
    const variant = self.tokSlice(leaf);
    const v6 = std.mem.eql(u8, variant, "V6");
    if (!v6 and !std.mem.eql(u8, variant, "V4")) return null;
    const path = self.collectPathSegments(a.nodes.items(.main_tok)[pat], leaf + 1);
    if (path.len < 2) return null;
    const name = self.tokSlice(path.toks[path.len - 2]);
    const base = self.tctx.derefAll(self.tctx.resolveType(ty));
    const owner = @import("../stdlib.zig").netOwner(self, base);
    if (std.mem.eql(u8, name, "IpAddr")) {
        if (owner == .Ipv6Addr) return v6;
        if (owner == .Ipv4Addr or base == typeck.TY_U32) return !v6;
    } else if (std.mem.eql(u8, name, "SocketAddr")) {
        if (owner == .SocketAddr or owner == .SocketAddrV4) return !v6;
        if (base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .generic_param) {
            const sym: SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[base]));
            if (std.mem.eql(u8, self.ws.interner.get(sym), "SocketAddrV6")) return v6;
        }
    }
    return null;
}

pub const PatternPayload = union(enum) {
    field: TypeId,
    borrowed: TypeId,
    v4,
    v6,

    pub fn load(payload: PatternPayload, self: *FnLowerer, raw: ValueId) !Val {
        return switch (payload) {
            .field => |ty| try self.emitLoadTyped(raw, 8, ty),
            .borrowed => |ty| try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = ty, .val = raw }),
            .v4 => .{ .kind = .scalar, .ty = typeck.TY_U32, .val = raw },
            .v6 => .{
                .kind = .agg_ptr,
                .ty = try self.tctx.internIpv6Addr(self.gpa, self.ws),
                .val = try self.b.bitAnd(raw, try self.b.constU64(0x7fff_ffff_ffff_ffff)),
            },
        };
    }
};

// Even a nested reference pattern must never read an inactive variant.
fn matchPayload(self: *FnLowerer, present: ValueId, raw: ValueId, payload: PatternPayload, pats: []const NodeIndex) anyerror!?ValueId {
    if (pats.len == 0 or (payload == .field and payload.field == typeck.TY_VOID)) return present;
    const check = try self.b.createBlock();
    const done = try self.b.createBlock();
    const matched = self.allocVarId();
    try self.b.writeVar(matched, self.b.current_block, present);
    try self.b.branch(present, check, done);
    self.b.switchToBlock(check);
    try self.b.sealBlock(check);
    if (try self.emitPatCondition(pats[0], try payload.load(self, raw))) |inner|
        try self.b.writeVar(matched, self.b.current_block, inner);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return try self.b.readVar(matched, done);
}

/// Returns `null` if pattern always matches (irrefutable), or boolean `ValueId` condition otherwise.
pub fn emitPatCondition(self: *FnLowerer, pat_node: NodeIndex, scrut: Val) anyerror!?ValueId {
    if (pat_node == parser.null_node) return null;
    const a = self.ast();
    const ptag = a.nodes.items(.tag)[pat_node];
    // Scalar patterns inspect the referent, including inside tuple and enum payloads.
    if (ptag == .pat_lit or ptag == .pat_range) {
        const ty = self.tctx.resolveType(scrut.ty);
        if (ty < self.tctx.types.len and !isPairType(self.tctx, ty)) switch (self.tctx.types.items(.tag)[ty]) {
            .ref_imm, .ref_mut => return self.emitPatCondition(pat_node, try self.emitLoadTyped(try self.toScalar(scrut), 0, self.tctx.derefType(ty))),
            else => {},
        };
    }
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    const main_tok = a.nodes.items(.main_tok)[pat_node];

    const sty = self.tctx.resolveType(self.tctx.derefAll(self.tctx.resolveType(scrut.ty)));
    const sty_tag = if (sty < self.tctx.types.len) self.tctx.types.items(.tag)[sty] else typeck.TypeTag.prim;

    switch (ptag) {
        .pat_wild, .pat_rest => return null,
        .pat_or => {
            const lc = (try self.emitPatCondition(lhs, scrut)) orelse return null;
            const rc = (try self.emitPatCondition(rhs, scrut)) orelse return null;
            return try self.b.bitOr(lc, rc);
        },
        .pat_lit => {
            const literal_tag = self.lexed().tokens.items(.tag)[main_tok];
            if (literal_tag == .str_lit or literal_tag == .raw_str_lit or
                literal_tag == .byte_str_lit or literal_tag == .raw_byte_str_lit)
                return try self.emitGenericEq(try self.coerceToByteSlice(scrut), try self.lowerLiteral(main_tok, scrut.ty));
            const lv = try self.lowerPatLitVal(pat_node, scrut.ty);
            return try self.b.cmp(.cmp_eq, try self.toScalar(scrut), lv);
        },
        .pat_slice => {
            const sl = try self.coerceToByteSlice(scrut);
            const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
            const stride = @max(self.tctx.layoutOf(elem).size, 1);
            const pats = a.extra_data.items[lhs..rhs];
            const rest = sliceRestIndex(self, pats);
            const count = pats.len - @as(usize, @intFromBool(rest != null));
            const fits = try self.b.cmp(if (rest == null) .cmp_eq else .cmp_ule, try self.b.constU64(count), sl.len);
            if (count == 0) return fits;

            // A length mismatch must bypass every element load.
            const check = try self.b.createBlock();
            const done = try self.b.createBlock();
            const matched = self.allocVarId();
            try self.b.writeVar(matched, self.b.current_block, fits);
            try self.b.branch(fits, check, done);
            self.b.switchToBlock(check);
            try self.b.sealBlock(check);
            var cond: ?ValueId = null;
            for (pats, 0..) |pat, i| {
                if (rest == i or a.nodes.items(.tag)[pat] == .pat_wild) continue;
                const index = if (i < (rest orelse pats.len))
                    try self.b.constU64(i)
                else
                    try self.b.sub(sl.len, try self.b.constU64(pats.len - i));
                const value = try self.emitLoadTyped(try self.b.gep(sl.val, index, stride), 0, elem);
                if (try self.emitPatCondition(pat, value)) |test_val| {
                    cond = if (cond) |prev| try self.b.bitAnd(prev, test_val) else test_val;
                }
            }
            if (cond) |result| try self.b.writeVar(matched, self.b.current_block, result);
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return try self.b.readVar(matched, done);
        },
        .pat_range => {
            const r_op = self.lexed().tokens.items(.tag)[main_tok];
            const inclusive = (r_op == .dot_dot_eq or r_op == .dot_dot_dot);
            const sv = try self.toScalar(scrut);
            const signed = self.tctx.isSigned(scrut.ty);
            var cond: ?ValueId = null;
            if (lhs != parser.null_node) {
                // The parser stores a path start token for a named lower bound,
                // but a node index for a literal. Their numeric IDs may overlap.
                const lo_v = if (self.lexed().tokens.items(.tag)[main_tok - 1].isAnyKeywordOrIdent())
                    try self.toScalar(try self.lowerPathExpr(pat_node, lhs, main_tok, sty))
                else
                    try self.lowerPatLitVal(lhs, sty);
                cond = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo_v, sv);
            }
            if (rhs != parser.null_node) {
                const hi_v = if (rhs < a.nodes.len and a.nodes.items(.tag)[rhs] == .pat_lit)
                    try self.lowerPatLitVal(rhs, scrut.ty)
                else
                    try self.toScalar(try self.lowerPathExpr(rhs, a.nodes.items(.lhs)[rhs], a.nodes.items(.rhs)[rhs], sty));
                const hi_c = if (inclusive)
                    try self.b.cmp(if (signed) .cmp_le else .cmp_ule, sv, hi_v)
                else
                    try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, sv, hi_v);
                cond = if (cond) |c| try self.b.bitAnd(c, hi_c) else hi_c;
            }
            return cond;
        },
        .pat_ref => {
            const derefed = try self.emitLoadTyped(try self.toScalar(scrut), 0, self.tctx.derefType(scrut.ty));
            return self.emitPatCondition(lhs, derefed);
        },
        .pat_tuple => {
            if (groupedPattern(self, pat_node)) |inner| return self.emitPatCondition(inner, scrut);
            if (sty_tag != .tuple) return null;
            const inner_pats = a.extra_data.items[lhs..rhs];
            var cond: ?ValueId = null;
            for (inner_pats, 0..) |ip, i| {
                if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                const field = self.tupleField(sty, @intCast(i)) orelse break;
                const fv = try self.emitLoadTyped(try self.toScalar(scrut), field.offset, field.ty);
                if (try self.emitPatCondition(ip, fv)) |fc| {
                    cond = if (cond) |c| try self.b.bitAnd(c, fc) else fc;
                }
            }
            return cond;
        },
        .pat_path, .pat_ident => {
            if (ptag == .pat_ident and lhs != parser.null_node) return self.emitPatCondition(lhs, scrut);
            const txt = if (ptag == .pat_path and rhs > lhs) self.tokSlice(rhs - 1) else self.tokSlice(main_tok);
            if (ptag == .pat_path and rhs >= lhs + 3) {
                if (receiveError(self, sty)) |kind| {
                    if (kind != .RecvError and std.mem.eql(u8, self.tokSlice(rhs - 3), @tagName(kind))) {
                        const empty = if (kind == .RecvTimeoutError) "Timeout" else "Empty";
                        const code: u64 = if (std.mem.eql(u8, txt, empty)) 0 else if (std.mem.eql(u8, txt, "Disconnected")) 1 else return error.UnsupportedConstruct;
                        return try self.b.cmp(.cmp_eq, try self.b.load64(scrut.val, 0), try self.b.constU64(code));
                    }
                }
            }
            if (sty == typeck.TY_FP_CATEGORY and ptag == .pat_path) {
                const category = std.meta.stringToEnum(FpCategory, txt) orelse return error.UnsupportedConstruct;
                return try self.b.cmp(.cmp_eq, scrut.val, try self.b.constU64(@backingInt(category)));
            }
            if (sty == typeck.TY_ATOMIC_ORDERING and ptag == .pat_path) {
                const order = std.meta.stringToEnum(AtomicOrdering, txt) orelse return error.UnsupportedConstruct;
                return try self.b.cmp(.cmp_eq, scrut.val, try self.b.constU64(@backingInt(order)));
            }
            if (sty == typeck.TY_ORDERING and ptag == .pat_path) {
                if (orderingCode(txt)) |code| return try self.b.cmp(.cmp_eq, scrut.val, try self.b.constU64(code));
            }
            if (sty_tag == .option_ty and std.mem.eql(u8, txt, "None")) {
                const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                return try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0));
            }
            const sym = try self.ws.interner.intern(self.gpa, txt);
            if (sty_tag == .enum_ty) {
                const imported = if (ptag == .pat_ident or rhs == lhs +| 1) scopedVariant(self, sym) else null;
                const variant = if (imported) |found| blk: {
                    if (found.enum_ty != sty) return error.UnsupportedConstruct;
                    break :blk found.vloc;
                } else self.tctx.lookupEnumVariant(sty, sym);
                if (variant) |vloc| {
                    const has_payload = self.tctx.enumHasPayload(sty);
                    const discr = if (has_payload)
                        try self.b.load64(try self.toScalar(scrut), 0)
                    else
                        try self.toScalar(scrut);
                    const expected: u64 = if (!has_payload and self.tctx.layoutOf(sty).size == 4)
                        @bitCast(@as(i64, @as(i32, @truncate(@as(i64, @bitCast(vloc.discr))))))
                    else
                        vloc.discr;
                    return try self.b.cmp(.cmp_eq, discr, try self.b.constU64(expected));
                }
            }
            // Check scoped/global `const` patterns (e.g. `CALL => ...`, `RET => ...`, `PROTECTED => ...`, `START if guard => ...`)!
            if (ptag == .pat_path or (ptag == .pat_ident and lhs == parser.null_node and rhs == parser.null_node)) {
                if (self.lookupScopedConst(sym)) |c_item| {
                    const cv = try self.lowerConstItem(c_item);
                    return try self.emitGenericEq(scrut, cv);
                }
                if (ptag == .pat_path and rhs >= lhs + 3) {
                    const segs = self.collectPathSegments(lhs, rhs);
                    if (segs.len >= 2) {
                        const owner_str = self.tokSlice(segs.toks[segs.len - 2]);
                        if ((std.mem.eql(u8, owner_str, "Ipv4Addr") or std.mem.eql(u8, owner_str, "Ipv6Addr")) and
                            (std.mem.eql(u8, txt, "LOCALHOST") or std.mem.eql(u8, txt, "UNSPECIFIED")))
                        {
                            const expected = try self.lowerPathExpr(pat_node, lhs, rhs, sty);
                            // IpAddr packs V4 inline, while a standalone Ipv4Addr is a struct.
                            if (sty == typeck.TY_U32 and std.mem.eql(u8, owner_str, "Ipv4Addr"))
                                return try self.b.cmp(.cmp_eq, scrut.val, try self.b.load32(expected.val, 0));
                            return try self.emitGenericEq(scrut, expected);
                        }
                        const owner_sym: SymId = if (std.mem.eql(u8, owner_str, "Self"))
                            self.tctx.structNameSym(self.self_ty) orelse .empty
                        else
                            try self.ws.interner.intern(self.gpa, owner_str);
                        if (try self.lowerAssociatedConst(segs, owner_sym, sym)) |cv|
                            return try self.emitGenericEq(scrut, cv);
                    }
                }
            }
            return null;
        },
        .pat_tuple_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (@import("../stdlib.zig").netOwner(self, sty) == .IpAddr and inner_pats.len == 1) {
                const raw = try self.toScalar(try self.loadThroughRefs(scrut));
                const v6 = try self.b.cmp(.cmp_lt, raw, try self.b.constU64(0));
                if (std.mem.eql(u8, vname, "V6")) return matchPayload(self, v6, raw, .v6, inner_pats);
                if (std.mem.eql(u8, vname, "V4")) return matchPayload(self, try self.b.cmp(.cmp_eq, v6, try self.b.constU64(0)), raw, .v4, inner_pats);
            }
            if (addressPattern(self, pat_node, sty)) |matches| {
                if (inner_pats.len != 1) return error.UnsupportedConstruct;
                if (!matches) return try self.b.constU64(0);
                return self.emitPatCondition(inner_pats[0], scrut);
            }
            if (sty_tag == .struct_ty) {
                const base = try self.loadThroughRefs(scrut);
                var matched: ?ValueId = null;
                for (inner_pats, 0..) |ip, idx| {
                    if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                    const field = try tuplePatternField(self, sty, idx);
                    const value = try self.emitLoadTyped(base.val, field.offset, field.ty);
                    if (try self.emitPatCondition(ip, value)) |cond|
                        matched = if (matched) |prev| try self.b.bitAnd(prev, cond) else cond;
                }
                return matched;
            }
            if (sty_tag == .cow_ty) {
                const owned = std.mem.eql(u8, vname, "Owned");
                if (!owned and !std.mem.eql(u8, vname, "Borrowed")) return error.UnsupportedConstruct;
                const base = (try self.loadThroughRefs(scrut)).val;
                const present = try self.b.cmp(.cmp_eq, try self.b.load64(base, 0), try self.b.constU64(@intFromBool(owned)));
                return matchPayload(self, present, base, if (owned) .{ .field = try self.cowOwnedType(sty) } else .{ .borrowed = sty }, inner_pats);
            }
            if ((sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) or sty_tag == .result_ty) {
                const ok = std.mem.eql(u8, vname, "Ok");
                const err = std.mem.eql(u8, vname, "Err");
                if (sty_tag == .result_ty and !ok and !err) return error.UnsupportedConstruct;
                const base = try self.toScalar(scrut);
                const present = try self.b.cmp(if (ok) .cmp_eq else .cmp_ne, try self.b.load64(base, 0), try self.b.constU64(0));
                const ty = self.tctx.resolveType(if (err) self.tctx.types.items(.b)[sty] else self.tctx.types.items(.a)[sty]);
                return matchPayload(self, present, base, .{ .field = ty }, inner_pats);
            }
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    const discr = if (self.tctx.enumHasPayload(sty))
                        try self.b.load64(try self.toScalar(scrut), 0)
                    else
                        try self.toScalar(scrut);
                    const tag_ok = try self.b.cmp(.cmp_eq, discr, try self.b.constU64(vloc.discr));
                    if (!self.tctx.enumHasPayload(sty) or inner_pats.len == 0) return tag_ok;
                    // Short-circuit sub-pattern checks only when discriminant matches!
                    const chk_blk = try self.b.createBlock();
                    const done_blk = try self.b.createBlock();
                    const res_v = self.allocVarId();
                    try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
                    try self.b.branch(tag_ok, chk_blk, done_blk);
                    self.b.switchToBlock(chk_blk);
                    try self.b.sealBlock(chk_blk);
                    var sub_ok = try self.b.constU64(1);
                    var off: u32 = 8;
                    for (inner_pats, 0..) |ip, idx| {
                        if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                        const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else typeck.TY_U64;
                        const fl = self.tctx.layoutOf(pt);
                        const al = @max(fl.@"align", 1);
                        off = (off +| (al - 1)) & ~(al - 1);
                        const pv = try self.emitLoadTyped(try self.toScalar(scrut), off, pt);
                        if (try self.emitPatCondition(ip, pv)) |ic| {
                            sub_ok = try self.b.bitAnd(sub_ok, ic);
                        }
                        off +|= fl.size;
                    }
                    try self.b.writeVar(res_v, self.b.current_block, sub_ok);
                    try self.b.jump(done_blk);
                    self.b.switchToBlock(done_blk);
                    try self.b.sealBlock(done_blk);
                    return try self.b.readVar(res_v, done_blk);
                }
            }
            return null;
        },
        .pat_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    const discr = if (self.tctx.enumHasPayload(sty))
                        try self.b.load64(try self.toScalar(scrut), 0)
                    else
                        try self.toScalar(scrut);
                    const tag_ok = try self.b.cmp(.cmp_eq, discr, try self.b.constU64(vloc.discr));
                    if (!self.tctx.enumHasPayload(sty) or inner_pats.len == 0) return tag_ok;
                    const chk_blk = try self.b.createBlock();
                    const done_blk = try self.b.createBlock();
                    const res_v = self.allocVarId();
                    try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
                    try self.b.branch(tag_ok, chk_blk, done_blk);
                    self.b.switchToBlock(chk_blk);
                    try self.b.sealBlock(chk_blk);
                    var sub_ok = try self.b.constU64(1);
                    for (inner_pats) |fp| {
                        const ftag = a.nodes.items(.tag)[fp];
                        if (ftag == .pat_rest) continue;
                        if (ftag != .pat_field) continue;
                        const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                        const sub_pat = a.nodes.items(.lhs)[fp];
                        var off: u32 = 8;
                        for (vloc.payload_tys, 0..) |pt, pidx| {
                            const pl = self.tctx.layoutOf(pt);
                            const al = @max(pl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fname) {
                                const pv = try self.emitLoadTyped(try self.toScalar(scrut), off, pt);
                                if (try self.emitPatCondition(sub_pat, pv)) |ic| {
                                    sub_ok = try self.b.bitAnd(sub_ok, ic);
                                }
                                break;
                            }
                            off +|= pl.size;
                        }
                    }
                    try self.b.writeVar(res_v, self.b.current_block, sub_ok);
                    try self.b.jump(done_blk);
                    self.b.switchToBlock(done_blk);
                    try self.b.sealBlock(done_blk);
                    return try self.b.readVar(res_v, done_blk);
                }
            }
            if (sty_tag == .struct_ty) {
                var cond: ?ValueId = null;
                for (inner_pats) |fp| {
                    const ftag = a.nodes.items(.tag)[fp];
                    if (ftag == .pat_rest or ftag != .pat_field) continue;
                    const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                    const sub_pat = a.nodes.items(.lhs)[fp];
                    if (self.tctx.lookupStructField(sty, fname)) |floc| {
                        const fv = try self.emitLoadTyped(try self.toScalar(scrut), floc.offset, floc.ty);
                        if (try self.emitPatCondition(sub_pat, fv)) |fc| {
                            cond = if (cond) |c| try self.b.bitAnd(c, fc) else fc;
                        }
                    }
                }
                return cond;
            }
            return null;
        },
        else => return null,
    }
}
