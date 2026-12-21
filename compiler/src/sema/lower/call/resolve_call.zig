const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const TypeId = root.TypeId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const PathMethod = FnLowerer.PathMethod;
const PathCall = FnLowerer.PathCall;
const IntEndian = FnLowerer.IntEndian;
const floatBitsType = FnLowerer.floatBitsType;
const floatQueryType = FnLowerer.floatQueryType;
const PathSegs = FnLowerer.PathSegs;
const primitiveFromName = root.primitiveFromName;
const CallSite = @import("dispatch.zig").CallSite;
const lowerOwnedArgument = @import("construct.zig").lowerOwnedArgument;
const lowerArgument = @import("construct.zig").lowerArgument;
const unknownFunction = @import("construct.zig").unknownFunction;
const convertArray = @import("construct.zig").convertArray;

pub fn resolveCall(self: *FnLowerer, site: *const CallSite, path_tags: []const lexer.TokenTag, path_turbofish: ?[2]u32) anyerror!Val {
    const args = site.args;
    const call_node = site.call_node;
    const hint_ty = site.hint_ty;
    const path_end = site.path_end;
    const segs = site.segs;
    const last_str = site.last_str;
    const declared_owner = site.declared_owner;
    const alias_ty = site.alias_ty;
    const scoped_owner = site.scoped_owner;

    if (scoped_owner == null and segs.len >= 2) {
        const owner = site.owner_name;
        if (try @import("../stdlib/collections.zig").hashOwnerCall(self, owner, last_str, args)) |value| return value;
    }
    // 7. Built-in `usize::from(x)` / `u64::from(x)` / `i64::from(x)` & `from_le_bytes` / `from_be_bytes`!
    const angled_type = segs.len == 1 and path_tags[segs.start] == .lt and segs.toks[0] == segs.start + 4 and path_tags[segs.start + 2] == .gt;
    if ((segs.len >= 2 or angled_type) and args.len == 1) {
        const ty_name = self.tokSlice(if (angled_type) segs.start + 1 else segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, ty_name, "char") and site.op == .decode_utf16) {
            const units = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return decodeUtf16(self, units);
        }
        if (std.mem.eql(u8, ty_name, "ExitCode") and site.op == .from)
            return self.convertPrimitive((try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal()), typeck.TY_U8);
        const unchecked_char = site.op == .from_u32_unchecked;
        const try_char = site.op == .try_from;
        if (std.mem.eql(u8, ty_name, "char") and (unchecked_char or try_char or site.op == .from_u32)) {
            const cp = (try lowerArgument(self, args[0], typeck.TY_U32) orelse return self.poisonVal());
            return self.charFromCodePoint(cp, unchecked_char, try_char);
        }
        if (std.mem.eql(u8, ty_name, "char") and site.op == .from) {
            const source = (try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal());
            if (source.ty != typeck.TY_U8 and source.ty != typeck.TY_CHAR) return error.UnsupportedConstruct;
            return self.convertPrimitive(source, typeck.TY_CHAR);
        }
        const prim_ty: ?TypeId = primitiveFromName(ty_name) orelse blk: {
            const owner_sym = try self.ws.interner.intern(self.gpa, ty_name);
            const resolved = if (angled_type) try self.resolveTypeSpan(segs.start + 1, segs.start + 2) else if (alias_ty != typeck.TY_ERROR) alias_ty else try @import("../traits/mono.zig").projectedOwner(self, segs, owner_sym);
            break :blk if (resolved < self.tctx.types.len and (self.tctx.isInt(resolved) or self.tctx.isFloat(resolved) or resolved == typeck.TY_BOOL)) resolved else null;
        };
        if (prim_ty) |pty| {
            if (self.tctx.isInt(pty)) {
                const method = if (site.op == .from_le) "to_le" else if (site.op == .from_be) "to_be" else last_str;
                if (std.meta.stringToEnum(IntEndian, method) != null) {
                    const value = (try lowerArgument(self, args[0], pty) orelse return self.poisonVal());
                    if (value.ty != pty) return error.UnsupportedConstruct;
                    return (try self.integerMethod(value, method, &.{})) orelse error.UnsupportedConstruct;
                }
            }
            if (self.tctx.isFloat(pty)) {
                if (site.op == .from_bits) {
                    const bits_ty = floatBitsType(pty);
                    const bits = (try lowerArgument(self, args[0], bits_ty) orelse return self.poisonVal());
                    if (bits.ty != bits_ty) return error.UnsupportedConstruct;
                    return .{ .kind = .scalar, .ty = pty, .val = if (pty == typeck.TY_F32) try self.expandF32(bits.val) else bits.val };
                }
                if (floatQueryType(pty, last_str) != null) {
                    const value = (try lowerArgument(self, args[0], pty) orelse return self.poisonVal());
                    if (value.ty != pty) return error.UnsupportedConstruct;
                    return (try self.floatMethod(value, pty, last_str, &.{})) orelse return error.UnsupportedConstruct;
                }
            }
            if (site.op == .from) return self.convertPrimitive((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), pty);
            if (self.tctx.isInt(pty) and site.op == .try_from)
                return self.tryFromInteger((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), pty);
            const is_le = site.op == .from_le_bytes or site.op == .from_ne_bytes;
            const is_be = site.op == .from_be_bytes;
            if (is_le or is_be) {
                const n_bytes = self.tctx.layoutOf(pty).size;
                const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
                const arr_v = (try lowerArgument(self, args[0], arr_ty) orelse return self.poisonVal());
                const bits_ty = if (self.tctx.isFloat(pty)) floatBitsType(pty) else pty;
                const bits = try self.emitLoadTyped(try self.toScalar(arr_v), 0, bits_ty);
                const value = if (is_le) bits else (try self.integerMethod(bits, "to_be", &.{})) orelse return error.UnsupportedConstruct;
                if (bits_ty == pty) return value;
                return .{ .kind = .scalar, .ty = pty, .val = if (pty == typeck.TY_F32) try self.expandF32(value.val) else value.val };
            }
        }
    }

    if (args.len == 1 and std.mem.eql(u8, if (site.imported_fn) |alias| self.ws.interner.get(alias.name) else last_str, "Wrapping") and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "num")))
    {
        const inner_hint = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else
            self.tctx.wrappingInner(hint_ty) orelse typeck.TY_ERROR;
        const infer_integer = inner_hint == typeck.TY_ERROR and self.ast().nodes.items(.tag)[args[0]] == .expr_literal;
        const val = (try lowerArgument(self, args[0], if (infer_integer) typeck.TY_I32 else inner_hint) orelse return self.poisonVal());
        const inner_ty = if (inner_hint != typeck.TY_ERROR) inner_hint else val.ty;
        return self.wrappingValue(try self.tctx.internWrapping(self.gpa, self.ws, inner_ty), val);
    }
    // 8. Tuple struct constructor `ByteSet([0; 4])` / `BitSet([0; 4])` / `LineTerminator(...)` / `NoCaptures(())`!
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym) == null and self.lookupScopedConst(sym) == null and self.lookupBlockUse(sym) == null) {
            var gi = self.local_glob_enums.items.len;
            while (gi > 0) {
                gi -= 1;
                const ety = self.local_glob_enums.items[gi];
                if (self.tctx.lookupEnumVariant(ety, sym)) |vloc| return self.lowerVariantCall(ety, vloc, args);
            }
        }
    }
    {
        const sty = if (segs.len == 1)
            try self.tupleConstructorType(last_str, hint_ty)
        else blk: {
            const scope = try self.moduleScope(segs.toks[0 .. segs.len - 1]) orelse break :blk typeck.TY_ERROR;
            const leaf = try self.ws.interner.intern(self.gpa, last_str);
            const item = self.res.scopedType(scope, leaf) orelse break :blk typeck.TY_ERROR;
            break :blk self.constructorType(item, hint_ty);
        };
        if (sty < self.tctx.types.len and self.tctx.types.items(.tag)[sty] == .struct_ty and
            self.tctx.structs.items(.is_tuple)[self.tctx.types.items(.a)[sty]])
        {
            return self.constructTupleStruct(sty, args);
        }
    }

    if (args.len == 1) {
        const from = site.op == .try_from;
        const into = site.op == .try_into;
        const owner_name = if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
        const angled = from and segs.len == 1 and path_tags[segs.start] == .lt;
        const inferred = (from and std.mem.eql(u8, owner_name, "TryFrom")) or
            (into and std.mem.eql(u8, owner_name, "TryInto"));
        if (angled or (inferred and (declared_owner == null or self.res.items.items(.kind)[declared_owner.?] == .trait_def))) {
            var target = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                hint_ty;
            if (angled) {
                // The outer '>' may share a token with a nested generic's '>'.
                const close = segs.toks[0] - 2;
                var end = segs.start + 1;
                var depth: u32 = 0;
                while (end < close) : (end += 1) {
                    if (depth == 0 and path_tags[end] == .kw_as) break;
                    switch (path_tags[end]) {
                        .lt => depth += 1,
                        .gt => depth -|= 1,
                        .shr => depth -|= 2,
                        else => {},
                    }
                }
                if (end == close and path_tags[end] == .shr) end += 1;
                target = try self.resolveTypeSpan(segs.start + 1, end);
            }
            if (target != typeck.TY_ERROR and target < self.tctx.types.len) {
                const symbol = self.concreteOwner(target, .empty);
                const trait = try self.ws.interner.intern(self.gpa, "TryFrom");
                const method = try self.ws.interner.intern(self.gpa, "try_from");
                if (self.lookupTraitMethod(target, symbol, trait, method)) |item|
                    return self.emitGenericItemCall(item, target, null, args, path_turbofish, hint_ty);
                if (target == typeck.TY_CHAR) {
                    const cp = try lowerArgument(self, args[0], typeck.TY_U32) orelse return self.poisonVal();
                    return self.charFromCodePoint(cp, false, true);
                }
                if (self.tctx.isInt(target)) {
                    const input = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                    return self.tryFromInteger(input, target);
                }
                const array = self.tctx.derefAll(target);
                if (self.tctx.types.items(.tag)[array] == .array)
                    return convertArray(self, args[0], target, array);
            }
        }
    }
    // Angle-bracketed paths hide the trait segments from collectPathSegments.
    {
        var qualified_ty = typeck.TY_ERROR;
        var trait_path = segs;
        const qualified = path_tags[segs.start] == .lt and segs.len == 1;
        if (qualified) {
            var pos = segs.start + 1;
            while (pos < segs.toks[0] and path_tags[pos] != .kw_as) pos += 1;
            if (pos < segs.toks[0]) {
                qualified_ty = try self.resolveTypeSpan(segs.start + 1, pos);
                trait_path = self.collectPathSegments(pos + 1, path_end);
            } else if (segs.toks[0] == segs.start + 6 and std.mem.eql(u8, self.tokSlice(segs.start + 1), "[") and
                std.mem.eql(u8, self.tokSlice(segs.start + 2), "u8") and std.mem.eql(u8, self.tokSlice(segs.start + 3), "]"))
            {
                const slice = try self.tctx.internSlice(self.gpa, typeck.TY_U8);
                const method = try self.ws.interner.intern(self.gpa, last_str);
                if (self.lookupReceiverMethod(slice, try associatedSymbol(self, slice), method)) |item|
                    return self.emitGenericItemCall(item, slice, null, args, path_turbofish, hint_ty);
            }
        }
        if (trait_path.len >= 2) {
            const owner = if (qualified) try self.scopedOwner(trait_path) else scoped_owner;
            const is_trait = if (owner) |id| self.res.items.items(.kind)[id] == .trait_def else true;
            const name = self.tokSlice(trait_path.toks[trait_path.len - 2]);
            const trait = if (owner) |id| self.res.items.items(.name)[id] else try self.ws.interner.intern(self.gpa, name);
            const method = try self.ws.interner.intern(self.gpa, last_str);
            if (qualified and owner == null and qualified_ty != typeck.TY_ERROR and args.len == 0 and std.mem.eql(u8, name, "Default") and site.op == .default) return self.emitDefaultValue(qualified_ty);
            const decl = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = method });
            if (owner == null and !qualified and args.len == 2 and std.mem.eql(u8, name, "PartialEq") and site.op == .eq) {
                const left = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                const right = try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal();
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.emitGenericEq(left, right) };
            }
            const write_all = args.len == 2 and self.explicitStdOwner(trait_path) and
                std.mem.eql(u8, name, "Write") and site.op == .write_all;
            if (!qualified and is_trait and decl != null and !self.takesReceiver(decl.?) and hint_ty != typeck.TY_ERROR and hint_ty < self.tctx.types.len) infer_self: {
                const row = self.res.items.get(decl.?);
                const ast = &self.ws.files.items(.ast)[row.file_id];
                const ret = ast.fnInfo(row.ast_node).ret_ty;
                if (ret == parser.null_node) break :infer_self;
                const path = ast.nodes.get(ret);
                if (path.tag != .ty_path) break :infer_self;
                const lex = &self.ws.files.items(.lexed)[row.file_id];
                const src = self.ws.files.items(.src)[row.file_id];
                const tags = lex.tokens.items(.tag);
                var leaf = path.lhs;
                while (leaf + 2 < path.rhs and tags[leaf + 1] == .colon_colon) leaf += 2;
                if (leaf >= path.rhs) break :infer_self;
                const head = resolve.tokText(src, lex, leaf);
                if (path.rhs == path.lhs + 1 and std.mem.eql(u8, head, "Self")) {
                    qualified_ty = hint_ty;
                } else if (leaf + 3 < path.rhs and tags[leaf + 1] == .lt and std.mem.eql(u8, resolve.tokText(src, lex, leaf + 2), "Self")) {
                    const tag = self.tctx.types.items(.tag)[hint_ty];
                    const sig = self.tctx.fn_sigs.get(decl.?) orelse break :infer_self;
                    if (self.tctx.types.items(.tag)[sig.ret_ty] == tag and
                        ((tag == .result_ty and tags[leaf + 3] == .comma) or
                            (tag == .option_ty and tags[leaf + 3] == .gt)))
                        qualified_ty = self.tctx.types.items(.a)[hint_ty];
                }
            }
            if (is_trait and qualified_ty != typeck.TY_ERROR and decl != null and !self.takesReceiver(decl.?)) {
                const symbol = if (self.tctx.types.items(.tag)[qualified_ty] == .map_ty) try mapOwner(self, call_node, trait, null) orelse return unknownFunction(self, call_node, segs) else self.concreteOwner(qualified_ty, .empty);
                if (args.len == 1 and std.mem.eql(u8, name, "From") and site.op == .from) {
                    const source = try lowerOwnedArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                    return try self.callFromImpl(symbol, qualified_ty, source, null) orelse unknownFunction(self, call_node, segs);
                }
                const item = try @import("../traits.zig").arrayMethod(self, qualified_ty, trait, method) orelse self.traitMethodOrDefault(qualified_ty, symbol, trait, method) orelse return unknownFunction(self, call_node, segs);
                return self.emitGenericItemCall(item, qualified_ty, null, args, path_turbofish, hint_ty);
            }
            if (args.len != 0 and is_trait and (write_all or (decl != null and self.takesReceiver(decl.?)))) {
                const recv = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                const ty = self.tctx.derefAll(recv.ty);
                const symbol = if (self.tctx.types.items(.tag)[ty] == .map_ty) try mapOwner(self, call_node, trait, args[0]) orelse return unknownFunction(self, call_node, segs) else self.concreteOwner(ty, .empty);
                if (try @import("../traits.zig").arrayMethod(self, ty, trait, method) orelse self.traitMethodOrDefault(ty, symbol, trait, method)) |item|
                    return @import("generic_call.zig").emitGenericItemCallWithReceiver(self, item, ty, recv, args[0], args[1..], path_turbofish, hint_ty);
                if (write_all) {
                    if (try self.collectionMethod(args[0], recv, last_str, args[1..])) |value| return value;
                    const data = try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
                    return self.emitWriterAll(recv, data, .bytes);
                }
                return unknownFunction(self, call_node, segs);
            }
        }
    }

    if (segs.len >= 2 and args.len == 0 and site.op == .default) {
        const owner_str = if (site.builtin_alias) |b| @tagName(b) else self.tokSlice(segs.toks[segs.len - 2]);

        // Resolve the owner just like a field type, preserving
        // scoped imports and explicit generic arguments.
        if (inferredBoxOwner(self, site, owner_str))
            return self.emitDefaultValue(hint_ty);
        const default_owner_ty = if (alias_ty != typeck.TY_ERROR) alias_ty else if (segs.len == 2 and std.mem.eql(u8, owner_str, "Self"))
            self.self_ty
        else
            try self.resolveTypeSpan(segs.toks[0], segs.toks[segs.len - 1] - 1);
        if (segs.toks[segs.len - 2] + 2 == segs.toks[segs.len - 1] and hint_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[default_owner_ty] == self.tctx.types.items(.tag)[hint_ty] and
            (self.tctx.types.items(.tag)[hint_ty] == .option_ty or (self.tctx.types.items(.tag)[hint_ty] == .vec_ty and !self.isDeque(hint_ty))))
            return self.emitDefaultValue(hint_ty);
        if (default_owner_ty != typeck.TY_ERROR) return self.emitDefaultValue(default_owner_ty);
    }

    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (segs.start == segs.toks[0]) if (self.res.lookupFn(sym)) |item|
            return self.emitGenericItemCall(item, typeck.TY_ERROR, null, args, path_turbofish, hint_ty);
        if (self.lookupLocal(sym) == null and self.lookupScopedConst(sym) == null) {
            if (self.lookupScopedEnumVariant(sym)) |found| return self.lowerVariantCall(found.enum_ty, found.vloc, args);
        }
    }

    // A local callable, tuple constructor or variant named B takes
    // precedence over the unqualified bstr helper.
    if (args.len == 1 and site.op == .B) {
        const namespace = if (self.importedOwner(segs)) |alias|
            self.ws.interner.get(alias.name)
        else if (segs.len >= 2)
            self.tokSlice(segs.toks[segs.len - 2])
        else
            "";
        if (segs.len == 1 or std.mem.eql(u8, namespace, "bstr")) {
            const bytes = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
        }
    }

    // Resolve user functions before the mem intrinsics.
    if (args.len == 1 and site.op == .transmute and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem")))
    {
        return transmute(self, args[0], path_turbofish, hint_ty);
    }
    const is_swap = site.op == .swap;
    if (args.len == 2 and (is_swap or site.op == .replace) and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
        const dst_hint = if (!is_swap and hint_ty != typeck.TY_ERROR and hint_ty != typeck.TY_VOID)
            try self.tctx.internRef(self.gpa, hint_ty, true)
        else
            typeck.TY_ERROR;
        var dst = (try lowerArgument(self, args[0], dst_hint) orelse return self.poisonVal());
        if (self.tctx.types.items(.tag)[dst.ty] != .ref_mut or dst.kind != .scalar) return error.UnsupportedConstruct;
        // `&mut Box<T>` deref-coerces to `&mut T` when replacing the inner value.
        if (!is_swap and hint_ty != typeck.TY_ERROR) {
            while (self.tctx.types.items(.tag)[dst.ty] == .ref_mut) {
                const inner = self.tctx.derefType(dst.ty);
                if (inner == hint_ty or inner >= self.tctx.types.len or self.tctx.types.items(.tag)[inner] != .box_ty) break;
                dst = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[inner], true), .val = try self.b.load64(dst.val, 0) };
            }
        }
        return self.pointerOperation(dst, if (is_swap) .swap else .replace, args[1..]);
    }
    if (args.len == 1 and site.op == .take and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
        const dst = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
        if (self.tctx.types.items(.tag)[dst.ty] != .ref_mut or dst.kind != .scalar) return error.UnsupportedConstruct;
        const inner = self.tctx.types.items(.a)[dst.ty];
        const old = try self.emitSnapshot(dst.val, inner);
        const def = try self.emitDefaultValue(inner);
        try self.emitStoreTyped(dst.val, 0, inner, def);
        return old;
    }
    if (args.len == 1 and site.op == .forget and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
        const forgotten = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        try self.consumeLocal(args[0], .forget);
        // A projected File aliases its parent slot. Invalidate just that field.
        if (forgotten.kind == .agg_ptr and self.tctx.hostType(.File) == forgotten.ty)
            try self.b.store64(forgotten.val, try self.b.constU64(std.math.maxInt(u64)), 0);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (args.len == 2 and (site.op == .min or site.op == .max) and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "cmp")))
    {
        const lhs = (try lowerArgument(self, args[0], hint_ty) orelse return self.poisonVal());
        const rhs = (try lowerArgument(self, args[1], if (hint_ty != typeck.TY_ERROR) hint_ty else lhs.ty) orelse return self.poisonVal());
        return self.selectExtremum(lhs, rhs, site.op == .min);
    }
    if (self.opts.print_error) {
        std.debug.print("  -> unknown call: {s} (segs={d}) in {s}\n", .{ last_str, segs.len, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
    }
    return unknownFunction(self, call_node, segs);
}

// Match resolve's slice impl keys both at <[u8]>::f and inside its default
// body, where Self carries only the concrete type and no path spelling.
fn associatedSymbol(self: *FnLowerer, ty: TypeId) !SymId {
    if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .slice) {
        const elem = self.tctx.types.items(.a)[ty];
        return self.ws.interner.intern(self.gpa, if (elem == typeck.TY_U8) "[u8]" else "slice");
    }
    return self.concreteOwner(ty, .empty);
}

// Builtin impls from independent dependencies share a symbol index. When
// ordinary lookup is ambiguous, prefer the enclosing impl for Self, or a
// unique impl in this crate for a concrete primitive. Never pick the first
// global entry: e.g. different crates can both extend i32 with from_bits.
fn localBuiltinMethod(self: *FnLowerer, segs: PathSegs, ty: TypeId, owner: SymId, name: SymId) !?PathMethod {
    if (segs.len != 2 or segs.start != segs.toks[0]) return null;
    const spelling = self.ws.interner.get(owner);
    if (std.mem.eql(u8, spelling, "Self")) {
        if (self.item_id >= self.res.items.len) return null;
        const node = self.res.items.items(.impl_node)[self.item_id];
        if (node != parser.null_node) {
            const file = self.res.items.items(.file_id)[self.item_id];
            const tree = &self.ws.files.items(.ast)[file];
            for (tree.implInfo(node).members) |member| {
                const id = self.res.item_by_node.get(.{ .file = file, .node = member }) orelse continue;
                if (self.res.items.items(.name)[id] == name and self.res.items.items(.kind)[id] == .method_def)
                    return .{ .item = id, .ty = ty };
            }
        }
        const trait = self.res.items.items(.trait_name)[self.item_id];
        if (trait == .empty or ty == typeck.TY_ERROR) return null;
        const method = self.traitMethodOrDefault(ty, try associatedSymbol(self, ty), trait, name) orelse return null;
        return .{ .item = method, .ty = ty };
    }
    if (receiverItem(self.tctx, ty) != NONE) return null;
    if ((primitiveFromName(spelling) orelse return null) != ty) return null;
    const crates = self.ws.files.items(.crate_id);
    var candidate: ?PathMethod = null;
    var cursor = self.res.first_builtin_impl.get(owner);
    while (cursor) |index| {
        const row = self.res.trait_impls.items[index];
        cursor = row.next_for_owner;
        if (crates[row.file_id] != crates[self.file_id]) continue;
        const info = self.ws.files.items(.ast)[row.file_id].implInfo(row.impl_node);
        for (info.members) |member| {
            const id = self.res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
            if (self.res.items.items(.name)[id] != name or self.res.items.items(.kind)[id] != .method_def) continue;
            const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, info.self_ty, &.{ .scope = row.scope });
            if (target != ty) continue;
            if (candidate != null) return null;
            candidate = .{ .item = id, .ty = ty };
        }
    }
    return candidate;
}

// Both map families share a TypeId. Recover the spelling without evaluating
// the receiver again. A constructor path ends in the method, a type in the owner.
fn mapOperand(self: *FnLowerer, input: root.NodeIndex) root.NodeIndex {
    const ast = self.ast();
    var node = input;
    while (node != parser.null_node) {
        const n = ast.nodes.get(node);
        if (n.tag == .ty_ref or n.tag == .expr_paren or (n.tag == .expr_unary and self.lexed().tokens.items(.tag)[n.main_tok] == .amp)) {
            node = n.lhs;
            continue;
        }
        break;
    }
    return node;
}

fn mapSpelling(self: *FnLowerer, input: root.NodeIndex) ?SymId {
    const ast = self.ast();
    const node = mapOperand(self, input);
    if (node == parser.null_node) return null;
    const n = ast.nodes.get(node);
    const path = if (n.tag == .expr_call) ast.nodes.get(n.lhs) else n;
    if (path.tag != .ty_path and path.tag != .expr_path) return null;
    const segs = self.collectPathSegments(path.lhs, path.rhs);
    const offset: usize = if (n.tag == .expr_call) 2 else 1;
    if (segs.len < offset) return null;
    const name = self.tokSlice(segs.toks[segs.len - offset]);
    const family = @import("dispatch.zig").Owner.mapFamily(name) orelse return null;
    return self.ws.interner.lookup(@tagName(family));
}

fn receiverMapOwner(self: *FnLowerer, input: root.NodeIndex) !?SymId {
    const ast = self.ast();
    const node = mapOperand(self, input);
    const sym = try self.localPathSym(node);
    if (sym == .empty) return mapSpelling(self, node);
    if (self.macro_ast != null or self.item_id >= self.res.items.len) return null;
    const row = self.res.items.get(self.item_id);
    if (row.file_id != self.file_id or (row.kind != .fn_def and row.kind != .method_def)) return null;
    const info = ast.fnInfo(row.ast_node);
    // Blocks follow their children in the AST. Search enclosing blocks
    // innermost first, ignoring later declarations and closed sibling blocks.
    if (info.body != parser.null_node) {
        var i = node + 1;
        while (i <= info.body) : (i += 1) {
            const block = ast.nodes.get(i);
            if (block.tag != .expr_block or block.main_tok > ast.nodes.items(.main_tok)[node]) continue;
            var end = block.rhs;
            while (end > block.lhs) {
                end -= 1;
                const stmt = ast.extra_data.items[end];
                if (stmt >= node or ast.nodes.items(.tag)[stmt] != .stmt_let) continue;
                const binding = ast.letInfo(stmt);
                if (try self.bindingSym(binding.pat) == sym)
                    return mapSpelling(self, binding.ty) orelse mapSpelling(self, binding.init_expr);
            }
        }
    }
    for (info.params) |param| {
        const p = ast.nodes.get(param);
        if (try self.bindingSym(p.lhs) == sym) return mapSpelling(self, p.rhs);
    }
    return null;
}

fn mapOwner(self: *FnLowerer, call: root.NodeIndex, trait: SymId, receiver: ?root.NodeIndex) !?SymId {
    const ast = self.ast();
    const stmt = call + 1;
    if (receiver) |arg| {
        if (try receiverMapOwner(self, arg)) |owner| return owner;
    } else if (stmt < ast.nodes.len and ast.nodes.items(.tag)[stmt] == .stmt_let) {
        const info = ast.letInfo(stmt);
        if (info.init_expr == call) {
            if (mapSpelling(self, info.ty)) |owner| return owner;
        }
    }
    var selected: ?SymId = null;
    for ([_][]const u8{ "BTreeMap", "HashMap" }) |name| {
        const symbol = self.ws.interner.lookup(name) orelse continue;
        if (!self.res.hasTraitImpl(symbol, trait)) continue;
        if (selected != null) return null;
        selected = symbol;
    }
    return selected;
}

pub fn transmute(self: *FnLowerer, arg: root.NodeIndex, path_turbofish: ?[2]u32, hint_ty: TypeId) anyerror!Val {
    const path_tags = self.lexed().tokens.items(.tag);
    var src_ty: TypeId = typeck.TY_ERROR;
    var dst_ty = hint_ty;
    if (path_turbofish) |tf| {
        var cursor = tf[0];
        const first = typeck.nextGenericArg(path_tags, &cursor, tf[1]) orelse return error.UnsupportedConstruct;
        const target = if (typeck.nextGenericArg(path_tags, &cursor, tf[1])) |second| blk: {
            if (cursor < tf[1]) return error.UnsupportedConstruct;
            src_ty = try transmuteType(self, first[0], first[1]);
            break :blk second;
        } else first;
        if (!std.mem.eql(u8, self.tokSlice(target[0]), "_"))
            dst_ty = try transmuteType(self, target[0], target[1]);
    }
    if (dst_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const val = (try lowerOwnedArgument(self, arg, src_ty) orelse return self.poisonVal());
    const src_layout = self.tctx.layoutOf(val.ty);
    const dst_layout = self.tctx.layoutOf(dst_ty);
    if (val.ty == typeck.TY_ERROR or src_layout.size != dst_layout.size) return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(
        @max(src_layout.size, dst_layout.size, 8),
        @max(src_layout.@"align", dst_layout.@"align", 8),
    );
    try self.emitStoreTyped(slot, 0, val.ty, val);
    return self.emitLoadTyped(slot, 0, dst_ty);
}

// Block aliases are absent from the nominal block type table. Resolve their
// parsed RHS before using a generic placeholder as a transmute layout.
fn transmuteType(self: *FnLowerer, start: u32, end: u32) !TypeId {
    const ty = try self.resolveTypeSpan(start, end);
    if (end != start + 1 or self.tctx.types.items(.tag)[ty] != .generic_param) return ty;
    return resolveBlockAlias(self, ty);
}

pub fn resolveBlockAlias(self: *FnLowerer, ty: TypeId) !TypeId {
    if (self.tctx.types.items(.tag)[ty] != .generic_param) return ty;
    const name = self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty])));
    const a = &self.ws.files.items(.ast)[self.file_id];
    var block = self.subst.block;
    while (block != parser.null_node) {
        for (a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]]) |stmt| {
            if (a.nodes.items(.tag)[stmt] != .stmt_item) continue;
            const item = a.nodes.items(.lhs)[stmt];
            if (item == parser.null_node or a.nodes.items(.tag)[item] != .item_type_alias or a.cfg_disabled_nodes.contains(item)) continue;
            if (std.mem.eql(u8, self.tokSlice(a.nodes.items(.lhs)[item]), name))
                return root.resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, a.nodes.items(.rhs)[item], &self.localSubst());
        }
        block = self.res.block_parents.get(.{ .file = self.file_id, .node = block }) orelse break;
    }
    return ty;
}

fn decodeUtf16(self: *FnLowerer, units: Val) anyerror!Val {
    const vec = try self.consumeIterator(try self.forIterator(units), .collect, typeck.TY_ERROR);
    if (self.bufferElem(vec.ty) != typeck.TY_U16) return error.UnsupportedConstruct;
    const input = try self.coerceToByteSlice(vec);
    const result = try self.tctx.internResult(self.gpa, typeck.TY_CHAR, typeck.TY_U16);
    const output = try self.newVec(result);
    const b = &self.b;
    const pos = self.allocVarId();
    const check = try b.createBlock();
    const body = try b.createBlock();
    const invalid = try b.createBlock();
    const valid = try b.createBlock();
    const advance = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(pos, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(pos, check);
    try b.branch(try b.cmp(.cmp_ult, i, input.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const decoded = try @import("std_owner.zig").decodeWide(self, input, i);
    const off = try b.sub(decoded.scalar, try b.constU64(0xd800));
    try b.branch(try b.cmp(.cmp_ult, off, try b.constU64(0x800)), invalid, valid);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try self.pushVec(output, try self.emitResultErr(.{ .kind = .scalar, .ty = typeck.TY_U16, .val = decoded.scalar }, result));
    try b.jump(advance);
    b.switchToBlock(valid);
    try b.sealBlock(valid);
    try self.pushVec(output, try self.emitResultOk(.{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = decoded.scalar }, result));
    try b.jump(advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    try b.writeVar(pos, b.current_block, decoded.next);
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return self.vecIntoIter(output, result);
}

pub fn associatedCall(self: *FnLowerer, site: *const CallSite, path_turbofish: ?[2]u32) anyerror!?Val {
    const args = site.args;
    const segs = site.segs;
    const alias_ty = site.alias_ty;
    const scoped_owner = site.scoped_owner;
    const hint_ty = site.hint_ty;
    const last_str = site.last_str;
    const call_node = site.call_node;
    const owner_str = if (site.builtin_alias) |b| @tagName(b) else self.tokSlice(segs.toks[segs.len - 2]);
    const owner_sym = try self.ws.interner.intern(self.gpa, owner_str);
    const meth_sym = try self.ws.interner.intern(self.gpa, last_str);
    if (owner_sym != .empty) {
        const owner_ty = if (alias_ty != typeck.TY_ERROR) alias_ty else if (scoped_owner == null and std.mem.eql(u8, owner_str, "str")) typeck.TY_STR else try @import("../traits/mono.zig").projectedOwner(self, segs, owner_sym);
        const call = PathCall{ .len = args.len, .first_node = if (args.len == 0) null else args[0] };
        const resolved_method = try self.pathMethod(segs, owner_ty, owner_sym, meth_sym, call, .call);
        const method = resolved_method orelse try localBuiltinMethod(self, segs, owner_ty, owner_sym, meth_sym) orelse
            try @import("../traits/selection.zig").associatedFunction(self, owner_ty, meth_sym, call);
        if (args.len == 1 and site.op == .from) from_call: {
            const trait = self.ws.interner.lookup("From") orelse break :from_call;
            const qualified = owner_sym == trait and (scoped_owner == null or self.res.items.items(.kind)[scoped_owner.?] == .trait_def);
            if (!qualified and method != null and self.res.items.items(.trait_name)[method.?.item] != trait) break :from_call;
            const target = if (qualified) hint_ty else if (owner_ty == typeck.TY_ERROR and method != null) method.?.ty else owner_ty;
            if (inferredBoxOwner(self, site, owner_str)) return null;
            if (target == typeck.TY_ERROR) break :from_call;
            const owner_item = receiverItem(self.tctx, target);
            const symbol = if (owner_ty == typeck.TY_ERROR and !qualified) owner_sym else self.concreteOwner(target, owner_sym);
            const candidates = @import("construct.zig").fromCandidates(self, target, symbol, trait, meth_sym);
            if (candidates.len == 0) break :from_call;
            const infer_target = !qualified and owner_item != NONE and
                segs.toks[segs.len - 1] == segs.toks[segs.len - 2] + 2 and
                self.instantiatedOwner(owner_item, target) == null and
                (try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[owner_item], self.res.items.items(.ast_node)[owner_item])).len != 0;
            if (!qualified and !infer_target and self.tctx.types.items(.tag)[target] != .prim and candidates.len == 1 and method != null) {
                const id = candidates[0].item;
                if ((try typeck.extractImplGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[id], self.res.items.items(.impl_node)[id])).len == 0) {
                    // A singleton From<S> still constrains S. Check without emitting
                    // the operand so another constructor can consume it exactly once.
                    const sig = self.tctx.fn_sigs.get(id) orelse return null;
                    if (sig.param_len != 1) return null;
                    const expected = self.tctx.fnSigParams(sig)[0].ty;
                    const ctx: FnLowerer.InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
                    var bindings: std.ArrayListUnmanaged(FnLowerer.InferredBinding) = .empty;
                    defer bindings.deinit(self.gpa);
                    const actual = try self.inferAstExprType(self.file_id, args[0], &ctx, &bindings);
                    if (!FnLowerer.typeHasUnknown(self.tctx, actual) and !FnLowerer.typeHasParam(self.tctx, actual) and
                        !@import("construct.zig").acceptsFrom(self.tctx, expected, actual, false)) return null;
                    break :from_call;
                }
            }
            const hinted = if (infer_target) self.instantiatedOwner(owner_item, hint_ty) else null;
            const source = try lowerOwnedArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
            return try self.callFromImpl(symbol, hinted orelse target, source, if (infer_target and hinted == null) owner_item else null) orelse return unknownFunction(self, call_node, segs);
        }
        if (method) |selected| return try self.emitGenericItemCall(selected.item, selected.ty, null, args, path_turbofish, hint_ty);
    }
    return null;
}

fn inferredBoxOwner(self: *FnLowerer, site: *const CallSite, owner: []const u8) bool {
    const segs = site.segs;
    const ty = site.hint_ty;
    return site.alias_ty == typeck.TY_ERROR and site.scoped_owner == null and
        segs.toks[segs.len - 2] + 2 == segs.toks[segs.len - 1] and
        ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .box_ty and
        std.mem.eql(u8, owner, if (self.tctx.types.items(.b)[ty] == 0) "Box" else "Arc");
}
