const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const max_params = root.max_params;
const Val = root.Val;
const resolveFnSpec = root.resolveFnSpec;

const FnLowerer = root.FnLowerer;
const PathMethod = FnLowerer.PathMethod;
const PathSegs = FnLowerer.PathSegs;
const genericIndex = @import("infer_generic.zig").genericIndex;
const inferCallType = @import("infer_generic.zig").inferCallType;

pub fn inferredStructType(self: *FnLowerer, declared: TypeId, params: typeck.GenericParamList, key: typeck.GenericTypeKey) !TypeId {
    var subst = typeck.TypeSubst{ .self_owner_sym = self.res.items.items(.name)[key.item_id] };
    for (0..params.len) |i| {
        if (params.is_const[i] or key.type_args[i] == typeck.TY_ERROR) return declared;
        subst.add(params.syms[i], key.type_args[i]);
    }
    return try typeck.instantiateGenericType(self.gpa, self.ws, self.res, self.tctx, key, subst);
}

pub fn constructTupleStruct(self: *FnLowerer, declared: TypeId, args: anytype) anyerror!Val {
    const sid = self.tctx.types.items(.a)[declared];
    if (self.tctx.structs.items(.field_len)[sid] != args.len) return error.UnsupportedConstruct;
    var sty = declared;
    var values: ?[]Val = null;
    defer if (values) |buffer| self.gpa.free(buffer);
    const item = self.tctx.structs.items(.item_id)[sid];
    if (self.tctx.item_to_type.get(item) == declared and self.res.items.items(.kind)[item] == .struct_def) {
        const params = try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item], self.res.items.items(.ast_node)[item]);
        var key = typeck.GenericTypeKey{ .item_id = item };
        if (params.len != 0 and params.len <= key.type_args.len) {
            // Infer through reference fields before choosing the layout and
            // method substitutions. Evaluate each initializer only once.
            if (@TypeOf(args[0]) != Val) values = try self.gpa.alloc(Val, args.len);
            for (args, 0..) |arg, idx| {
                const field = self.tctx.lookupStructFieldByIndex(declared, @intCast(idx)) orelse return error.UnsupportedConstruct;
                const value = if (@TypeOf(arg) == Val) arg else try lowerOwnedArgument(self, arg, field.ty) orelse return self.poisonVal();
                if (values) |buffer| buffer[idx] = value;
                inferCallType(self.tctx, params, &key.type_args, field.ty, value.ty, false);
            }
            sty = try self.inferredStructType(declared, params, key);
        }
    }
    const layout = self.tctx.layoutOf(sty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
    for (args, 0..) |arg, idx| {
        const field = self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse return error.UnsupportedConstruct;
        const value = if (@TypeOf(arg) == Val) arg else if (values) |buffer| buffer[idx] else try lowerOwnedArgument(self, arg, field.ty) orelse return self.poisonVal();
        try self.emitStoreTyped(slot, field.offset, field.ty, value);
    }
    return .{ .kind = .agg_ptr, .ty = sty, .val = slot };
}

pub fn lowerOwnedArgument(self: *FnLowerer, node: NodeIndex, hint: TypeId) anyerror!?Val {
    return lowerOperand(self, node, hint, .owned);
}

pub fn lowerArgument(self: *FnLowerer, node: NodeIndex, hint: TypeId) anyerror!?Val {
    return lowerOperand(self, node, hint, .borrowed);
}

const Operand = enum { borrowed, owned, parameter, inferred, virtual };

/// Generic inference records a move even during error recovery. Virtual calls
/// evaluate the entire argument list before emitAbiCall checks for poison.
pub fn lowerOperand(self: *FnLowerer, node: NodeIndex, hint: TypeId, comptime mode: Operand) anyerror!(if (mode == .virtual) Val else ?Val) {
    const value = try self.lowerExprWithHint(node, hint);
    if (mode == .virtual) return value;
    const poisoned = self.recovering and value.ty == typeck.TY_ERROR;
    if (poisoned and mode != .inferred) return null;
    const transfer = switch (mode) {
        .owned => true,
        .borrowed, .virtual => false,
        .parameter, .inferred => @import("../traits/ownership.zig").movesByValue(self.tctx, hint),
    };
    if (transfer) try self.consumeLocal(node, .move);
    return if (poisoned and mode == .inferred) null else value;
}

pub fn unknownFunction(self: *FnLowerer, node: NodeIndex, segs: PathSegs) error{UnknownFunction} {
    if (segs.len == 0) {
        self.noteError("UnknownFunction", "", node, "missing callee");
        return error.UnknownFunction;
    }
    const first_tok = segs.toks[0];
    const last_tok = segs.toks[segs.len - 1];
    const starts = self.lexed().tokens.items(.start);
    const first = starts[first_tok];
    const last = self.tokSlice(last_tok);
    const end = starts[last_tok] + last.len;
    const symbol = if (first < end and end <= self.src().len) self.src()[first..end] else last;
    self.noteError("UnknownFunction", symbol, node, "unknown call");
    return error.UnknownFunction;
}

pub fn reverseType(self: *FnLowerer, inner: TypeId) !TypeId {
    var key = typeck.GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 10;
    key.type_args[0] = inner;
    if (self.tctx.lookupGeneric(key)) |ty| return ty;
    var buf: [48]u8 = undefined;
    const name = try self.ws.interner.intern(self.gpa, try std.fmt.bufPrint(&buf, "$cmp::Reverse${d}", .{inner}));
    const field = try self.ws.interner.intern(self.gpa, "0");
    const ty = if (self.tctx.isInt(inner))
        try self.tctx.createAnonStruct(self.gpa, name, &.{ try self.ws.interner.intern(self.gpa, "sort"), field }, &.{ inner, inner })
    else
        try self.tctx.createAnonStruct(self.gpa, name, &.{field}, &.{inner});
    self.tctx.structs.items(.is_tuple)[self.tctx.types.items(.a)[ty]] = true;
    try self.tctx.generic_type_cache.put(self.gpa, key, ty);
    return ty;
}

pub fn isConversion(owner: []const u8, name: []const u8) bool {
    return (std.mem.eql(u8, owner, "From") and std.mem.eql(u8, name, "from")) or
        (std.mem.eql(u8, owner, "Into") and std.mem.eql(u8, name, "into"));
}

pub fn convertArray(self: *FnLowerer, node: NodeIndex, target: TypeId, array: TypeId) anyerror!Val {
    const elem = self.tctx.types.items(.a)[array];
    const input_hint = try self.tctx.internVec(self.gpa, elem);
    const source = try lowerArgument(self, node, input_hint) orelse return self.poisonVal();
    const owned = self.tctx.types.items(.tag)[source.ty] == .vec_ty;
    if (owned and target != array) return error.UnsupportedConstruct;
    if (!owned and source.kind != .slice and self.tctx.types.items(.tag)[self.tctx.derefAll(source.ty)] != .array)
        return error.UnsupportedConstruct;
    if (self.tctx.types.items(.tag)[target] == .ref_mut and self.tctx.types.items(.tag)[source.ty] != .ref_mut)
        return error.UnsupportedConstruct;
    const seq = try self.coerceToByteSlice(source);
    if ((self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct) != elem)
        return error.UnsupportedConstruct;
    const n = self.tctx.types.items(.b)[array];
    const result = try self.tctx.internResult(self.gpa, target, if (owned) source.ty else typeck.TY_VOID);
    const layout = self.tctx.layoutOf(result);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const failed = try self.b.cmp(.cmp_ne, seq.len, try self.b.constU64(n));
    try self.b.store64(slot, failed, 0);
    const copy = try self.b.createBlock();
    const reject = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(failed, reject, copy);
    self.b.switchToBlock(reject);
    try self.b.sealBlock(reject);
    // A rejected Vec retains its allocation and every element.
    if (owned) try self.emitStoreTyped(slot, 8, source.ty, source);
    try self.b.jump(done);
    self.b.switchToBlock(copy);
    try self.b.sealBlock(copy);
    if (target != array) {
        try self.b.store64(slot, seq.val, 8);
    } else if (n != 0) {
        const payload = try self.b.gep(slot, try self.b.constU64(8), 1);
        try self.emitCopyBytes(payload, seq.val, self.tctx.layoutOf(array).size);
    }
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result, .val = slot };
}

pub fn cowFrom(self: *FnLowerer, source: Val, hint_ty: TypeId) anyerror!Val {
    const move = switch (self.tctx.types.items(.tag)[source.ty]) {
        .string_ty, .vec_ty => true,
        else => false,
    };
    return self.makeCow(source, move, hint_ty);
}

pub fn convertInto(self: *FnLowerer, recv: Val, hint_ty: TypeId) anyerror!Val {
    if (hint_ty == typeck.TY_ERROR or hint_ty >= self.tctx.types.len) return recv;
    const htag = self.tctx.types.items(.tag)[hint_ty];
    const owner = if (htag == .box_ty) self.ws.interner.lookup(if (self.tctx.types.items(.b)[hint_ty] == 0) "Box" else "Arc") orelse .empty else self.concreteOwner(hint_ty, .empty);
    if (owner != .empty or hint_ty == recv.ty) {
        if (try self.callFromImpl(owner, hint_ty, recv, null)) |converted| return converted;
    }
    if (hint_ty == recv.ty) return recv;
    if (self.tctx.types.items(.tag)[hint_ty] == .cow_ty) return self.cowFrom(recv, hint_ty);
    const deref_ty = self.tctx.derefAll(recv.ty);
    if (htag == .box_ty and self.tctx.isFatSlice(hint_ty))
        return self.boxSlice(recv, if (self.tctx.types.items(.b)[hint_ty] == 0) "Box" else "Arc", self.tctx.derefType(hint_ty));
    if (self.isBoxedError(hint_ty)) return self.boxErrorMessage(hint_ty, recv);
    if (htag == .prim and self.tctx.isInt(hint_ty) and self.tctx.isInt(deref_ty)) {
        const sv = try self.toScalar(recv);
        return .{ .kind = .scalar, .ty = hint_ty, .val = sv };
    }
    if (htag == .option_ty) {
        const inner_ty = self.tctx.types.items(.a)[hint_ty];
        if (inner_ty == recv.ty) return self.emitOptionSome(recv, hint_ty);
    }
    const recv_is_str = deref_ty == typeck.TY_STR;
    const recv_is_bytes = self.tctx.sliceElemType(recv.ty) == typeck.TY_U8;
    if (htag == .string_ty and (recv_is_str or self.tctx.types.items(.tag)[deref_ty] == .string_ty)) {
        return self.copyBuffer(hint_ty, try self.loadThroughRefs(recv));
    }
    if (htag == .vec_ty and self.tctx.types.items(.a)[hint_ty] == typeck.TY_U8 and
        (recv_is_str or recv_is_bytes))
    {
        return self.copyBuffer(hint_ty, recv);
    }
    // A scalar reference must become an aggregate address before the sret copy.
    if (deref_ty == hint_ty and self.tctx.isAggregate(hint_ty)) {
        if (recv.kind == .scalar) return self.loadThroughRefs(recv);
        if (recv.kind == .agg_ptr) {
            var aggregate = recv;
            aggregate.ty = hint_ty;
            return aggregate;
        }
    }
    return recv;
}

pub fn fromCandidates(self: *FnLowerer, ty: TypeId, symbol: SymId, trait: SymId, name: SymId) []const @import("../../trait_index.zig").FlatMethodEntry {
    const selection = @import("../traits/selection.zig");
    const owner = FnLowerer.receiverItem(self.tctx, ty);
    if (self.tctx.isIoError(ty)) {
        const io = self.ws.interner.lookup(resolve.io_error_owner) orelse return &.{};
        return selection.overloads(self.res, .builtin, trait, io.index(), name);
    }
    if (owner != NONE) {
        const entries = selection.overloads(self.res, .nominal, trait, self.res.nominalOwner(owner), name);
        if (entries.len != 0) return entries;
    }
    // Synthetic std owners have no declaration in the source crate. The
    // fully substituted impl head is checked before any candidate can win.
    return selection.overloads(self.res, .symbol, trait, symbol.index(), name);
}

fn vectorField(self: *FnLowerer, ty: TypeId, name: []const u8) !typeck.FieldLoc {
    const sym = self.ws.interner.lookup(name) orelse return error.UnsupportedConstruct;
    return self.tctx.lookupStructField(ty, sym) orelse error.UnsupportedConstruct;
}

pub fn acceptsFrom(tc: *const typeck.TypeContext, expected: TypeId, actual: TypeId, has_candidate: bool) bool {
    if (expected == actual) return true;
    if (tc.types.items(.tag)[expected] == .ref_imm and tc.types.items(.tag)[actual] == .ref_mut and tc.derefType(expected) == tc.derefType(actual)) return true;
    if (has_candidate) return false;
    return (tc.derefAll(expected) == typeck.TY_STR and tc.derefAll(actual) == typeck.TY_STR) or
        (tc.isInt(expected) and tc.isInt(actual));
}

pub fn callFromImpl(self: *FnLowerer, target_sym: SymId, target_ty: TypeId, recv: Val, infer_item: ?ItemId) anyerror!?Val {
    // A local From impl for a nominal source cannot shadow primitive conversions.
    if (infer_item == null and (self.tctx.isInt(target_ty) or self.tctx.isFloat(target_ty)) and
        self.tctx.types.items(.tag)[recv.ty] == .prim)
        return try self.convertPrimitive(recv, target_ty);
    var best: ?PathMethod = null;
    var source_args: [4]TypeId = @splat(typeck.TY_ERROR);
    var exact = false;
    var source_consts: [4]u64 = @splat(0);
    const trait = self.ws.interner.lookup("From") orelse return null;
    const name = self.ws.interner.lookup("from") orelse return null;
    const candidates = fromCandidates(self, target_ty, target_sym, trait, name);

    for (candidates) |conversion| {
        const from_item = conversion.item;
        // Resolve the impl head before substituting Self. Both io::Error and
        // the caller's Error may implement From for the same source.
        const fi = self.res.items.items(.file_id)[from_item];
        const sig = self.tctx.fn_sigs.get(from_item) orelse continue;
        if (sig.param_len != 1) continue;
        const implementation = self.res.items.items(.impl_node)[from_item];
        const generics = try typeck.extractImplGenericParams(self.gpa, self.ws, fi, implementation);
        var inferred: [4]TypeId = @splat(typeck.TY_ERROR);
        var bindings = typeck.TypeSubst{};
        var constants: [4]u64 = @splat(0);
        var present: [4]bool = @splat(false);
        var source_ty = recv.ty;
        const ast = &self.ws.files.items(.ast)[fi];
        bindings.setItemScope(self.res, from_item);
        if (generics.len != 0) {
            // Impl parameters may differ in name and order from the target's.
            // Infer them before resolving Self, then validate the full signature.
            if (infer_item == null)
                inferCallType(self.tctx, generics, &inferred, sig.owner_type_id, target_ty, false);
            const formal = self.tctx.fnSigParams(sig)[0].ty;
            const tags = self.tctx.types.items(.tag);
            if (tags[recv.ty] == .array) {
                const info = ast.fnInfo(self.res.items.items(.ast_node)[from_item]);
                const param = ast.nodes.get(ast.nodes.items(.rhs)[info.params[0]]);
                if (param.tag == .ty_array and param.rhs != root.parser.null_node) {
                    const length = ast.nodes.get(param.rhs);
                    if (length.tag == .expr_path and length.rhs == length.lhs + 1) {
                        const text = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], length.lhs);
                        @import("generic_call.zig").bindArrayLength(self, generics, text, self.tctx.types.items(.b)[recv.ty], &constants, &present);
                    }
                    if (tags[formal] == .array)
                        inferCallType(self.tctx, generics, &inferred, self.tctx.types.items(.a)[formal], self.tctx.types.items(.a)[recv.ty], false);
                }
            }
            // Match the compact vector as alloc::Vec<T> with the allocator default from its declaration.
            if (tags[recv.ty] == .vec_ty and self.tctx.types.items(.b)[recv.ty] == 0 and tags[formal] == .struct_ty) {
                const item = FnLowerer.receiverItem(self.tctx, formal);
                if (item == NONE) continue;
                const row = self.res.items.get(item);
                const crate = self.ws.files.items(.crate_id)[row.file_id];
                if (!std.mem.eql(u8, self.ws.interner.get(row.name), "Vec") or
                    !std.mem.eql(u8, self.ws.interner.get(self.ws.crates.items(.name)[crate]), "alloc")) continue;
                const params = try typeck.extractItemGenericParams(self.gpa, self.ws, row.file_id, row.ast_node);
                if (params.len != 2) continue;
                var sub = typeck.TypeSubst{};
                sub.setItemScope(self.res, item);
                var key = typeck.GenericTypeKey{ .item_id = item };
                for (params.defaults[0..params.len], 0..) |def, i| {
                    const arg = if (i == 0) self.tctx.types.items(.a)[recv.ty] else if (def) |s| try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, row.file_id, s.start, s.end, &sub) else break;
                    sub.add(params.syms[i], arg);
                    key.setTypeArg(i, arg);
                }
                if (sub.len != params.len) continue;
                source_ty = try typeck.instantiateGenericType(self.gpa, self.ws, self.res, self.tctx, key, sub);
            }
            try self.inferSourceType(generics, &inferred, formal, source_ty, false);
            var ci: usize = 0;
            for (generics.syms[0..generics.len], 0..) |sym, i| {
                if (generics.is_const[i]) {
                    if (ci >= present.len or !present[ci]) break;
                    bindings.addConst(sym, constants[ci]);
                    ci += 1;
                    continue;
                }
                const slot = genericIndex(generics, sym) orelse break;
                if (inferred[slot] == typeck.TY_ERROR) break;
                bindings.add(sym, inferred[slot]);
            }
            if (bindings.len + ci != generics.len) continue;
        }
        const declared = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, ast.implInfo(implementation).self_ty, &bindings);
        // An omitted argument list constrains the declaration, leaving
        // the source parameter to select the concrete specialization.
        if (infer_item) |item| {
            if (self.instantiatedOwner(item, declared) == null) continue;
        } else if (declared != target_ty) continue;
        const fspec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, from_item, declared, inferred, constants, true);
        if (fspec.param_len != 1) continue;
        const pty = fspec.params[0].ty;
        const same = pty == source_ty;
        if (exact and same) return error.UnknownFunction;
        if (exact) continue;
        if (!same and !acceptsFrom(self.tctx, pty, recv.ty, best != null)) continue;
        source_args = inferred;
        source_consts = constants;
        best = .{ .item = from_item, .ty = declared };
        exact = same;
        if (exact and infer_item == null) break;
    }
    // From<T> for T is reflexive even without a loaded core blanket impl.
    if (best == null and infer_item == null and target_ty != typeck.TY_ERROR and recv.ty == target_ty) return recv;
    if (best) |method| {
        const callee_id = try root.ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, method.item, method.ty, source_args, source_consts);
        const param = self.out.fn_specs.items[callee_id].params[0].ty;
        const eval_recv = if (self.tctx.types.items(.tag)[recv.ty] == .vec_ty and self.tctx.types.items(.tag)[param] == .struct_ty) blk: {
            // Move (ptr, len, cap) into the selected Rust layout. Check all
            // three words before emitting stores into an unfamiliar sysroot.
            const buf = try vectorField(self, param, "buf");
            const inner = try vectorField(self, buf.ty, "inner");
            const ptr = try vectorField(self, inner.ty, "ptr");
            const cap = try vectorField(self, inner.ty, "cap");
            const len = try vectorField(self, param, "len");
            if (self.tctx.layoutOf(param).size != 24 or buf.offset != 0 or inner.offset != 0 or ptr.offset != 0 or cap.offset != 8 or len.offset != 16) return error.UnsupportedConstruct;
            const slot = try self.emitEntryAlloca(24, 8);
            for ([_]u32{ 0, 16, 8 }, 0..) |offset, i| try self.b.store64(slot, try self.b.load64(recv.val, offset), @intCast(i * 8));
            break :blk Val{ .kind = .agg_ptr, .ty = param, .val = slot };
        } else if (self.tctx.isInt(param) and self.tctx.isInt(recv.ty))
            Val{ .kind = .scalar, .ty = param, .val = try self.toScalar(recv) }
        else
            recv;
        return try self.emitPreEvaluatedCall(callee_id, null, &.{eval_recv});
    }
    return null;
}

pub fn lowerVariantCall(self: *FnLowerer, ty: TypeId, loc: typeck.EnumVariantLoc, args: []const NodeIndex) anyerror!Val {
    var values: [max_params]Val = undefined;
    if (args.len != loc.payload_tys.len or args.len > values.len) return error.UnsupportedConstruct;
    for (args, loc.payload_tys, 0..) |arg, pt, i| values[i] = try lowerOwnedArgument(self, arg, pt) orelse return self.poisonVal();
    return self.emitEnumVariant(ty, loc, values[0..args.len]);
}

pub fn moduleScope(self: *FnLowerer, tokens: []const u32) Allocator.Error!?resolve.ScopeId {
    var cur_scope: ?resolve.ScopeId = null;
    const first_str = self.tokSlice(tokens[0]);
    var start_idx: usize = 0;
    const tags = self.lexed().tokens.items(.tag);
    if (tags[tokens[0]] == .kw_self or tags[tokens[0]] == .kw_super) {
        // Inline modules share a file, so start at the declaring module.
        var current = self.scope;
        if (tags[tokens[0]] == .kw_self) start_idx = 1;
        while (start_idx < tokens.len and tags[tokens[start_idx]] == .kw_super) : (start_idx += 1) {
            current = self.res.scope_parent.get(current) orelse return null;
        }
        cur_scope = current;
    } else if (tags[tokens[0]] == .kw_crate) {
        const cid = self.ws.files.items(.crate_id)[self.file_id];
        const root_fi = self.ws.crates.items(.root_file)[cid];
        if (root_fi != workspace.NONE and root_fi < self.res.file_scopes.items.len) {
            cur_scope = self.res.file_scopes.items[root_fi];
        }
        start_idx = 1;
    } else {
        const first_sym = try self.ws.interner.intern(self.gpa, first_str);
        cur_scope = self.res.moduleSegment(self.ws, self.file_id, self.scope, first_sym, true, self.lookupBlockUse(first_sym)) orelse return null;
        start_idx = 1;
    }
    var si = start_idx;
    while (si < tokens.len) : (si += 1) {
        const sc = cur_scope orelse return null;
        const s_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(tokens[si]));
        cur_scope = self.res.moduleSegment(self.ws, self.file_id, sc, s_sym, false, null) orelse return null;
    }
    return cur_scope;
}

pub fn resolveFreeFnItem(self: *FnLowerer, segs: PathSegs) !?ItemId {
    if (try scopedFunction(self, segs)) |item| return item;
    if (segs.len != 1 or segs.start != segs.toks[0]) return null;
    return self.res.lookupFn(try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0])));
}

pub fn scopedFunction(self: *FnLowerer, segs: PathSegs) !?ItemId {
    // A leading :: survives in start but not in toks. Preserve external
    // crate paths and resolve legacy absolute functions from the crate
    // root before a same-named local or sibling function can shadow them.
    if (segs.len != 0 and self.lexed().tokens.items(.tag)[segs.start] == .colon_colon) {
        const cid = self.ws.files.items(.crate_id)[self.file_id];
        const root_file = self.ws.crates.items(.root_file)[cid];
        const first = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
        if (root_file < self.res.file_scopes.items.len and
            (segs.len == 1 or self.res.externalScope(self.ws, self.file_id, first) == null))
        {
            const leaf = segs.toks[segs.len - 1];
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(leaf));
            const scope = self.res.file_scopes.items[root_file];
            const item = self.res.pathItem(self.ws, self.file_id, scope, segs.toks[0], leaf, sym, null) orelse return null;
            return if (self.res.items.items(.kind)[item] == .fn_def) item else null;
        }
    }
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
        if (self.lookupBlockUse(sym)) |id| {
            return if (self.res.items.items(.kind)[id] == .fn_def) id else null;
        }
    }
    // Walk qualified module/crate path if `segs.len >= 2` (e.g. `grep_matcher::interpolate::interpolate`).
    if (segs.len >= 2) {
        if (try self.moduleScope(segs.toks[0 .. segs.len - 1])) |sc| {
            const leaf_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
            if (self.res.lookupInScope(sc, leaf_sym)) |item| {
                if (self.res.items.items(.kind)[item] == .fn_def) return item;
                // A module and a re-exported function may share a name.
                // Recover the value namespace from the declaring imports
                // when the scope's single binding represents the module.
                if (self.res.mod_scopes.contains(item)) {
                    const file = self.res.items.items(.file_id)[item];
                    if (self.res.file_scopes.items[file] == sc) {
                        const tree = &self.ws.files.items(.ast)[file];
                        var aliases: resolve.UseAliases = .empty;
                        defer aliases.deinit(self.gpa);
                        var globs: std.ArrayListUnmanaged(ItemId) = .empty;
                        defer globs.deinit(self.gpa);
                        for (tree.rootItems()) |node| {
                            if (tree.nodes.items(.tag)[node] != .item_use) continue;
                            try resolve.collectBlockUse(self.gpa, self.ws, self.res, file, sc, tree.nodes.items(.lhs)[node], tree.nodes.items(.rhs)[node], &aliases, &globs);
                        }
                        for (aliases.items) |alias| {
                            if (alias.target == .item and alias.name == leaf_sym and self.res.items.items(.kind)[alias.target.item] == .fn_def) return alias.target.item;
                        }
                    }
                    return null;
                }
            }
        }
        return null;
    }

    // Lookup in current module scope FIRST (crucial when sibling mods like `mod arm` and `mod x86`
    // define same-named helpers `gate`, `reject`, etc.), then file scope, then global `fn_map`.
    const leaf_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
    if (self.scope != 0) {
        if (self.res.lookupInScope(self.scope, leaf_sym)) |item| {
            if (self.res.items.items(.kind)[item] == .fn_def) return item;
        }
    }
    if (self.file_id < self.res.file_scopes.items.len) {
        const fscope = self.res.file_scopes.items[self.file_id];
        if (self.res.lookupInScope(fscope, leaf_sym)) |item| {
            if (self.res.items.items(.kind)[item] == .fn_def) return item;
        }
    }
    return null;
}
