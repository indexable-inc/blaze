const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const NONE = root.NONE;
const Val = root.Val;
const ensureMonoFn = root.ensureMonoFn;
const ensureClosureFn = root.ensureClosureFn;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const isBorrowedPathConstructor = FnLowerer.isBorrowedPathConstructor;
const primitiveFromName = root.primitiveFromName;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const isConversion = @import("construct.zig").isConversion;
const inferCallType = @import("infer_generic.zig").inferCallType;

// Allocate a join only if an explicit return bypasses the closure tail.
pub const InlineExit = struct {
    body: NodeIndex,
    ty: TypeId,
    join: ?BlockId = null,
    slot: ValueId = undefined,
};

pub fn finishInlineReturn(self: *FnLowerer, exit: *InlineExit, value: Val) anyerror!void {
    if (exit.join == null) {
        if (exit.ty == typeck.TY_ERROR) exit.ty = value.ty;
        exit.join = try self.b.createBlock();
        if (exit.ty != typeck.TY_VOID) {
            const layout = self.tctx.layoutOf(exit.ty);
            exit.slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        }
    }
    if (exit.ty != typeck.TY_VOID and value.kind == .agg_ptr) try self.refineAggregate(exit.slot, &exit.ty, value.ty);
    if (exit.ty != typeck.TY_VOID)
        try self.emitStoreTyped(exit.slot, 0, exit.ty, try self.coercePair(value, exit.ty));
    try self.b.jump(exit.join.?);
}

pub fn lowerInlineBody(self: *FnLowerer, body: NodeIndex, hint: TypeId) anyerror!Val {
    var exit = InlineExit{ .body = body, .ty = hint };
    const outer = self.inline_exit;
    self.inline_exit = &exit;
    defer self.inline_exit = outer;
    const tail = try self.lowerExprWithHint(body, hint);
    try self.consumeLocal(body, .move);
    const join = exit.join orelse return tail;
    if (!self.isTerminated()) try self.finishInlineReturn(&exit, tail);
    self.b.switchToBlock(join);
    try self.b.sealBlock(join);
    if (exit.ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    return self.emitLoadTyped(exit.slot, 0, exit.ty);
}

pub fn associatedCallback(self: *FnLowerer, node: NodeIndex, arg: Val) anyerror!?Val {
    const nodes = self.ast().nodes;
    if (nodes.items(.tag)[node] != .expr_path) return null;
    const path = self.collectPathSegments(nodes.items(.lhs)[node], nodes.items(.rhs)[node]);
    if (path.len < 2) return null;
    const owner = if (self.importedOwner(path)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(path.toks[path.len - 2]);
    const name = self.tokSlice(path.toks[path.len - 1]);
    const eq = std.mem.eql;
    const tc = self.tctx;
    if (try self.scopedOwner(path) != null) return null;
    const base = tc.derefAll(arg.ty);
    if (tc.builtinOwner(base)) |builtin| {
        if (eq(u8, owner, builtin)) {
            if (self.ws.interner.lookup(name)) |symbol| {
                if (self.res.lookupMethod(self.concreteOwner(base, .empty), symbol)) |method| {
                    if (self.ws.library_file == self.res.items.items(.file_id)[method] and self.takesReceiver(method))
                        return try self.emitGenericItemCall(method, base, arg, &.{}, null, typeck.TY_ERROR);
                }
            }
        }
    }
    if (eq(u8, owner, "PathBuf") and eq(u8, name, "as_path") and tc.derefAll(arg.ty) == try self.pathBufType())
        return try self.borrowedPath(arg);
    if (root.primitiveFromName(owner)) |ty| {
        if (tc.isInt(ty) and (eq(u8, name, "to_le_bytes") or eq(u8, name, "to_be_bytes") or eq(u8, name, "to_ne_bytes"))) {
            const value = try self.loadThroughRefs(arg);
            if (value.ty != ty) return null;
            return self.integerMethod(value, name, &.{});
        }
    }
    if (!eq(u8, name, "as_ref") and !eq(u8, name, "as_str") and !eq(u8, name, "as_slice") and
        !eq(u8, name, "to_owned")) return null;
    // Stop at the owner to preserve the pointer and metadata of fat boxes.
    var value = arg;
    while (value.kind == .scalar and value.ty < tc.types.len) {
        const tag = tc.types.items(.tag)[value.ty];
        if (tag != .ref_imm and tag != .ref_mut) break;
        value = try self.emitLoadTyped(value.val, 0, tc.derefType(value.ty));
    }
    if (value.ty >= tc.types.len) return null;
    const tag = tc.types.items(.tag)[value.ty];
    if (tag == .box_ty and eq(u8, name, "as_ref") and (eq(u8, owner, "Box") or eq(u8, owner, "Arc") or eq(u8, owner, "Rc"))) {
        value.ty = try tc.internRef(self.gpa, tc.derefType(value.ty), false);
        return value;
    }
    if (tag == .string_ty and eq(u8, owner, "String") and eq(u8, name, "as_str")) {
        var bytes = try self.coerceToByteSlice(value);
        bytes.ty = try tc.internRef(self.gpa, typeck.TY_STR, false);
        return bytes;
    }
    if (tag == .vec_ty or tag == .option_ty) {
        const ty = try self.resolveTypeSpan(path.start, path.toks[path.len - 1] - 1);
        if (tc.types.items(.tag)[ty] != tag) return null;
        if (tag == .vec_ty and !self.isDeque(ty) and eq(u8, name, "as_slice")) {
            var view = try self.coerceToByteSlice(value);
            view.ty = try tc.internRef(self.gpa, try tc.internSlice(self.gpa, tc.types.items(.a)[value.ty]), false);
            return view;
        }
    }
    if (tc.derefAll(value.ty) == typeck.TY_STR and eq(u8, owner, "str") and eq(u8, name, "to_owned"))
        return try self.copyBuffer(try tc.internString(self.gpa), value);
    if (tag == .option_ty) {
        if (eq(u8, name, "as_ref")) {
            const ref = try tc.internRef(self.gpa, tc.types.items(.a)[value.ty], false);
            const opt = try self.emitOptionNone(try tc.internOption(self.gpa, ref));
            try self.b.store64(opt.val, try self.b.load64(value.val, 0), 0);
            try self.b.store64(opt.val, try self.b.gep(value.val, try self.b.constU64(8), 1), 8);
            return opt;
        }
    }
    return null;
}

/// Evaluates a 0-argument inline callable (closure `|| expr` or 0-arg local closure/fn).
pub fn invokeInlineCallableZero(self: *FnLowerer, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const a = self.ast();
    const tag = a.nodes.items(.tag)[fn_node];
    if (tag == .expr_closure) {
        const cinfo = a.closureInfo(fn_node);
        return self.lowerInlineBody(cinfo.body, hint_ty);
    }
    if (tag == .expr_path) {
        const segs = self.collectPathSegments(a.nodes.items(.lhs)[fn_node], a.nodes.items(.rhs)[fn_node]);
        if (segs.len >= 2 and (try self.scopedOwner(segs)) == null) {
            const owner = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
            const method = self.tokSlice(segs.toks[segs.len - 1]);
            if (std.mem.eql(u8, method, "new")) {
                if (std.mem.eql(u8, owner, "String"))
                    return self.newBuffer(try self.tctx.internString(self.gpa));
                if (std.mem.eql(u8, owner, "PathBuf"))
                    return self.newBuffer(try self.pathBufType());
                const ty = if (hint_ty == typeck.TY_ERROR) typeck.TY_ERROR else try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1);
                const family = self.tctx.types.items(.tag)[ty];
                if (family == self.tctx.types.items(.tag)[hint_ty] and
                    ((family == .vec_ty and self.isDeque(ty) == self.isDeque(hint_ty)) or family == .map_ty or family == .set_ty))
                    return self.emitDefaultValue(hint_ty);
            }
            if (std.mem.eql(u8, owner, "Default") and std.mem.eql(u8, method, "default") and hint_ty != typeck.TY_ERROR)
                return self.emitDefaultValue(hint_ty);
        }
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
            if (self.lookupLocal(sym)) |loc| {
                const deref_ty = self.tctx.derefAll(loc.ty);
                if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                    const cid = self.tctx.types.items(.a)[deref_ty];
                    const env_v = try self.readLocal(loc);
                    if (self.out.closures.items[cid].parse_target != null) return error.UnsupportedConstruct;
                    const ret_ty = try self.inferClosureRetType(cid, &.{}, hint_ty);
                    const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, &.{}, ret_ty, .environment);
                    return self.emitPreEvaluatedCall(callee_id, env_v, &.{});
                }
            }
        }
        if (try self.associatedPathMethod(segs)) |method| {
            const item = receiverItem(self.tctx, method.ty);
            const ty = if (item != NONE and item == receiverItem(self.tctx, hint_ty)) hint_ty else method.ty;
            return self.emitGenericItemCall(method.item, ty, null, &.{}, null, hint_ty);
        }
        if (try self.resolveFreeFnItem(segs)) |item|
            return self.emitGenericItemCall(item, typeck.TY_ERROR, null, &.{}, null, hint_ty);
    }
    return error.UnsupportedConstruct;
}

/// Evaluates an inline callable argument (closure `|x| ...`, named fn `is_valid_cap_letter`,
/// or enum variant constructor `LineMatchKind::Confirmed`) with a single `arg_val`!
pub fn invokeInlineCallable(self: *FnLowerer, fn_node: NodeIndex, arg_val: Val, hint_ty: TypeId) anyerror!Val {
    return self.invokeInlineCallableArgs(fn_node, &.{arg_val}, hint_ty);
}

pub fn bindClosureArgument(self: *FnLowerer, pat: NodeIndex, arg: Val, declared_ty: TypeId) anyerror!void {
    const a = self.ast();
    if (pat != parser.null_node and a.nodes.items(.tag)[pat] == .pat_ident) {
        const flags = a.nodes.items(.rhs)[pat];
        if (flags != parser.null_node and flags & 2 != 0) {
            // `ref x` borrows the parameter itself, including when it is &T.
            const layout = self.tctx.layoutOf(arg.ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 0, arg.ty, arg);
            return self.bindPayloadPattern(pat, slot, 0, arg.ty);
        }
    }
    const first = self.locals.items.len;
    try self.bindPattern(pat, arg, declared_ty);
    try self.trackBindings(first, true, .parameter);
}

pub fn invokeInlineCallableArgs(self: *FnLowerer, fn_node: NodeIndex, values: []const Val, hint_ty: TypeId) anyerror!Val {
    if (values.len == 0 or values.len > 2) return error.UnsupportedConstruct;
    const a = self.ast();
    const tag = a.nodes.items(.tag)[fn_node];
    if (tag == .expr_closure) {
        const cinfo = a.closureInfo(fn_node);
        const saved_locals = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved_locals);
        const cleanup = self.held_locks.items.len;
        defer self.held_locks.shrinkRetainingCapacity(cleanup);
        if (cinfo.param_count != values.len) return error.UnsupportedConstruct;
        for (values, 0..) |arg_val, i| {
            const pat = cinfo.param_pairs[2 * i];
            const pty_node = cinfo.param_pairs[2 * i + 1];
            const decl_ty: TypeId = if (pty_node != parser.null_node)
                try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, pty_node, &self.localSubst())
            else
                arg_val.ty;
            try self.bindClosureArgument(pat, arg_val, decl_ty);
        }
        const result = try self.lowerInlineBody(cinfo.body, hint_ty);
        if (!self.isTerminated()) try self.releaseLocks(cleanup, 0);
        return result;
    }
    const arg_val = values[0];
    if (tag == .expr_path) {
        if (values.len == 1) {
            if (self.parsePathTarget(fn_node, hint_ty)) |target| return self.parseValue(target, arg_val);
        }
        const segs = self.collectPathSegments(a.nodes.items(.lhs)[fn_node], a.nodes.items(.rhs)[fn_node]);
        if (values.len == 1 and self.stdPathMember(segs) == .is_separator) return self.pathSeparator(arg_val);
        if (segs.len >= 2) {
            const owner = self.tokSlice(segs.toks[segs.len - 2]);
            const name = self.tokSlice(segs.toks[segs.len - 1]);
            if (values.len == 2 and std.mem.eql(u8, owner, "Ord") and std.mem.eql(u8, name, "cmp"))
                return self.compareValues(values[0], values[1], false);
            if (values.len == 2 and std.mem.eql(u8, owner, "PartialOrd") and std.mem.eql(u8, name, "partial_cmp"))
                return self.compareValues(values[0], values[1], true);
            if (values.len == 1 and (try self.scopedOwner(segs)) == null) {
                if (std.mem.eql(u8, name, "new") or std.mem.eql(u8, name, "from")) {
                    if (std.mem.eql(u8, owner, "Box") or std.mem.eql(u8, owner, "Arc") or std.mem.eql(u8, owner, "Rc")) {
                        const inner = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .box_ty)
                            self.tctx.types.items(.a)[hint_ty]
                        else
                            typeck.TY_ERROR;
                        if (std.mem.eql(u8, name, "from")) {
                            const src_ty = self.tctx.derefAll(arg_val.ty);
                            const src_tag = self.tctx.types.items(.tag)[src_ty];
                            if (src_ty == typeck.TY_STR or src_tag == .string_ty or src_tag == .vec_ty or src_tag == .array or self.tctx.sliceElemType(arg_val.ty) != null)
                                return self.boxSlice(arg_val, owner, inner);
                        }
                        return self.boxValue(owner, arg_val, hint_ty, inner);
                    }
                    if (std.mem.eql(u8, name, "new") and (std.mem.eql(u8, owner, "Cell") or std.mem.eql(u8, owner, "UnsafeCell")))
                        return self.cellValue(arg_val, try self.tctx.internCell(self.gpa, arg_val.ty, std.mem.eql(u8, owner, "UnsafeCell")));
                }
                if (std.mem.eql(u8, name, "from") and (std.mem.eql(u8, owner, "String") or
                    std.mem.eql(u8, owner, "PathBuf") or std.mem.eql(u8, owner, "OsString")))
                {
                    const target = if (std.mem.eql(u8, owner, "String")) try self.tctx.internString(self.gpa) else try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, owner));
                    if (arg_val.ty == target) return arg_val;
                    return self.copyBuffer(target, arg_val);
                }
            }
            if (values.len == 1 and std.mem.eql(u8, owner, "Result") and std.mem.eql(u8, name, "unwrap") and
                self.tctx.types.items(.tag)[arg_val.ty] == .result_ty)
                return @import("../methods/variants_lookup/mod.zig").unwrapResult(self, arg_val.val, self.tctx.types.items(.a)[arg_val.ty]);
            if (values.len == 1 and (std.mem.eql(u8, owner, "Mutex") or std.mem.eql(u8, owner, "RwLock")) and std.mem.eql(u8, name, "new"))
                return self.newLock(arg_val, try self.tctx.internLock(self.gpa, arg_val.ty, std.mem.eql(u8, owner, "RwLock")));
            if (values.len == 1 and std.mem.eql(u8, owner, "RefCell") and std.mem.eql(u8, name, "new"))
                return self.newLock(arg_val, try self.tctx.internRefCell(self.gpa, arg_val.ty));
            if (values.len == 1 and isBorrowedPathConstructor(owner, name)) return self.borrowedConstructor(owner, arg_val);
            if (values.len == 1 and std.mem.eql(u8, owner, "Cow")) {
                if (std.mem.eql(u8, name, "Borrowed")) return self.makeCow(arg_val, false, hint_ty);
                if (std.mem.eql(u8, name, "Owned")) return self.makeCow(arg_val, true, hint_ty);
            }
            if (values.len == 1 and isConversion(owner, name) and (try self.scopedOwner(segs)) == null)
                return self.convertInto(arg_val, hint_ty);
            if (values.len == 1 and std.mem.eql(u8, owner, "char")) {
                if (std.mem.eql(u8, name, "from") and (arg_val.ty == typeck.TY_U8 or arg_val.ty == typeck.TY_CHAR))
                    return self.convertPrimitive(arg_val, typeck.TY_CHAR);
                const unchecked_char = std.mem.eql(u8, name, "from_u32_unchecked");
                const try_char = std.mem.eql(u8, name, "try_from");
                if (unchecked_char or try_char or std.mem.eql(u8, name, "from_u32"))
                    return self.charFromCodePoint(try self.loadThroughRefs(arg_val), unchecked_char, try_char);
                if (self.tctx.derefAll(arg_val.ty) == typeck.TY_CHAR) {
                    if (try self.charOrByteMethod(arg_val, name, &.{})) |result| return result;
                }
            }
            if (primitiveFromName(owner)) |ty| {
                if (values.len != 1) return error.UnsupportedConstruct;
                if (std.mem.eql(u8, name, "from")) return self.convertPrimitive(arg_val, ty);
                if (ty == typeck.TY_U8 and self.tctx.derefAll(arg_val.ty) == typeck.TY_U8) {
                    if (try self.charOrByteMethod(arg_val, name, &.{})) |result| return result;
                }
                const arg = if (self.tctx.derefAll(arg_val.ty) == ty and arg_val.ty != ty)
                    try self.emitLoadTyped(arg_val.val, 0, ty)
                else
                    arg_val;
                if (arg.ty == ty) {
                    if (try self.integerMethod(arg, name, &.{})) |result| return result;
                }
            }
            const owner_sym = try self.ws.interner.intern(self.gpa, owner);
            const ty = try self.associatedOwner(segs, owner_sym);
            const sym = self.tctx.structNameSym(ty) orelse owner_sym;
            if (values.len == 1 and std.mem.eql(u8, name, "from") and ty != typeck.TY_ERROR) {
                if (try self.callFromImpl(sym, ty, arg_val, null)) |converted| return converted;
            }
            const method = try self.ws.interner.intern(self.gpa, name);
            if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty) {
                if (self.tctx.lookupEnumVariant(ty, method)) |variant| return self.emitEnumVariant(ty, variant, values);
            }
            if (try self.pathMethod(segs, ty, owner_sym, method, .{ .len = values.len, .first = if (values.len == 0) null else arg_val.ty }, .call)) |resolved| {
                const item = resolved.item;
                // A method path names the declaration. Its self argument supplies the instantiation.
                var owner_ty = resolved.ty;
                if (self.tctx.fn_sigs.get(item)) |sig| {
                    const params = self.tctx.fnSigParams(sig);
                    if (params.len != 0 and params[0].is_self and receiverItem(self.tctx, ty) != NONE and
                        receiverItem(self.tctx, ty) == receiverItem(self.tctx, arg_val.ty))
                        owner_ty = self.tctx.derefAll(arg_val.ty);
                }
                const fi = self.res.items.items(.file_id)[item];
                const node = self.res.items.items(.ast_node)[item];
                const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
                const generics = if (self.tctx.fn_sigs.get(item)) |sig| try sig.withInputs(declared) else declared;
                var types: [4]TypeId = @splat(typeck.TY_ERROR);
                if (generics.len != 0) {
                    const sig = self.tctx.fn_sigs.get(item) orelse return error.UnknownFunction;
                    const params = self.tctx.fnSigParams(sig);
                    if (params.len != values.len) return error.UnsupportedConstruct;
                    for (params, values) |param, value| inferCallType(self.tctx, generics, &types, param.ty, value.ty, true);
                    const skip: usize = @intFromBool(params.len != 0 and params[0].is_self);
                    try self.inferWhereOutputs(item, owner_ty, values[skip..], hint_ty, generics, &types, null);
                }
                const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, owner_ty, types);
                const spec = self.out.fn_specs.items[id];
                if (spec.param_len != values.len) return error.UnsupportedConstruct;
                if (spec.params[0].is_self) return self.emitPreEvaluatedCall(id, arg_val, values[1..]);
                return self.emitPreEvaluatedCall(id, null, values);
            }
        }
        // Local closure variable or free function (`is_valid_cap_letter`)!
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
            if (self.lookupLocal(sym)) |loc| {
                const deref_ty = self.tctx.derefAll(loc.ty);
                if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                    const cid = self.tctx.types.items(.a)[deref_ty];
                    const env_v = try self.readLocal(loc);
                    if (self.out.closures.items[cid].parse_target) |target| {
                        if (values.len != 1) return error.UnsupportedConstruct;
                        return self.parseValue(target, arg_val);
                    }
                    var types: [2]TypeId = undefined;
                    for (values, 0..) |value, i| types[i] = value.ty;
                    const ret_ty = try self.inferClosureRetType(cid, types[0..values.len], hint_ty);
                    const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, types[0..values.len], ret_ty, .environment);
                    return self.emitPreEvaluatedCall(callee_id, env_v, values);
                }
            }
        }
        if (segs.len != 0) {
            const leaf = self.tokSlice(segs.toks[segs.len - 1]);
            const ctor = try self.ws.interner.intern(self.gpa, leaf);
            if (segs.len == 1) {
                if (self.lookupScopedEnumVariant(ctor)) |found|
                    return self.emitEnumVariant(found.enum_ty, found.vloc, values);
            }
            if (values.len == 1) {
                if (std.mem.eql(u8, leaf, "Some")) return self.emitOptionSome(arg_val, hint_ty);
                if (std.mem.eql(u8, leaf, "Ok")) return self.emitResultOk(arg_val, hint_ty);
                if (std.mem.eql(u8, leaf, "Err")) return self.emitResultErr(arg_val, hint_ty);
            }
            const scope = if (segs.len == 1) self.scope else try self.moduleScope(segs.toks[0 .. segs.len - 1]);
            const item = if (segs.len == 1)
                self.lookupBlockUse(ctor) orelse self.res.scopedType(self.scope, ctor)
            else if (scope) |mod| self.res.scopedType(mod, ctor) else null;
            const sty = if (std.mem.eql(u8, leaf, "Self")) self.self_ty else if (item) |id| self.constructorType(id, hint_ty) else typeck.TY_ERROR;
            if (sty < self.tctx.types.len and self.tctx.types.items(.tag)[sty] == .struct_ty) {
                return self.constructTupleStruct(sty, values);
            }
        }
        if (try self.resolveFreeFnItem(segs)) |fn_item| {
            const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, fn_item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
            return self.emitPreEvaluatedCall(callee_id, null, values);
        }
    }
    return error.UnsupportedConstruct;
}
