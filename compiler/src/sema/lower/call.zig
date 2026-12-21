const root = @import("../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const FnId = root.FnId;
const IrType = root.IrType;
const NONE = root.NONE;
const MonoFnSpec = root.MonoFnSpec;
const CaptureField = root.CaptureField;
const substWithUses = root.substWithUses;
const ClosureRecord = root.ClosureRecord;
const max_params = root.max_params;
const max_ssa_params = root.max_ssa_params;
const pack_index = root.pack_index;
const FnAbi = root.FnAbi;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const resolveFnSpec = root.resolveFnSpec;
const ensureMonoFn = root.ensureMonoFn;
const isRawPointer = root.isRawPointer;
const ensureMonoFnWithConsts = root.ensureMonoFnWithConsts;
const ensureClosureFn = root.ensureClosureFn;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const computeFnAbiFromSpec = root.computeFnAbiFromSpec;
const isPtrType = root.isPtrType;
const emitExit = root.emitExit;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const PathMethod = FnLowerer.PathMethod;
const PathCall = FnLowerer.PathCall;
const BoundTag = FnLowerer.BoundTag;
const pair128 = FnLowerer.pair128;
const IntEndian = FnLowerer.IntEndian;
const wildcardPointerMutability = FnLowerer.wildcardPointerMutability;
const FileTypeExt = FnLowerer.FileTypeExt;
const FdMethod = FnLowerer.FdMethod;
const standard_streams = FnLowerer.standard_streams;
const ReadOp = FnLowerer.ReadOp;
const ReaderAdapterOp = FnLowerer.ReaderAdapterOp;
const isBorrowedPathConstructor = FnLowerer.isBorrowedPathConstructor;
const Search = FnLowerer.Search;
const FpCategory = FnLowerer.FpCategory;
const floatBitsType = FnLowerer.floatBitsType;
const floatQueryType = FnLowerer.floatQueryType;
const AtomicOrdering = FnLowerer.AtomicOrdering;
const other_code = FnLowerer.other_code;
const io_custom_tag = FnLowerer.io_custom_tag;
const io_kind_tag = FnLowerer.io_kind_tag;
const PointerMath = FnLowerer.PointerMath;
const pointerOp = FnLowerer.pointerOp;
const patternLeafInAst = FnLowerer.patternLeafInAst;
const ConditionClauses = FnLowerer.ConditionClauses;
const PathSegs = FnLowerer.PathSegs;
const pathSegments = FnLowerer.pathSegments;
const inferIntLitType = root.inferIntLitType;
const primitiveFromName = root.primitiveFromName;
const resolveLowerType = root.resolveLowerType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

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
                const value = if (@TypeOf(arg) == Val) arg else try lowerArgument(self, arg, field.ty) orelse return self.poisonVal();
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
        const value = if (@TypeOf(arg) == Val) arg else if (values) |buffer| buffer[idx] else try lowerArgument(self, arg, field.ty) orelse return self.poisonVal();
        try self.emitStoreTyped(slot, field.offset, field.ty, value);
    }
    return .{ .kind = .agg_ptr, .ty = sty, .val = slot };
}

/// Stop before a builtin consumes a poisoned operand, including inline
/// conversions that would otherwise erase its type.
pub fn lowerArgument(self: *FnLowerer, node: NodeIndex, hint: TypeId) anyerror!?Val {
    const value = try self.lowerExprWithHint(node, hint);
    if (self.recovering and value.ty == typeck.TY_ERROR) return null;
    return value;
}

fn unknownFunction(self: *FnLowerer, node: NodeIndex, segs: PathSegs) error{UnknownFunction} {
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

pub fn threadBuilderSpawn(self: *FnLowerer, node: NodeIndex) anyerror!?Val {
    const a = self.ast();
    const nodes = a.nodes;
    if (!std.mem.eql(u8, self.tokSlice(nodes.items(.main_tok)[node]), "spawn") or a.methodCallArgs(node).len != 1) return null;
    var builder = nodes.items(.lhs)[node];
    var name: ?NodeIndex = null;
    if (nodes.items(.tag)[builder] == .expr_method_call and
        std.mem.eql(u8, self.tokSlice(nodes.items(.main_tok)[builder]), "name") and a.methodCallArgs(builder).len == 1)
    {
        name = a.methodCallArgs(builder)[0];
        builder = nodes.items(.lhs)[builder];
    }
    if (nodes.items(.tag)[builder] != .expr_call or a.callArgs(builder).len != 0) return null;
    const ctor = nodes.items(.lhs)[builder];
    if (nodes.items(.tag)[ctor] != .expr_path) return null;
    const path = self.collectPathSegments(nodes.items(.lhs)[ctor], nodes.items(.rhs)[ctor]);
    if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "new") or try self.scopedOwner(path) != null) return null;
    if (self.importedOwner(path)) |alias| {
        if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "thread") or
            !std.mem.eql(u8, self.ws.interner.get(alias.name), "Builder")) return null;
    } else {
        if (path.len != 3 and !(path.len == 4 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "std"))) return null;
        if (!std.mem.eql(u8, self.tokSlice(path.toks[path.len - 3]), "thread") or
            !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Builder")) return null;
    }
    // Evaluate the argument before capturing the closure.
    if (name) |arg| {
        const string = try self.tctx.internString(self.gpa);
        const value = try self.lowerExprWithHint(arg, string);
        if (value.ty != string) return error.UnsupportedConstruct;
        try self.dropValue(value);
    }
    return try @import("stdlib.zig").ioOk(self, try @import("stdlib.zig").spawnThread(self, a.methodCallArgs(node)[0]));
}

// Compare the complemented integer before the public payload.
fn reverseType(self: *FnLowerer, inner: TypeId) !TypeId {
    var key = typeck.GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 10;
    key.type_args[0] = inner;
    if (self.tctx.generic_type_cache.get(key)) |ty| return ty;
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

fn inferChannelElement(self: *FnLowerer, call: NodeIndex) anyerror!TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const main = a.nodes.items(.main_tok);
    var decl: NodeIndex = 0;
    while (decl < tags.len) : (decl += 1) {
        if (tags[decl] != .stmt_let) continue;
        var init = a.letInfo(decl).init_expr;
        while (init != parser.null_node and tags[init] == .expr_paren) init = lhs[init];
        if (init == call) break;
    }
    if (decl == tags.len) return typeck.TY_ERROR;
    const info = a.letInfo(decl);
    if (info.pat == parser.null_node or tags[info.pat] != .pat_tuple) return typeck.TY_ERROR;
    const pair = a.extra_data.items[lhs[info.pat]..rhs[info.pat]];
    if (pair.len != 2) return typeck.TY_ERROR;
    const sender = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pair[0]);
    const receiver = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pair[1]);
    var end: NodeIndex = 0;
    while (end < tags.len) : (end += 1) {
        if (tags[end] != .expr_block) continue;
        const stmts = a.extra_data.items[lhs[end]..rhs[end]];
        if (std.mem.indexOfScalar(NodeIndex, stmts, decl) == null) continue;
        const tail = stmts[stmts.len - 1];
        if (tags[tail] == .stmt_expr and receiver != .empty and try self.localPathSym(lhs[tail]) == receiver) {
            if (self.tctx.channelElem(self.abi.ret_ty)) |elem| return elem;
        }
        break;
    }
    if (end == tags.len or sender == .empty) return typeck.TY_ERROR;

    // Visit declarations and sends in source order, including closure bodies.
    const tokens = self.lexed().tokens.items(.tag);
    var limit = main[decl];
    var depth: usize = 0;
    while (limit < tokens.len) : (limit += 1) {
        if (tokens[limit] == .l_brace) depth += 1;
        if (tokens[limit] == .r_brace) {
            if (depth == 0) break;
            depth -= 1;
        }
    }
    var events: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer events.deinit(self.gpa);
    for (tags, 0..) |tag, i| {
        if ((tag == .stmt_let or tag == .expr_method_call) and main[i] > main[decl] and main[i] < limit)
            try events.append(self.gpa, @intCast(i));
    }
    std.mem.sort(NodeIndex, events.items, main, struct {
        fn before(toks: []const u32, x: NodeIndex, y: NodeIndex) bool {
            return toks[x] < toks[y];
        }
    }.before);
    const ctx: InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
    var bindings: std.ArrayListUnmanaged(InferredBinding) = .empty;
    defer bindings.deinit(self.gpa);
    var cursor = main[decl];
    var scopes: std.ArrayListUnmanaged(usize) = .empty;
    defer scopes.deinit(self.gpa);
    for (events.items) |i| {
        while (cursor < main[i]) : (cursor += 1) {
            if (tokens[cursor] == .l_brace) try scopes.append(self.gpa, bindings.items.len);
            if (tokens[cursor] == .r_brace) {
                if (scopes.pop()) |mark| bindings.shrinkRetainingCapacity(mark);
            }
        }
        if (tags[i] == .stmt_let) {
            const local = a.letInfo(i);
            const name = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, local.pat);
            if (name == .empty) continue;
            const ty = if (local.ty != parser.null_node)
                try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, local.ty, &substWithUses(ctx.subst, &ctx.use_aliases))
            else
                try self.inferAstExprType(self.file_id, local.init_expr, &ctx, &bindings);
            try self.inferBindings(self.file_id, self.macro_ast, local.pat, ty, &bindings);
            continue;
        }
        if (tags[i] != .expr_method_call or !std.mem.eql(u8, self.tokSlice(main[i]), "send") or
            try self.localPathSym(lhs[i]) != sender) continue;
        const args = a.methodCallArgs(i);
        if (args.len != 1) continue;
        for (bindings.items) |binding| {
            if (binding.name == sender) break;
        } else {
            const ty = try self.inferAstExprType(self.file_id, args[0], &ctx, &bindings);
            if (ty != typeck.TY_VOID and !typeHasUnknown(self.tctx, ty)) return ty;
        }
    }
    return typeck.TY_ERROR;
}

pub fn lowerCall(self: *FnLowerer, call_node: NodeIndex, callee_expr: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const a = self.ast();
    const args = a.callArgs(call_node);
    var callee_node = callee_expr;
    while (a.nodes.items(.tag)[callee_node] == .expr_paren) callee_node = a.nodes.items(.lhs)[callee_node];
    if (a.nodes.items(.tag)[callee_node] != .expr_path) {
        // Parenthesized callable fields, e.g. (self.visitor)(entry).
        const callee = (try lowerArgument(self, callee_node, typeck.TY_ERROR) orelse return self.poisonVal());
        if (callee.ty >= self.tctx.types.len) return error.UnsupportedConstruct;
        return switch (self.tctx.types.items(.tag)[self.tctx.derefAll(callee.ty)]) {
            .closure_ty => self.emitClosureCall(self.tctx.derefAll(callee.ty), try self.loadThroughRefs(callee), args, hint_ty),
            .fn_ptr, .dyn_callable => self.emitFnPointerCall(callee, args),
            else => error.UnsupportedConstruct,
        };
    }

    const path_end = a.nodes.items(.rhs)[callee_node];
    const segs = self.collectPathSegments(a.nodes.items(.lhs)[callee_node], path_end);
    if (segs.len == 0) return unknownFunction(self, call_node, segs);

    const last_str = self.tokSlice(segs.toks[segs.len - 1]);

    const declared_owner = try self.scopedOwner(segs);
    if (declared_owner == null and segs.len >= 2 and args.len == 1) {
        const owner = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, owner, "Bound")) {
            const tag = std.meta.stringToEnum(BoundTag, last_str) orelse return error.UnsupportedConstruct;
            if (tag == .Unbounded) return error.UnsupportedConstruct;
            const hint = try self.variantHint(segs, path_end, hint_ty, .enum_ty, null);
            const elem = self.tctx.boundElem(hint) orelse typeck.TY_ERROR;
            const value = (try lowerArgument(self, args[0], elem) orelse return self.poisonVal());
            return self.emitBound(if (elem == typeck.TY_ERROR) value.ty else elem, tag, value);
        }
    }
    // Resolve the declaration in its scope and substitute any call-site arguments.
    // Nominal aliases retain their item identity for variant and impl lookup.
    const alias_ty = if (declared_owner != null and self.res.items.items(.kind)[declared_owner.?] == .type_alias)
        try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1)
    else
        typeck.TY_ERROR;
    const builtin_alias: ?[]const u8 = switch (self.tctx.types.items(.tag)[alias_ty]) {
        .map_ty => "HashMap",
        .set_ty => "HashSet",
        .atomic_ty => "Atomic",
        .vec_ty => if (self.isDeque(alias_ty)) "VecDeque" else if (self.tctx.types.items(.b)[alias_ty] == 0) "Vec" else null,
        .string_ty => "String",
        .box_ty => if (self.tctx.types.items(.b)[alias_ty] == 0) "Box" else "Arc",
        .cell_ty => if (self.tctx.isManuallyDrop(alias_ty)) "ManuallyDrop" else if (self.tctx.isMaybeUninit(alias_ty)) "MaybeUninit" else if (self.tctx.types.items(.b)[alias_ty] == 0) "Cell" else "UnsafeCell",
        else => null,
    };
    const scoped_owner = if (builtin_alias == null) declared_owner else null;
    if (scoped_owner == null and args.len == 1) {
        const namespace = if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
        if (std.mem.eql(u8, namespace, "Arc") and std.mem.eql(u8, last_str, "as_ptr")) {
            const arg = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const arc = self.tctx.derefType(arg.ty);
            if (self.tctx.types.items(.tag)[arc] != .box_ty or self.tctx.types.items(.b)[arc] != 1)
                return error.UnsupportedConstruct;
            var ptr = try self.emitLoadTyped(arg.val, 0, arc);
            ptr.ty = try self.tctx.internPtr(self.gpa, self.tctx.derefType(arc), false);
            return ptr;
        }
        if (std.mem.eql(u8, namespace, "Cursor") and std.mem.eql(u8, last_str, "new")) {
            // The slice reader advances its own (data, remaining) pair.
            const input = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const ty = self.tctx.derefAll(input.ty);
            switch (self.tctx.types.items(.tag)[ty]) {
                .vec_ty, .array => if (self.bufferElem(ty) != typeck.TY_U8) return error.UnsupportedConstruct,
                else => if (input.ty != typeck.TY_SLICE_U8) return error.UnsupportedConstruct,
            }
            return self.coerceToByteSlice(input);
        }
        if (std.mem.eql(u8, namespace, "panic") and std.mem.eql(u8, last_str, "catch_unwind")) {
            const hinted = self.tctx.types.items(.tag)[hint_ty] == .result_ty;
            const ok_hint = if (hinted) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR;
            if (self.opts.mode == .sfi) {
                const value = try self.invokeInlineCallableZero(args[0], ok_hint);
                if (self.isTerminated()) return value;
                return self.emitResultOk(value, if (hinted) hint_ty else try self.tctx.internResult(self.gpa, value.ty, typeck.TY_USIZE));
            }

            // Link the previous catcher and panic code before the aligned jmp_buf.
            const b = &self.b;
            const frame = try self.emitEntryAlloca(272, 16);
            const top = try b.globalAddr(runtime_helpers.CATCH_TOP_OFF);
            try b.store64(frame, try b.load64(top, 0), 0);
            try b.store64(top, frame, 0);
            const sym = try self.out.module.internExternSym(self.gpa, "_setjmp");
            const resumed = try b.callIndirect(try b.externAddr(sym), .u64, &.{try b.add(frame, try b.constU64(16))});
            const normal = try b.createBlock();
            const caught = try b.createBlock();
            const done = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, resumed, try b.constU64(0)), normal, caught);
            b.switchToBlock(normal);
            try b.sealBlock(normal);
            const value = try self.invokeInlineCallableZero(args[0], ok_hint);
            const ok_ty = if (self.isTerminated() and ok_hint == typeck.TY_ERROR) typeck.TY_VOID else value.ty;
            const ty = if (hinted) hint_ty else try self.tctx.internResult(self.gpa, ok_ty, typeck.TY_USIZE);
            const layout = self.tctx.layoutOf(ty);
            const result = try self.emitEntryAlloca(@max(layout.size, 16), layout.@"align");
            if (!self.isTerminated()) {
                try b.store64(top, try b.load64(frame, 0), 0);
                try b.store64(result, try b.constU64(0), 0);
                const payload = self.tctx.types.items(.a)[ty];
                if (payload != typeck.TY_VOID) try self.emitStoreTyped(result, 8, payload, value);
                try b.jump(done);
            }
            b.switchToBlock(caught);
            try b.sealBlock(caught);
            try b.store64(try b.globalAddr(runtime_helpers.CATCH_TOP_OFF), try b.load64(frame, 0), 0);
            try b.store64(try b.globalAddr(runtime_helpers.PANICKING_OFF), try b.constU64(0), 0);
            try b.store64(result, try b.constU64(1), 0);
            try b.store64(result, try b.load64(frame, 8), 8);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return .{ .kind = .agg_ptr, .ty = ty, .val = result };
        }
        if ((segs.len == 1 or std.mem.eql(u8, namespace, "cmp")) and std.mem.eql(u8, last_str, "Reverse")) {
            const key = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const ty = try reverseType(self, key.ty);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const offset = if (self.tctx.isInt(key.ty)) blk: {
                const sort: Val = if (key.kind == .int128)
                    try self.wideBinary(.caret, key, try self.const128(key.ty, std.math.maxInt(u128)))
                else
                    .{ .kind = .scalar, .ty = key.ty, .val = try self.b.bitXor(try self.toScalar(key), try self.b.constU64(std.math.maxInt(u64))) };
                try self.emitStoreTyped(slot, 0, key.ty, sort);
                break :blk (self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct).offset;
            } else 0;
            try self.emitStoreTyped(slot, offset, key.ty, key);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
    }
    if (self.stdPathMember(segs)) |member| {
        if (args.len != 1) return error.UnsupportedConstruct;
        return switch (member) {
            .is_separator => self.pathSeparator((try lowerArgument(self, args[0], typeck.TY_CHAR) orelse return self.poisonVal())),
            .absolute => self.absolutePath((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())),
            .MAIN_SEPARATOR, .MAIN_SEPARATOR_STR => error.UnsupportedConstruct,
        };
    }
    const imported_fn: ?resolve.ResolveResult.BuiltinAlias = if (segs.len == 1) blk: {
        const binding = self.ws.interner.lookup(last_str) orelse break :blk null;
        if (self.lookupLocal(binding) != null or self.lookupBlockUse(binding) != null) break :blk null;
        break :blk self.localSubst().lookupBlockBuiltin(binding) orelse self.res.lookupBuiltinAlias(self.scope, binding);
    } else null;
    const neon_name: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "aarch64"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (segs.len < 2 or scoped_owner != null) break :blk null;
        const module = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        break :blk if (std.mem.eql(u8, module, "aarch64")) last_str else null;
    };
    if (neon_name) |name| {
        if (std.meta.stringToEnum(resolve.NeonIntrinsic, name)) |op|
            return self.lowerNeon(op, args);
        if (try self.lowerNeonFamily(name, args)) |v| return v;
    }
    const thread_fn: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "thread"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        if (segs.len == 3 and !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std")) break :blk null;
        const module = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        break :blk if (std.mem.eql(u8, module, "thread")) last_str else null;
    };
    if (thread_fn) |name| {
        if (args.len == 1 and std.mem.eql(u8, name, "sleep")) {
            const duration = (try lowerArgument(self, args[0], typeck.TY_DURATION) orelse return self.poisonVal());
            if (duration.ty != typeck.TY_DURATION) return error.UnsupportedConstruct;
            _ = try self.b.call(try self.helper(.thread_sleep), .void, &.{try self.toScalar(duration)});
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (args.len == 0 and std.mem.eql(u8, name, "yield_now")) {
            _ = try self.b.call(try self.helper(.thread_yield), .void, &.{});
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (args.len == 0 and std.mem.eql(u8, name, "panicking"))
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (self.opts.mode == .native) try self.b.load64(try self.b.globalAddr(runtime_helpers.PANICKING_OFF), 0) else try self.b.constU64(0) };
    }
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, last_str, "force") and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "LazyLock") and scoped_owner == null)
    {
        var forced = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
        if (!forced.lazy_payload_ref) return error.UnsupportedConstruct;
        forced.lazy_payload_ref = false;
        return self.coercePair(forced, hint_ty);
    }
    if (args.len == 0 and
        (segs.len == 2 or (segs.len == 3 and (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") or
            std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core")))) and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "hint") and scoped_owner == null)
    {
        // A spin hint may be a no-op on the single-threaded target.
        if (std.mem.eql(u8, last_str, "spin_loop"))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (std.mem.eql(u8, last_str, "unreachable_unchecked")) {
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
    }
    if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "fmt")) {
        const trait_name = self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, trait_name, "Display") or std.mem.eql(u8, trait_name, "Debug")) {
            const receiver = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const id = self.formatMethod(self.tctx.derefAll(receiver.ty), trait_name) catch |err| {
                if (err != error.UnknownFunction) return err;
                const dest = try self.loadThroughRefs((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
                if (dest.ty != try self.tctx.internString(self.gpa)) return error.UnsupportedConstruct;
                try self.formatValue(dest, receiver, if (std.mem.eql(u8, trait_name, "Debug")) "?" else "");
                return self.formatOk();
            };
            return self.emitDirectCall(id, receiver, args[1..]);
        }
    }
    if (self.explicitStdOwner(segs) and args.len <= 2) {
        const alias = self.importedOwner(segs);
        const owner = if (alias) |resolved| self.ws.interner.get(resolved.name) else self.tokSlice(segs.toks[segs.len - 2]);
        const module = if (alias) |resolved| self.ws.interner.get(resolved.namespace) else self.tokSlice(segs.toks[segs.len - 3]);
        if (std.mem.eql(u8, owner, "Error") and std.mem.eql(u8, module, "io")) {
            const io_ty = try self.tctx.internIoError(self.gpa);
            if (args.len == 0 and std.mem.eql(u8, last_str, "last_os_error")) {
                const sym = try self.out.module.internExternSym(self.gpa, "__error");
                const ptr = try self.b.callIndirect(try self.b.externAddr(sym), .ptr, &.{});
                const code = try self.b.load32(ptr, 0);
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.signExtendFromType(code, typeck.TY_I32) };
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from_raw_os_error")) {
                const code = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return self.poisonVal());
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.signExtendFromType(try self.toScalar(code), typeck.TY_I32) };
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from")) {
                const source = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                if (source.ty == io_ty) return source;
                if (source.ty != typeck.TY_I64) {
                    const io_sym = try self.ws.interner.intern(self.gpa, owner);
                    return try self.callFromImpl(io_sym, io_ty, source, null) orelse error.UnsupportedConstruct;
                }
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.b.bitOr(try self.b.constU64(io_kind_tag), try self.b.bitAnd(source.val, try self.b.constU64(0xffffffff))) };
            }
            if ((args.len == 1 and std.mem.eql(u8, last_str, "other")) or
                (args.len == 2 and std.mem.eql(u8, last_str, "new")))
            {
                const kind = if (args.len == 1) try self.b.constU64(other_code) else try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
                const input = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return self.poisonVal());
                const message_ty = try self.tctx.internAnyhowError(self.gpa, self.ws);
                const message = try self.errorWithCause(input, message_ty, .{ .io_kind = kind });
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.b.bitOr(message.val, try self.b.constU64(io_custom_tag)) };
            }
        }
    }
    if (args.len == 1) {
        if (self.parsePathTarget(callee_node, hint_ty)) |target| return self.parseValue(target, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        const imported = self.importedOwner(segs);
        const namespace = builtin_alias orelse if (imported) |alias| self.ws.interner.get(alias.name) else if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
        if ((segs.len >= 3 or imported != null) and std.mem.eql(u8, namespace, "Error")) {
            const module = if (imported) |alias| self.ws.interner.get(alias.namespace) else self.tokSlice(segs.toks[segs.len - 3]);
            if (std.mem.eql(u8, module, "anyhow") and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "msg")))
                return self.eraseError((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), try self.tctx.internAnyhowError(self.gpa, self.ws));
        }
        const atomic_fn = if (imported_fn) |alias|
            std.mem.eql(u8, self.ws.interner.get(alias.namespace), "atomic")
        else
            scoped_owner == null and std.mem.eql(u8, namespace, "atomic");
        const fn_name = if (imported_fn) |alias| self.ws.interner.get(alias.name) else last_str;
        if (atomic_fn and (std.mem.eql(u8, fn_name, "fence") or std.mem.eql(u8, fn_name, "compiler_fence"))) {
            try self.checkAtomicOrder(args[0], .fence);
            try self.b.atomicFence();
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (scoped_owner == null and std.mem.eql(u8, namespace, "Box") and
            (std.mem.eql(u8, last_str, "into_raw") or std.mem.eql(u8, last_str, "from_raw")))
        {
            const into = std.mem.eql(u8, last_str, "into_raw");
            // Box<T> fixes the target of an inferred raw pointer cast in from_raw.
            const input_hint = if (!into and hint_ty < self.tctx.types.len and
                self.tctx.types.items(.tag)[hint_ty] == .box_ty and self.tctx.types.items(.b)[hint_ty] == 0)
                try self.tctx.internPtr(self.gpa, self.tctx.derefType(hint_ty), true)
            else
                typeck.TY_ERROR;
            var input = (try lowerArgument(self, args[0], input_hint) orelse return self.poisonVal());
            const required: typeck.TypeTag = if (into) .box_ty else .ptr_mut;
            if (self.tctx.types.items(.tag)[input.ty] != required) return error.UnsupportedConstruct;
            if (input.kind != .slice and input.kind != .scalar) return error.UnsupportedConstruct;
            if (into and self.tctx.types.items(.b)[input.ty] != 0) return error.UnsupportedConstruct;
            const elem = self.tctx.types.items(.a)[input.ty];
            input.ty = if (into) try self.tctx.internPtr(self.gpa, elem, true) else try self.tctx.internBox(self.gpa, elem);
            if ((self.tctx.isFatSlice(input.ty) or self.tctx.isDstRef(input.ty)) != (input.kind == .slice)) return error.UnsupportedConstruct;
            return input;
        }
        if (scoped_owner == null and std.mem.eql(u8, last_str, "new")) {
            if (std.mem.eql(u8, namespace, "Mutex") or std.mem.eql(u8, namespace, "RwLock") or std.mem.eql(u8, namespace, "RefCell")) {
                const inner = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .mutex_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                const payload = (try lowerArgument(self, args[0], inner) orelse return self.poisonVal());
                return self.newLock(payload, if (std.mem.eql(u8, namespace, "RefCell"))
                    try self.tctx.internRefCell(self.gpa, payload.ty)
                else
                    try self.tctx.internLock(self.gpa, payload.ty, std.mem.eql(u8, namespace, "RwLock")));
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "get_mut"))) {
            const pointer = std.mem.eql(u8, namespace, "AtomicPtr");
            const scalar_ty = if (self.tctx.types.items(.tag)[alias_ty] == .atomic_ty)
                self.tctx.types.items(.a)[alias_ty]
            else
                typeck.atomicScalarType(namespace);
            if (pointer or scalar_ty != null) {
                if (std.mem.eql(u8, last_str, "get_mut")) {
                    const receiver = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                    if (self.tctx.types.items(.tag)[receiver.ty] != .ref_mut) return error.UnsupportedConstruct;
                    const cell = try self.loadThroughRefs(receiver);
                    if (self.tctx.types.items(.tag)[cell.ty] != .atomic_ty) return error.UnsupportedConstruct;
                    const payload_ty = self.tctx.types.items(.a)[cell.ty];
                    if (if (pointer) self.tctx.types.items(.tag)[payload_ty] != .ptr_mut else payload_ty != scalar_ty.?)
                        return error.UnsupportedConstruct;
                    return self.atomicMethod(cell, last_str, args[1..]);
                }
                const expected: TypeId = if (pointer)
                    if (self.tctx.types.items(.tag)[hint_ty] == .atomic_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR
                else
                    scalar_ty.?;
                const value = (try lowerArgument(self, args[0], expected) orelse return self.poisonVal());
                const inner = if (pointer) value.ty else expected;
                if (pointer and self.tctx.types.items(.tag)[inner] != .ptr_mut) return error.UnsupportedConstruct;
                const layout = self.tctx.layoutOf(inner);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(slot, 0, inner, value);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internAtomic(self.gpa, inner), .val = slot };
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, namespace, "Cell") or std.mem.eql(u8, namespace, "UnsafeCell")) and std.mem.eql(u8, last_str, "new")) {
            const cell_ty = if (builtin_alias != null) alias_ty else hint_ty;
            const explicit = if (segs.len >= 2 and builtin_alias == null)
                segmentTurbofish(self.lexed(), segs.toks[segs.len - 2], segs.toks[segs.len - 1] - 1)
            else
                null;
            const hinted_inner = if (explicit) |span|
                try self.resolveTypeSpan(span[0], if (self.lexed().tokens.items(.tag)[span[1]] == .shr) span[1] + 1 else span[1])
            else if (cell_ty < self.tctx.types.len and self.tctx.types.items(.tag)[cell_ty] == .cell_ty)
                self.tctx.types.items(.a)[cell_ty]
            else
                typeck.TY_ERROR;
            const hinted = hinted_inner != typeck.TY_ERROR and hinted_inner < self.tctx.types.len and
                self.tctx.types.items(.tag)[hinted_inner] != .generic_param and
                self.tctx.types.items(.tag)[hinted_inner] != .type_var;
            const value = (try lowerArgument(self, args[0], if (hinted) hinted_inner else typeck.TY_ERROR) orelse return self.poisonVal());
            return self.cellValue(value, try self.tctx.internCell(self.gpa, if (hinted) hinted_inner else value.ty, std.mem.eql(u8, namespace, "UnsafeCell")));
        }
        if (std.mem.eql(u8, last_str, "black_box") and (segs.len == 1 or std.mem.eql(u8, namespace, "hint")))
            return self.lowerExprWithHint(args[0], hint_ty);
    }

    if (scoped_owner == null and segs.len >= 2 and args.len == 1 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "Cow")) {
        const owned = std.mem.eql(u8, last_str, "Owned");
        const from = std.mem.eql(u8, last_str, "from");
        if (from or owned or std.mem.eql(u8, last_str, "Borrowed")) {
            const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cow_ty;
            const source = (try lowerArgument(self, args[0], if (owned and hinted) try self.cowOwnedType(hint_ty) else typeck.TY_ERROR) orelse return self.poisonVal());
            if (from) return self.cowFrom(source, hint_ty);
            return self.makeCow(source, owned, hint_ty);
        }
    }

    // 0. Invoking a local closure variable (`append(i, dst)`, `name_to_index(name)`, `matched(m)`)!
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym)) |loc| {
            if (self.recovering and loc.ty == typeck.TY_ERROR) return self.poisonVal();
            const deref_ty = self.tctx.derefAll(loc.ty);
            if (deref_ty < self.tctx.types.len and (self.tctx.types.items(.tag)[deref_ty] == .fn_ptr or
                self.tctx.types.items(.tag)[deref_ty] == .dyn_callable))
            {
                return self.emitFnPointerCall(try self.readLocal(loc), args);
            }
            if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                const env_val = try self.loadThroughRefs(try self.readLocal(loc));
                return self.emitClosureCall(deref_ty, env_val, args, hint_ty);
            }
        }
    }

    // Resolve qualified enum variants before prelude names such as Ok and Err.
    if (segs.len >= 2) {
        const enum_str = self.tokSlice(segs.toks[segs.len - 2]);
        const enum_sym = try self.ws.interner.intern(self.gpa, enum_str);
        if (segs.len == 2 and std.mem.eql(u8, enum_str, "Self") and self.self_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[self.self_ty] == .enum_ty)
        {
            const variant = try self.ws.interner.intern(self.gpa, last_str);
            if (self.tctx.lookupEnumVariant(self.self_ty, variant)) |loc|
                return self.lowerVariantCall(self.self_ty, loc, args);
        }
        if (scoped_owner orelse (if (segs.len == 2 and !self.explicitStdOwner(segs)) self.res.lookupType(enum_sym) else null)) |type_item| {
            const enum_ty: ?TypeId = if (alias_ty != typeck.TY_ERROR) alias_ty else self.tctx.item_to_type.get(type_item);
            if (enum_ty) |base| {
                const tags = self.tctx.types.items(.tag);
                const ids = self.tctx.types.items(.a);
                const items = self.tctx.enums.items(.item_id);
                if (base < tags.len and tags[base] == .enum_ty) {
                    // The declaration may still have a generic payload. Use the
                    // instantiated layout only for the same nominal enum.
                    const ety = if (hint_ty < tags.len and tags[hint_ty] == .enum_ty and
                        items[ids[base]] != workspace.NONE and items[ids[base]] == items[ids[hint_ty]]) hint_ty else base;
                    const var_sym = try self.ws.interner.intern(self.gpa, last_str);
                    if (self.tctx.lookupEnumVariant(ety, var_sym)) |vloc| {
                        return self.lowerVariantCall(ety, vloc, args);
                    }
                }
            }
        }
    }

    // 1. Built-in `Some(v)`, `Ok(v)`, `Err(e)`
    if (std.mem.eql(u8, last_str, "Some") and args.len == 1) {
        const opt_hint = try self.variantHint(segs, path_end, hint_ty, .option_ty, null);
        const inner_hint = if (opt_hint < self.tctx.types.len and self.tctx.types.items(.tag)[opt_hint] == .option_ty)
            self.tctx.types.items(.a)[opt_hint]
        else
            typeck.TY_ERROR;
        const iv = (try lowerArgument(self, args[0], inner_hint) orelse return self.poisonVal());
        return self.emitOptionSome(iv, opt_hint);
    }
    const is_ok = std.mem.eql(u8, last_str, "Ok");
    if (args.len == 1 and (is_ok or std.mem.eql(u8, last_str, "Err"))) {
        const result_hint = try self.variantHint(segs, path_end, hint_ty, .result_ty, null);
        const payload_hint = if (result_hint < self.tctx.types.len and self.tctx.types.items(.tag)[result_hint] == .result_ty)
            (if (is_ok) self.tctx.types.items(.a)[result_hint] else self.tctx.types.items(.b)[result_hint])
        else
            typeck.TY_ERROR;
        const payload = (try lowerArgument(self, args[0], payload_hint) orelse return self.poisonVal());
        return if (is_ok) self.emitResultOk(payload, result_hint) else self.emitResultErr(payload, result_hint);
    }

    if (segs.len >= 2 and scoped_owner == null) {
        const owner_tok = segs.toks[segs.len - 2];
        const owner = builtin_alias orelse if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(owner_tok);
        if (args.len == 0 and std.mem.eql(u8, owner, "Once") and std.mem.eql(u8, last_str, "new")) {
            const ty = try self.tctx.internSyncOnce(self.gpa, self.ws);
            const slot = try self.emitEntryAlloca(8, 8);
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (std.mem.eql(u8, owner, "ManuallyDrop") and args.len == 1) {
            if (std.mem.eql(u8, last_str, "new")) {
                const end = segs.toks[segs.len - 1] - 1;
                const expected = if (builtin_alias != null) alias_ty else hint_ty;
                const inner = if (end > owner_tok + 3)
                    try self.resolveTypeSpan(owner_tok + 3, if (self.lexed().tokens.items(.tag)[end - 1] == .shr) end else end - 1)
                else if (self.tctx.isManuallyDrop(expected)) self.tctx.types.items(.a)[expected] else typeck.TY_ERROR;
                const value = (try lowerArgument(self, args[0], inner) orelse return self.poisonVal());
                return self.cellValue(value, try self.tctx.internManuallyDrop(self.gpa, if (inner == typeck.TY_ERROR) value.ty else inner));
            }
            const consume = std.mem.eql(u8, last_str, "into_inner");
            const destroy = std.mem.eql(u8, last_str, "drop");
            if (consume or destroy or std.mem.eql(u8, last_str, "take")) {
                const arg = (try lowerArgument(self, args[0], if (consume and hint_ty != typeck.TY_ERROR)
                    try self.tctx.internManuallyDrop(self.gpa, hint_ty)
                else
                    typeck.TY_ERROR) orelse return self.poisonVal());
                if (!consume and self.tctx.types.items(.tag)[arg.ty] != .ref_mut) return error.UnsupportedConstruct;
                const wrapper = if (consume) arg.ty else self.tctx.derefType(arg.ty);
                if (!self.tctx.isManuallyDrop(wrapper)) return error.UnsupportedConstruct;
                const inner = self.tctx.types.items(.a)[wrapper];
                if (!destroy) return self.emitSnapshot(arg.val, inner);
                try self.dropValue(try self.emitLoadTyped(arg.val, 0, inner));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
        }
        if (std.mem.eql(u8, owner, "MaybeUninit")) {
            const array = std.mem.eql(u8, last_str, "uninit_array");
            const end = segs.toks[segs.len - 1] - 1;
            const array_hint = array and self.tctx.types.items(.tag)[hint_ty] == .array;
            const expected = if (array_hint) self.tctx.types.items(.a)[hint_ty] else hint_ty;
            var ty = if (builtin_alias != null) alias_ty else if (end > owner_tok + 3)
                try self.tctx.internMaybeUninit(self.gpa, try self.resolveTypeSpan(owner_tok + 3, if (self.lexed().tokens.items(.tag)[end - 1] == .shr) end else end - 1))
            else
                expected;
            if (args.len == 1 and std.mem.eql(u8, last_str, "new")) {
                const inner = if (self.tctx.isMaybeUninit(ty)) self.tctx.types.items(.a)[ty] else typeck.TY_ERROR;
                const value = (try lowerArgument(self, args[0], inner) orelse return self.poisonVal());
                const payload = if (inner == typeck.TY_ERROR) value.ty else inner;
                return self.cellValue(value, try self.tctx.internMaybeUninit(self.gpa, payload));
            }
            if (args.len != 0 or !self.tctx.isMaybeUninit(ty) or self.tctx.types.items(.a)[ty] == typeck.TY_ERROR)
                return error.UnsupportedConstruct;
            if (array) {
                const arg = segs.toks[segs.len - 1] + 3;
                const count = if (array_hint) self.tctx.types.items(.b)[hint_ty] else if (arg + 2 == a.nodes.items(.rhs)[callee_node])
                    std.math.cast(u32, typeck.parseRustInt(self.tokSlice(arg)) orelse return error.UnsupportedConstruct) orelse return error.UnsupportedConstruct
                else
                    return error.UnsupportedConstruct;
                ty = try self.tctx.internArray(self.gpa, ty, count);
            } else if (!std.mem.eql(u8, last_str, "uninit") and !std.mem.eql(u8, last_str, "zeroed")) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(ty);
            const slot = if (std.mem.eql(u8, last_str, "zeroed")) try self.zeroedSlot(ty) else try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len == 1 and isConversion(owner, last_str))
            return self.convertInto((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), hint_ty);
        if (args.len == 1 and std.mem.eql(u8, owner, "thread")) {
            if (std.mem.eql(u8, last_str, "spawn")) return @import("stdlib.zig").spawnThread(self, args[0]);
            if (std.mem.eql(u8, last_str, "scope")) {
                const scope_ty = try self.tctx.internHost(self.gpa, self.ws, .Scope);
                return lowerThreadScope(self, args[0], scope_ty, hint_ty);
            }
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "thread") and std.mem.eql(u8, last_str, "available_parallelism")) {
            const runtime_caps = @import("../runtime_caps.zig");
            const selector: ?u64 = if (comptime runtime_caps.CURRENT.parallelEnabled()) switch (@import("builtin").os.tag) {
                .macos => 58,
                .linux => 84,
                else => null,
            } else null;
            const one = try self.b.constU64(1);
            const count = if (self.opts.mode == .native and selector != null) blk: {
                const sym = try self.out.module.internExternSym(self.gpa, "sysconf");
                const n = try self.b.callIndirect(try self.b.externAddr(sym), .u64, &.{try self.b.constU64(selector.?)});
                break :blk try self.b.select(.u64, try self.b.cmp(.cmp_lt, n, one), one, n);
            } else one;
            const ty = try self.tctx.internNonZeroUsize(self.gpa, self.ws);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, count, 0);
            const result_ty = try self.tctx.internResult(self.gpa, ty, try self.tctx.internIoError(self.gpa));
            return self.emitResultOk(.{ .kind = .agg_ptr, .ty = ty, .val = slot }, result_ty);
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "NonZeroUsize") and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "new_unchecked")))
        {
            const ty = try self.tctx.internNonZeroUsize(self.gpa, self.ws);
            const raw = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, raw, 0);
            const nz = Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
            if (std.mem.eql(u8, last_str, "new_unchecked")) return nz;
            const opt = try self.emitOptionSome(nz, typeck.TY_ERROR);
            try self.b.store64(opt.val, try self.b.cmp(.cmp_ne, raw, try self.b.constU64(0)), 0);
            return opt;
        }
        if (std.mem.eql(u8, owner, "Command") and std.mem.eql(u8, last_str, "new") and args.len == 1) {
            const program = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const cmd = Val{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Command), .val = try self.emitEntryAlloca(48, 8) };
            for (0..6) |i| try self.b.store64(cmd.val, try self.b.constU64(if (i < 3) 0 else std.math.maxInt(u64) - 3), @intCast(i * 8));
            try @import("stdlib.zig").commandProgram(self, cmd, program);
            return cmd;
        }
        if (std.mem.eql(u8, owner, "Stdio")) {
            const fd = if (args.len == 1 and std.mem.eql(u8, last_str, "from"))
                try self.commandFd((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()))
            else if (args.len != 0) return unknownFunction(self, call_node, segs) else if (std.mem.eql(u8, last_str, "piped"))
                try self.b.constU64(std.math.maxInt(u64) - 1)
            else if (std.mem.eql(u8, last_str, "null"))
                try self.b.constU64(std.math.maxInt(u64) - 2)
            else if (std.mem.eql(u8, last_str, "inherit"))
                try self.b.constU64(std.math.maxInt(u64))
            else
                return unknownFunction(self, call_node, segs);
            const slot = try self.emitEntryAlloca(8, 8);
            try self.b.store64(slot, fd, 0);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Stdio), .val = slot };
        }
        if (args.len == 0 and (std.mem.eql(u8, owner, "Mutex") or std.mem.eql(u8, owner, "RwLock") or std.mem.eql(u8, owner, "RefCell") or std.mem.eql(u8, owner, "Wrapping")) and std.mem.eql(u8, last_str, "default")) {
            const ty = if (owner_tok + 2 < segs.toks[segs.len - 1])
                try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1)
            else
                hint_ty;
            return self.emitDefaultValue(ty);
        }
        if (args.len == 0 and (typeck.isOnceType(owner) or std.mem.eql(u8, owner, "Weak")) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "default")))
        {
            const ty = if (owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt)
                try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1)
            else
                hint_ty;
            if (std.mem.eql(u8, owner, "Weak")) {
                const weak_ty = if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .weak_ty)
                    ty
                else
                    try self.tctx.internWeak(self.gpa, typeck.TY_ERROR);
                return .{ .kind = .scalar, .ty = weak_ty, .val = try self.b.constU64(0) };
            }
            if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .once_lock_ty) return error.UnsupportedConstruct;
            return self.emitDefaultValue(ty);
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "Default") and std.mem.eql(u8, last_str, "default"))
            return self.emitDefaultValue(hint_ty);
        if (args.len == 1 and std.mem.eql(u8, owner, "array") and std.mem.eql(u8, last_str, "from_fn"))
            return self.lowerArrayTransform(null, args[0], hint_ty);
        const map_ctor = std.mem.eql(u8, owner, "BTreeMap") or std.mem.eql(u8, owner, "HashMap");
        const set_ctor = std.mem.eql(u8, owner, "BTreeSet") or std.mem.eql(u8, owner, "HashSet");
        if (set_ctor and args.len == 1 and std.mem.eql(u8, last_str, "from_iter")) {
            const input = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const spec = self.iterators.get(input.val) orelse (try self.iteratorSource(input, false)) orelse return error.UnsupportedConstruct;
            const target = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .set_ty)
                hint_ty
            else
                try self.tctx.internSet(self.gpa, typeck.TY_ERROR);
            return self.consumeIterator(spec, .collect, target);
        }
        const reserve_hash = args.len == 1 and std.mem.eql(u8, last_str, "with_capacity") and
            (std.mem.eql(u8, owner, "HashMap") or std.mem.eql(u8, owner, "HashSet"));
        if (reserve_hash or (args.len == 0 and (map_ctor or set_ctor) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "default"))))
        {
            var ty = hint_ty;
            if (builtin_alias != null) {
                const types = &self.tctx.types;
                const matched = types.items(.tag)[hint_ty] == types.items(.tag)[alias_ty];
                const key = self.collectionArg(types.items(.a)[alias_ty], if (matched) types.items(.a)[hint_ty] else typeck.TY_ERROR);
                ty = if (map_ctor)
                    try self.tctx.internMap(self.gpa, key, self.collectionArg(types.items(.b)[alias_ty], if (matched) types.items(.b)[hint_ty] else typeck.TY_ERROR))
                else
                    try self.tctx.internSet(self.gpa, key);
            }
            if (builtin_alias == null and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                ty = try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1);
            }
            if (ty == typeck.TY_ERROR) ty = if (map_ctor)
                try self.tctx.internMap(self.gpa, typeck.TY_ERROR, typeck.TY_ERROR)
            else
                try self.tctx.internSet(self.gpa, typeck.TY_ERROR);
            if (ty < self.tctx.types.len and (self.tctx.types.items(.tag)[ty] == .map_ty or self.tctx.types.items(.tag)[ty] == .set_ty)) {
                var collection = try self.newBuffer(ty);
                if (reserve_hash) {
                    const count = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                    const inferred = self.tctx.types.items(.a)[ty] == typeck.TY_ERROR or
                        (map_ctor and self.tctx.types.items(.b)[ty] == typeck.TY_ERROR);
                    const stride = try self.b.constU64(if (inferred) 1 else (try self.collectionLayout(ty)).stride);
                    _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ collection.val, stride, count });
                    if (inferred) collection.pending_stride = .{ .reserve = stride };
                }
                return collection;
            }
        }
        const deque_ctor = std.mem.eql(u8, owner, "VecDeque");
        const deque_from = deque_ctor and args.len == 1 and std.mem.eql(u8, last_str, "from");
        if ((deque_ctor or std.mem.eql(u8, owner, "Vec")) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "with_capacity") or
                deque_from or (deque_ctor and std.mem.eql(u8, last_str, "default"))))
        {
            const hinted = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR;
            var elem = self.collectionArg(if (builtin_alias != null) self.tctx.types.items(.a)[alias_ty] else typeck.TY_ERROR, hinted);
            if (builtin_alias == null and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                const close = segs.toks[segs.len - 1] - 2;
                const end = close + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[close] == .shr));
                elem = try self.resolveTypeSpan(owner_tok + 3, end);
                if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
            }
            if (deque_from) {
                const source_hint = if (elem == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                const source = (try lowerArgument(self, args[0], source_hint) orelse return self.poisonVal());
                const tag = self.tctx.types.items(.tag)[source.ty];
                if (tag != .array and tag != .vec_ty) return error.UnsupportedConstruct;
                const source_elem = self.bufferElem(source.ty);
                if (elem == typeck.TY_ERROR) elem = source_elem;
                if (source_elem != elem and source_elem != typeck.TY_ERROR) return error.UnsupportedConstruct;
                if (tag == .array) return self.moveBuffer(try self.tctx.internDeque(self.gpa, elem), source);
                if (self.isDeque(source.ty)) return source;
                if (self.tctx.types.items(.b)[source.ty] != 0) return error.UnsupportedConstruct;
                // A Vec already owns a contiguous ring starting at zero.
                var result = try self.newDeque(elem);
                try self.emitCopyBytes(result.val, source.val, 24);
                const zero = try self.b.constU64(0);
                for (0..3) |i| try self.b.store64(source.val, zero, @intCast(i * 8));
                result.pending_stride = source.pending_stride;
                return result;
            }
            var vec = if (deque_ctor) try self.newDeque(elem) else try self.newVec(elem);
            if (args.len == 1) {
                const stride = try self.reserveVec(vec, elem, try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
                if (elem == typeck.TY_ERROR) vec.pending_stride = .{ .reserve = stride };
            }
            return vec;
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "Vec") and
            (std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "from_slice")))
            return self.copyBuffer(try self.tctx.internVec(self.gpa, typeck.TY_U8), (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (args.len == 1 and std.mem.eql(u8, last_str, "unescape_bytes") and
            (std.mem.eql(u8, owner, "Vec") or std.mem.eql(u8, owner, "ByteVec")))
            return self.transformBytes(.bstr_unescape, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (std.mem.eql(u8, owner, "Clone") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const arg = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const tag = self.tctx.types.items(.tag)[arg.ty];
            if (tag != .ref_imm and tag != .ref_mut) return error.UnsupportedConstruct;
            const ty = self.tctx.derefType(arg.ty);
            return self.emitDeepClone(try self.emitLoadTyped(arg.val, 0, ty), ty);
        }
        if (std.mem.eql(u8, owner, "RefCell") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const source = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            if (self.tctx.types.items(.tag)[source.ty] != .mutex_ty or self.tctx.types.items(.b)[source.ty] != 2)
                return error.UnsupportedConstruct;
            return self.emitDeepClone(source, source.ty);
        }
        if (std.mem.eql(u8, owner, "Weak") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const weak = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            if (self.tctx.types.items(.tag)[weak.ty] != .weak_ty) return error.UnsupportedConstruct;
            return self.emitDeepClone(weak, weak.ty);
        }
        if (std.mem.eql(u8, owner, "Arc") and args.len == 2 and std.mem.eql(u8, last_str, "ptr_eq")) {
            const left = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const right = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal());
            const shared = self.tctx.derefType(left.ty);
            if (self.tctx.types.items(.tag)[shared] != .box_ty or self.tctx.types.items(.b)[shared] != 1 or
                self.tctx.derefType(right.ty) != shared) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(left.val, 0), try self.b.load64(right.val, 0)) };
        }
        if ((std.mem.eql(u8, owner, "Arc") or std.mem.eql(u8, owner, "Rc")) and args.len == 1 and
            (std.mem.eql(u8, last_str, "clone") or std.mem.eql(u8, last_str, "strong_count") or std.mem.eql(u8, last_str, "weak_count") or std.mem.eql(u8, last_str, "make_mut") or std.mem.eql(u8, last_str, "downgrade")))
        {
            const arg = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const box_ty = self.tctx.derefType(arg.ty);
            const make_mut = std.mem.eql(u8, last_str, "make_mut");
            const ref_tag = self.tctx.types.items(.tag)[arg.ty];
            if ((ref_tag != .ref_mut and (make_mut or ref_tag != .ref_imm)) or
                self.tctx.types.items(.tag)[box_ty] != .box_ty or self.tctx.types.items(.b)[box_ty] != 1)
                return error.UnsupportedConstruct;
            if (std.mem.eql(u8, last_str, "clone")) return self.emitDeepClone(try self.emitLoadTyped(arg.val, 0, box_ty), box_ty);
            if (isPairType(self.tctx, box_ty)) return error.UnsupportedConstruct;
            const old_ptr = try self.b.load64(arg.val, 0);
            if (std.mem.eql(u8, last_str, "strong_count") or std.mem.eql(u8, last_str, "weak_count")) {
                const weak = std.mem.eql(u8, last_str, "weak_count");
                const count = try self.b.atomicLoad(.u64, try self.b.sub(old_ptr, try self.b.constU64(if (weak) 8 else 16)));
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = if (weak) try self.b.sub(count, try self.b.constU64(1)) else count };
            }
            if (std.mem.eql(u8, last_str, "downgrade")) {
                _ = try self.b.atomicRmwAdd(.u64, try self.b.sub(old_ptr, try self.b.constU64(8)), try self.b.constU64(1));
                return .{ .kind = .scalar, .ty = try self.tctx.internWeak(self.gpa, self.tctx.derefType(box_ty)), .val = old_ptr };
            }

            const inner_ty = self.tctx.derefType(box_ty);
            const inner = try self.emitLoadTyped(old_ptr, 0, inner_ty);
            const cloned = try self.emitDeepClone(inner, inner_ty);
            const new_ptr = (try self.boxValue(owner, cloned, box_ty, inner_ty)).val;
            try self.dropValue(.{ .kind = .scalar, .ty = box_ty, .val = old_ptr });
            try self.b.store64(arg.val, new_ptr, 0);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner_ty, true), .val = new_ptr };
        }
        const from_source = std.mem.eql(u8, last_str, "from");
        if ((std.mem.eql(u8, owner, "Box") or std.mem.eql(u8, owner, "Arc") or std.mem.eql(u8, owner, "Rc")) and (from_source or std.mem.eql(u8, last_str, "new")) and args.len == 1) {
            const inner_hint: TypeId = if (builtin_alias != null)
                self.tctx.types.items(.a)[alias_ty]
            else if (from_source and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt)
                try self.resolveTypeSpan(owner_tok + 3, segs.toks[segs.len - 1] - 2)
            else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .box_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            if (from_source) {
                const source_hint = if (inner_hint == typeck.TY_STR)
                    try self.tctx.internRef(self.gpa, inner_hint, false)
                else if (self.tctx.types.items(.tag)[inner_hint] == .slice)
                    try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[inner_hint])
                else
                    typeck.TY_ERROR;
                return self.boxSlice((try lowerArgument(self, args[0], source_hint) orelse return self.poisonVal()), owner, inner_hint);
            }
            const iv = (try lowerArgument(self, args[0], if (self.tctx.types.items(.tag)[inner_hint] == .dyn_trait) typeck.TY_ERROR else inner_hint) orelse return self.poisonVal());
            return self.boxValue(owner, iv, hint_ty, inner_hint);
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "Ipv6Addr") and from_source) {
            const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 16);
            var bytes = try self.lowerExprWithHint(args[0], octets);
            if (bytes.ty == typeck.TY_U128)
                bytes = (try self.integerMethod(bytes, "to_be_bytes", &.{})) orelse return error.UnsupportedConstruct;
            if (bytes.ty != octets or bytes.kind != .agg_ptr) return error.UnsupportedConstruct;
            return self.emitSnapshot(bytes.val, try self.tctx.internIpv6Addr(self.gpa, self.ws));
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "IpAddr") and std.mem.eql(u8, last_str, "V6")) {
            const ip = try self.lowerExpr(args[0]);
            if (@import("stdlib.zig").netOwner(self, ip.ty) != .Ipv6Addr) return error.UnsupportedConstruct;
            // Keep both variants one word wide across tuple and call boundaries.
            const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(16)});
            try self.emitCopyBytes(ptr, ip.val, 16);
            const ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, owner));
            return .{ .kind = .scalar, .ty = ty, .val = try self.b.bitOr(ptr, try self.b.constU64(1 << 63)) };
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "IpAddr") and std.mem.eql(u8, last_str, "V4")) {
            const net = @import("stdlib.zig");
            const ip = try self.lowerExpr(args[0]);
            if (net.netOwner(self, ip.ty) != .Ipv4Addr and ip.ty != typeck.TY_U32) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, owner)), .val = try net.netWord(self, ip, ip.ty) };
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "SocketAddr") and from_source and a.nodes.items(.tag)[args[0]] == .expr_tuple) {
            const net = @import("stdlib.zig");
            const parts = a.extra_data.items[a.nodes.items(.lhs)[args[0]]..a.nodes.items(.rhs)[args[0]]];
            if (parts.len != 2) return error.UnsupportedConstruct;
            return net.socketFromPair(self, parts[0], parts[1]);
        }
        if (std.mem.eql(u8, owner, "Ipv4Addr") and ((args.len == 4 and std.mem.eql(u8, last_str, "new")) or (args.len == 1 and from_source))) return ipv4Call(self, args);
        if (std.mem.eql(u8, owner, "TcpListener") and args.len == 1 and std.mem.eql(u8, last_str, "bind")) return tcpCall(self, args, true);
        if (std.mem.eql(u8, owner, "TcpStream") and ((args.len == 1 and std.mem.eql(u8, last_str, "connect")) or (args.len == 2 and std.mem.eql(u8, last_str, "connect_timeout")))) return tcpCall(self, args, false);
        if (args.len == 1 and std.mem.eql(u8, owner, "UdpSocket") and std.mem.eql(u8, last_str, "bind")) return @import("stdlib.zig").udpBind(self, args);
        if (std.mem.eql(u8, owner, "SystemTime")) {
            if (try @import("stdlib.zig").systemTimeCall(self, last_str, args)) |time| return time;
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "Instant") and std.mem.eql(u8, last_str, "now"))
            return .{ .kind = .scalar, .ty = typeck.TY_INSTANT, .val = try self.nowNanos() };
        if (std.mem.eql(u8, owner, "Duration")) {
            if (try self.durationConstructor(last_str, args)) |duration| return duration;
        }
        if (args.len == 1 and isBorrowedPathConstructor(owner, last_str))
            return self.borrowedConstructor(owner, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (std.mem.eql(u8, owner, "String") or std.mem.eql(u8, owner, "OsString") or std.mem.eql(u8, owner, "PathBuf")) {
            const string = if (std.mem.eql(u8, owner, "String")) try self.tctx.internString(self.gpa) else try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, owner));
            if (std.mem.eql(u8, last_str, "new")) return self.newBuffer(string);
            if (args.len == 1 and std.mem.eql(u8, last_str, "with_capacity")) {
                const cap = (try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal());
                const buf = try self.newBuffer(string);
                _ = try self.reserveVec(buf, typeck.TY_U8, try self.toScalar(cap));
                return buf;
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from")) {
                const input_buf = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                if (input_buf.kind == .agg_ptr and std.mem.eql(u8, owner, "PathBuf")) {
                    const os_ty = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
                    if (input_buf.ty == os_ty) return .{ .kind = .agg_ptr, .ty = string, .val = input_buf.val };
                }
                return self.copyBuffer(string, input_buf);
            }
            if (args.len == 1 and ((std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_unchecked")) or
                (std.mem.eql(u8, owner, "OsString") and std.mem.eql(u8, last_str, "from_vec"))))
            {
                // Only String requires a UTF-8 guarantee. Both conversions move the buffer.
                const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                const vec = (try lowerArgument(self, args[0], bytes_ty) orelse return self.poisonVal());
                if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                return .{ .kind = .agg_ptr, .ty = string, .val = vec.val };
            }
            if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_lossy"))
                return self.lossyUtf8(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
            if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8")) {
                const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                const vec = (try lowerArgument(self, args[0], bytes_ty) orelse return self.poisonVal());
                if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                const bytes = try self.coerceToByteSlice(vec);
                const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
                const slot = try self.emitEntryAlloca(32, 8);
                try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
                // Both variants own the original allocation, including its capacity.
                try self.b.store64(slot, bytes.val, 8);
                try self.b.store64(slot, bytes.len, 16);
                try self.b.store64(slot, try self.b.load64(vec.val, 16), 24);
                const failure = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "std::string::FromUtf8Error"));
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, string, failure), .val = slot };
            }
        }
    }

    const mem_fn: ?[]const u8 = if (imported_fn) |alias|
        if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "mem")) self.ws.interner.get(alias.name) else null
    else
        null;
    const size_of = std.mem.eql(u8, mem_fn orelse last_str, "size_of");
    const align_of = std.mem.eql(u8, mem_fn orelse last_str, "align_of");
    const needs_drop = std.mem.eql(u8, mem_fn orelse last_str, "needs_drop");
    // Only the final path segment supplies generic arguments to the callee.
    const path_tags = self.lexed().tokens.items(.tag);
    const path_turbofish = self.pathTurbofish(segs, path_end);
    const iter_fn: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "iter"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        if (segs.len == 3 and !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") and
            !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core")) break :blk null;
        break :blk if (std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "iter")) last_str else null;
    };
    if (iter_fn) |name| {
        const item_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty)
            self.bufferElem(hint_ty)
        else
            typeck.TY_ERROR;
        if (args.len == 0 and std.mem.eql(u8, name, "empty")) {
            const elem = if (path_turbofish) |span|
                try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
            else
                item_hint;
            const none = try self.emitOptionNone(try self.tctx.internOption(self.gpa, elem));
            return self.iteratorHandle(try self.iteratorSource(none, false) orelse return error.UnsupportedConstruct);
        }
        if (args.len == 1 and std.mem.eql(u8, name, "once")) {
            const single = try self.emitOptionSome((try lowerArgument(self, args[0], item_hint) orelse return self.poisonVal()), typeck.TY_ERROR);
            return self.iteratorHandle(try self.iteratorSource(single, false) orelse return error.UnsupportedConstruct);
        }
        if (args.len == 1 and std.mem.eql(u8, name, "repeat")) {
            const value = (try lowerArgument(self, args[0], item_hint) orelse return self.poisonVal());
            return self.iteratorHandle(.{
                .source = value,
                .builtin = .repeat,
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
        const from_fn = std.mem.eql(u8, name, "from_fn");
        if (args.len == 1 and (from_fn or std.mem.eql(u8, name, "repeat_with"))) {
            const call = self.iterCallable(args[0]);
            // Materialize captures while the mapper's locals are still in scope.
            const source: Val = if (from_fn and a.nodes.items(.tag)[args[0]] == .expr_closure)
                try self.lowerClosureExpr(args[0])
            else
                .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.iteratorHandle(.{
                .source = source,
                .builtin = if (from_fn) .{ .from_fn = call } else .{ .repeat_with = call },
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
    }
    const ptr_path = scoped_owner == null and (segs.len == 2 or (segs.len == 3 and
        (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core") or std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std")))) and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "ptr");
    if (ptr_path and args.len > 0) {
        if (pointerOp(last_str, args.len - 1, false)) |op|
            return self.pointerOperation((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), op, args[1..]);
    }
    if (args.len == 0 and (ptr_path or segs.len == 1) and
        (std.mem.eql(u8, last_str, "null") or std.mem.eql(u8, last_str, "null_mut")))
    {
        const elem = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else switch (self.tctx.types.items(.tag)[hint_ty]) {
            .ptr_mut, .ptr_const => self.tctx.types.items(.a)[hint_ty],
            else => typeck.TY_U8,
        };
        const ty = try self.tctx.internPtr(self.gpa, elem, std.mem.eql(u8, last_str, "null_mut"));
        return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
    }
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, last_str, "parse") and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "str"))
    {
        if (path_turbofish) |span| {
            const target = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            return self.parseValue(target, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        }
    }
    if (args.len == 0 and segs.len >= 2 and std.mem.eql(u8, last_str, "channel") and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mpsc"))
    {
        const elem = if (path_turbofish) |span|
            try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1])
        else blk: {
            for ([_][]const u8{ "$mpsc::Sender", "$mpsc::Receiver" }, 0..) |expected, index| {
                const endpoint = self.tupleField(hint_ty, @intCast(index)) orelse continue;
                const sym = self.tctx.structNameSym(endpoint.ty) orelse continue;
                if (!std.mem.eql(u8, self.ws.interner.get(sym), expected)) continue;
                const candidate = self.tctx.channelElem(endpoint.ty) orelse continue;
                if (!typeHasUnknown(self.tctx, candidate)) break :blk candidate;
            }
            break :blk typeck.TY_ERROR;
        };
        const concrete = if (typeHasUnknown(self.tctx, elem)) try inferChannelElement(self, call_node) else elem;
        if (typeHasUnknown(self.tctx, concrete)) return error.UnsupportedConstruct;
        // The deferred consumer sees the shared Vec header even after reserve
        // relocates its backing storage. The fourth word records receiver drop.
        const queue = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(32)});
        const zero = try self.b.constU64(0);
        for (0..4) |i| try self.b.store64(queue, zero, @intCast(i * 8));
        var ends: [2]Val = undefined;
        for (&ends, [_][]const u8{ "Sender", "Receiver" }) |*end, name| {
            const ty = try self.tctx.channelEndpoint(self.gpa, self.ws, name, concrete);
            end.* = .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
            try self.b.store64(end.val, queue, 0);
        }
        return self.tuplePair(ends[0], ends[1]);
    }
    if (args.len == 1 and std.mem.eql(u8, last_str, "drop") and try self.isMemDrop(segs)) {
        var arg = args[0];
        while (a.nodes.items(.tag)[arg] == .expr_paren) arg = a.nodes.items(.lhs)[arg];
        const value = (try lowerArgument(self, arg, typeck.TY_ERROR) orelse return self.poisonVal());
        if (!self.isTerminated()) {
            // Guard ownership lives in the binding, not its borrowed reference.
            const sym = try self.localPathSym(arg);
            var dropped_guard = false;
            if (sym != .empty) {
                if (self.localIndex(sym)) |index| {
                    for (self.held_locks.items, 0..) |held, i| {
                        if (held.binding == index) {
                            if (held.drop_item != null) dropped_guard = true;
                            try self.releaseGuard(i);
                        }
                    }
                }
            }
            if (!dropped_guard) try self.dropValue(value);
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (args.len == 0 and (size_of or align_of or needs_drop)) {
        if (path_turbofish) |span| {
            const target_ty = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            if (target_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            if (needs_drop) {
                const needed = try @import("stdlib.zig").needsDrop(self, target_ty);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(needed)) };
            }
            const layout = self.tctx.layoutOf(target_ty);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(if (size_of) layout.size else layout.@"align") };
        }
    }

    const SliceCtor = enum { from_raw_parts, from_raw_parts_mut, from_ref, from_mut };
    const slice_ctor: ?SliceCtor = blk: {
        if (imported_fn) |alias| {
            if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "slice")) break :blk null;
            break :blk std.meta.stringToEnum(SliceCtor, self.ws.interner.get(alias.name));
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        const ctor = std.meta.stringToEnum(SliceCtor, last_str) orelse break :blk null;
        const owner = self.importedOwner(segs);
        const module = if (owner) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (!std.mem.eql(u8, module, "slice")) break :blk null;
        if (segs.len == 3 or owner != null) {
            const root_node = if (owner) |alias| self.ws.interner.get(alias.namespace) else self.tokSlice(segs.toks[0]);
            if (!std.mem.eql(u8, root_node, "std") and !std.mem.eql(u8, root_node, "core")) break :blk null;
        } else if (try self.resolveFreeFnItem(segs) != null) break :blk null;
        break :blk ctor;
    };
    if (slice_ctor) |ctor| {
        const raw = ctor == .from_raw_parts or ctor == .from_raw_parts_mut;
        const mut = ctor == .from_mut or ctor == .from_raw_parts_mut;
        if (args.len != @as(usize, if (raw) 2 else 1)) return error.UnsupportedConstruct;
        var data = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
        switch (self.tctx.types.items(.tag)[data.ty]) {
            .ptr_mut => if (!raw) return error.UnsupportedConstruct,
            .ptr_const => if (!raw or mut) return error.UnsupportedConstruct,
            .ref_imm => if (mut) return error.UnsupportedConstruct,
            .ref_mut => {},
            else => return error.UnsupportedConstruct,
        }
        if (isPairType(self.tctx, data.ty)) return error.UnsupportedConstruct;
        if (!raw) {
            if (self.tctx.sliceElemType(hint_ty)) |want_elem| {
                while (self.tctx.derefType(data.ty) != want_elem) {
                    const inner = self.tctx.derefType(data.ty);
                    if (inner >= self.tctx.types.len or self.tctx.types.items(.tag)[inner] != .box_ty) break;
                    data = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[inner], mut), .val = try self.b.load64(try self.toScalar(data), 0) };
                }
            }
        }
        const elem = self.tctx.derefType(data.ty);
        const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mut);
        const len = if (raw) try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal())) else try self.b.constU64(1);
        return .{ .kind = .slice, .ty = ty, .val = try self.toScalar(data), .len = len };
    }

    const utf8_mut = std.mem.eql(u8, last_str, "from_utf8_unchecked_mut");
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "str") and
        (utf8_mut or std.mem.eql(u8, last_str, "from_utf8_unchecked")))
    {
        var bytes = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (self.tctx.sliceElemType(bytes.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
        bytes.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, utf8_mut);
        return bytes;
    }

    if (std.mem.eql(u8, last_str, "from_utf8") and args.len == 1) {
        const bv = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        const detail = try self.b.call(try self.helper(.utf8_error), .u64, &.{ bv.val, bv.len });
        const is_valid = try self.b.cmp(.cmp_eq, detail, try self.b.constU64(std.math.maxInt(u64)));
        const err_ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"));
        const str_ref_ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        const res_ty = try self.tctx.internResult(self.gpa, str_ref_ty, err_ty);
        const slot = try self.emitEntryAlloca(24, 8);
        // Result tag: 0 = Ok, 1 = Err
        const tag_v = try self.b.cmp(.cmp_eq, is_valid, try self.b.constU64(0));
        try self.b.store64(slot, tag_v, 0);
        try self.b.store64(slot, try self.b.select(.u64, is_valid, bv.val, detail), 8);
        try self.b.store64(slot, bv.len, 16);
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }

    if (segs.len >= 2) {
        const ns = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        const layout_array = args.len == 1 and std.mem.eql(u8, last_str, "array");
        if (scoped_owner == null and std.mem.eql(u8, ns, "Layout") and args.len == 2 and std.mem.eql(u8, last_str, "from_size_align")) {
            const bytes = try self.toScalar(try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal());
            const alignment = try self.toScalar(try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal());
            const ty = try self.tctx.internResult(self.gpa, try self.tctx.internAllocLayout(self.gpa, self.ws), typeck.TY_VOID);
            const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
            // For a nonzero power of two, padded size fits isize iff size <= MAX - (align - 1).
            const mask = try self.b.sub(alignment, try self.b.constU64(1));
            const max = try self.b.constU64(std.math.maxInt(i64));
            const bad_mask = try self.b.cmp(.cmp_ne, try self.b.bitAnd(alignment, mask), try self.b.constU64(0));
            const invalid = try self.b.bitOr(bad_mask, try self.b.cmp(.cmp_ult, max, mask));
            const overflow = try self.b.cmp(.cmp_ult, try self.b.sub(max, mask), bytes);
            try self.b.store64(slot, try self.b.bitOr(invalid, overflow), 0);
            try self.b.store64(slot, bytes, 8);
            try self.b.store64(slot, alignment, 16);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (scoped_owner == null and std.mem.eql(u8, ns, "Layout") and
            (layout_array or (args.len == 0 and std.mem.eql(u8, last_str, "new"))))
        {
            const span = path_turbofish orelse return error.UnsupportedConstruct;
            const elem = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(elem);
            const stride = try self.b.constU64(layout.size);
            const alloc_layout = try self.tctx.internAllocLayout(self.gpa, self.ws);
            const ty = if (layout_array) try self.tctx.internResult(self.gpa, alloc_layout, typeck.TY_VOID) else alloc_layout;
            const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
            const off: u32 = if (layout_array) 8 else 0;
            var bytes = stride;
            if (layout_array) {
                const count = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                // Rust limits the padded allocation to isize::MAX. ZST counts are unrestricted.
                const limit: u64 = if (layout.size == 0) std.math.maxInt(u64) else @as(u64, std.math.maxInt(i64)) / layout.size;
                try self.b.store64(slot, try self.b.cmp(.cmp_ult, try self.b.constU64(limit), count), 0);
                bytes = try self.b.mul(count, stride);
            }
            try self.b.store64(slot, bytes, off);
            try self.b.store64(slot, try self.b.constU64(layout.@"align"), off + 8);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        const alloc_ns = scoped_owner == null and std.mem.eql(u8, ns, "alloc") and (segs.len == 2 or
            (segs.len == 3 and (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") or
                std.mem.eql(u8, self.tokSlice(segs.toks[0]), "alloc"))));
        const dealloc = args.len == 2 and std.mem.eql(u8, last_str, "dealloc");
        if (alloc_ns and (dealloc or (args.len == 1 and
            (std.mem.eql(u8, last_str, "alloc") or std.mem.eql(u8, last_str, "alloc_zeroed")))))
        {
            const ptr = if (dealloc) try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())) else undefined;
            const layout = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return self.poisonVal());
            if (layout.kind != .agg_ptr or layout.ty != self.tctx.alloc_layout)
                return error.UnsupportedConstruct;
            const bytes = try self.b.load64(layout.val, 0);
            const alignment = try self.b.load64(layout.val, 8);
            const small_align = try self.b.cmp(.cmp_ule, alignment, try self.b.constU64(16));
            // Slab and large allocations both start on a 16-byte boundary.
            // For stronger alignments reserve one alignment unit and record
            // the original pointer in the last word before the aligned payload.
            const zero = try self.b.constU64(0);
            const word = try self.b.constU64(8);
            const aligned = try self.b.createBlock();
            const done = try self.b.createBlock();
            const result = self.allocVarId();
            const base = if (dealloc) ptr else blk: {
                const padded = try self.b.add(bytes, alignment);
                const size = try self.b.select(.u64, small_align, bytes, padded);
                break :blk try self.b.call(try self.helper(.box_alloc), .ptr, &.{size});
            };
            try self.b.writeVar(result, self.b.current_block, base);
            try self.b.branch(small_align, done, aligned);
            self.b.switchToBlock(aligned);
            try self.b.sealBlock(aligned);
            if (dealloc) {
                try self.b.writeVar(result, aligned, try self.b.load64(try self.b.sub(base, word), 0));
            } else {
                const mask = try self.b.sub(zero, alignment);
                const payload = try self.b.bitAnd(try self.b.add(base, alignment), mask);
                try self.b.store64(try self.b.sub(payload, word), base, 0);
                try self.b.writeVar(result, aligned, payload);
            }
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            const data = try self.b.readVar(result, done);
            if (dealloc) {
                _ = try self.b.call(try self.helper(.box_free), .void, &.{data});
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, typeck.TY_U8, true), .val = data };
        }
        if (alloc_ns and args.len == 1 and std.mem.eql(u8, last_str, "handle_alloc_error")) {
            _ = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, ns, "process") and std.mem.eql(u8, last_str, "exit")) {
            const status = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return self.poisonVal());
            try emitExit(&self.b, self.opts, self.abi.ssa_ret_type, status.val);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, last_str, "lock")) {
            inline for (standard_streams) |stream| {
                if (std.mem.eql(u8, ns, @tagName(stream.handle))) {
                    const input = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                    if (self.tctx.hostType(stream.handle) != self.tctx.derefAll(input.ty)) return error.UnsupportedConstruct;
                    return self.lockStream(input, stream.guard);
                }
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, ns, "BufReader") or std.mem.eql(u8, ns, "BufWriter")) and
            ((args.len == 1 and std.mem.eql(u8, last_str, "new")) or (args.len == 2 and std.mem.eql(u8, last_str, "with_capacity"))))
        {
            if (std.mem.eql(u8, ns, "BufReader")) return self.newBufReader(args);
            const capacity = if (args.len == 2) (try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()).val else try self.b.constU64(8192);
            const inner = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return self.poisonVal());
            const ty = try self.tctx.internBufWriter(self.gpa, self.ws, inner.ty);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, try self.b.call(try self.helper(.box_alloc), .ptr, &.{capacity}), 0);
            try self.b.store64(slot, try self.b.constU64(0), 8);
            try self.b.store64(slot, capacity, 16);
            try self.emitStoreTyped(slot, 24, inner.ty, inner);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len > 0 and (std.mem.eql(u8, ns, "Read") or std.mem.eql(u8, ns, "BufRead") or std.mem.eql(u8, ns, "BufReader") or std.mem.eql(u8, ns, "Take")) and
            (std.meta.stringToEnum(ReadOp, last_str) != null or std.meta.stringToEnum(ReaderAdapterOp, last_str) != null or
                std.mem.eql(u8, last_str, "lines") or std.mem.eql(u8, last_str, "get_ref") or std.mem.eql(u8, last_str, "get_mut") or std.mem.eql(u8, last_str, "into_inner")))
        {
            const reader = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            if (try self.readerMethod(reader, null, last_str, args[1..])) |value| return value;
            if (args.len == 2 and (std.mem.eql(u8, last_str, "read") or std.mem.eql(u8, last_str, "read_to_end")))
                return self.lowerFdRead(reader, args[1], std.mem.eql(u8, last_str, "read_to_end"));
            return error.UnsupportedConstruct;
        }
        if (scoped_owner == null and args.len == 1) {
            const file = std.mem.eql(u8, ns, "File");
            const owned = std.mem.eql(u8, ns, "OwnedFd");
            const from_raw = std.mem.eql(u8, ns, "FromRawFd");
            if ((file or owned or from_raw) and std.mem.eql(u8, last_str, "from_raw_fd")) {
                const descriptor = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return self.poisonVal());
                const kind: resolve.HostType = if (owned or (from_raw and self.tctx.hostType(.OwnedFd) == hint_ty)) .OwnedFd else .File;
                return self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, kind), try self.toScalar(descriptor));
            }
            if (file and std.mem.eql(u8, last_str, "from")) {
                const source = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                if (self.tctx.hostType(.OwnedFd) != source.ty) return error.UnsupportedConstruct;
                return self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, .File), try self.b.load32(source.val, 0));
            }
            if (std.meta.stringToEnum(FdMethod, last_str)) |method| {
                const trait: []const u8 = switch (method) {
                    .as_fd => "AsFd",
                    .as_raw_fd => "AsRawFd",
                    .into_raw_fd => "IntoRawFd",
                    .try_clone_to_owned => "BorrowedFd",
                };
                if (std.mem.eql(u8, ns, trait) or file or owned or std.mem.eql(u8, ns, "BorrowedFd")) {
                    if (try self.fsMethod((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), last_str, &.{})) |value| return value;
                    return error.UnsupportedConstruct;
                }
            }
        }
        if (scoped_owner == null and args.len == 0 and
            ((std.mem.eql(u8, ns, "OpenOptions") and std.mem.eql(u8, last_str, "new")) or
                (std.mem.eql(u8, ns, "File") and std.mem.eql(u8, last_str, "options"))))
            return self.newOpenOptions();
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, ns, "File")) {
            if (std.mem.eql(u8, last_str, "create_new"))
                return self.openFile(args[0], try self.b.constU64(0xa02), try self.b.constU64(0o666));
            const create = std.mem.eql(u8, last_str, "create");
            if (create or std.mem.eql(u8, last_str, "open"))
                return self.openFile(args[0], try self.b.constU64(if (create) 0x601 else 0), try self.b.constU64(0o666));
        }
        if (args.len == 1 and (std.mem.eql(u8, ns, "Metadata") or std.mem.eql(u8, ns, "MetadataExt") or
            (scoped_owner == null and std.mem.eql(u8, ns, "File") and std.mem.eql(u8, last_str, "metadata"))))
        {
            if (try self.fsMethod((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), last_str, &.{})) |value| return value;
            return unknownFunction(self, call_node, segs);
        }
        if (args.len == 0 and std.mem.eql(u8, ns, "process") and std.mem.eql(u8, last_str, "id"))
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.syscall(20, &.{}) };
        if (std.mem.eql(u8, ns, "fs")) {
            const fs = @import("stdlib.zig");
            if (args.len == 1 and std.mem.eql(u8, last_str, "remove_dir_all")) {
                const path = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                return removeDirAll(self, try self.coerceToByteSlice(path));
            }
            if (std.meta.stringToEnum(fs.PathMutation, last_str)) |op| {
                if (args.len != @as(usize, if (op == .rename) 2 else 1)) return unknownFunction(self, call_node, segs);
                var paths: [2]Val = undefined;
                for (args, 0..) |arg, i| paths[i] = try self.coerceToByteSlice(try lowerArgument(self, arg, typeck.TY_ERROR) orelse return self.poisonVal());
                return fs.mutatePaths(self, op, paths[0..args.len]);
            }
            const directory = std.mem.eql(u8, last_str, "read_dir");
            const link = std.mem.eql(u8, last_str, "symlink_metadata");
            const canonical = std.mem.eql(u8, last_str, "canonicalize");
            if (args.len == 1 and (directory or link or canonical or std.mem.eql(u8, last_str, "metadata"))) {
                return self.fsQuery(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), if (directory) .fs_read_dir else if (link) .fs_symlink_metadata else if (canonical) .fs_canonicalize else .fs_metadata);
            }
            const as_string = std.mem.eql(u8, last_str, "read_to_string");
            if (args.len == 1 and (as_string or std.mem.eql(u8, last_str, "read"))) {
                return self.lowerFsRead(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), as_string);
            }
            if (args.len == 2 and std.mem.eql(u8, last_str, "write")) {
                const path = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
                return self.lowerWrite(path, try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal())));
            }
        }
        if (std.mem.eql(u8, ns, "io")) {
            if (args.len == 1 and std.mem.eql(u8, last_str, "read_to_string"))
                return self.readString((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            if (args.len == 2 and std.mem.eql(u8, last_str, "copy")) {
                const reader = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                return self.transferBytes(reader, .{ .writer = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()) });
            }
        }
        if (std.mem.eql(u8, ns, "io") and args.len == 1 and std.mem.eql(u8, last_str, "repeat")) {
            const byte = (try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal());
            const ty = try self.tctx.internIoAdapter(self.gpa, self.ws, .Repeat);
            const slot = try self.emitEntryAlloca(1, 1);
            try self.emitStoreTyped(slot, 0, typeck.TY_U8, byte);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len == 0 and std.mem.eql(u8, ns, "io")) {
            if (std.mem.eql(u8, last_str, "empty"))
                return self.literalBytes("", try self.tctx.internIoAdapter(self.gpa, self.ws, .Empty));
            if (std.mem.eql(u8, last_str, "sink"))
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internIoAdapter(self.gpa, self.ws, .Sink), .val = try self.emitEntryAlloca(1, 1) };

            inline for (standard_streams) |stream| {
                if (std.mem.eql(u8, last_str, stream.name)) {
                    const slot = try self.emitEntryAlloca(8, 8);
                    try self.b.store64(slot, try self.b.constU64(stream.fd), 0);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, stream.handle), .val = slot };
                }
            }
        }
        if (std.mem.eql(u8, ns, "env")) {
            if (args.len == 0 and std.mem.eql(u8, last_str, "home_dir")) return self.envDir(.home);
            if (args.len == 0 and std.mem.eql(u8, last_str, "temp_dir")) return self.envDir(.temp);
            if (args.len == 1 and std.mem.eql(u8, last_str, "split_paths")) {
                var paths = try self.coerceToByteSlice(try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
                paths.ty = typeck.TY_SLICE_U8;
                var spec = (try self.iteratorSource(paths, false)) orelse return error.UnsupportedConstruct;
                spec.mode = .{ .split = .{
                    .pred = self.iterCallable(parser.null_node),
                    .delimiter = try self.b.constU64(':'),
                    .done = try self.iteratorCounter(),
                    .kind = .plain,
                    .yield_path_buf = true,
                } };
                return self.iteratorHandle(spec);
            }
            const os = std.mem.eql(u8, last_str, "var_os");
            if (args.len == 1 and (os or std.mem.eql(u8, last_str, "var")))
                return self.envVar(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), os);
            if (args.len == 0 and std.mem.eql(u8, last_str, "current_dir"))
                return self.fsQuery(try self.literalBytes(".", typeck.TY_SLICE_U8), .fs_canonicalize);
            if (args.len == 0 and std.mem.eql(u8, last_str, "current_exe")) {
                const g = try self.b.globalAddr(0);
                const argc = try self.b.load64(g, 0);
                const argv = try self.b.load64(g, 8);
                const iter = try self.ioObject(&self.out.args_iter_ty, "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
                const opt = try self.emitEntryAlloca(32, 8);
                _ = try self.b.call(try self.helper(.args_next), .void, &.{ opt, iter.val });
                const has = try self.b.load64(opt, 0);
                const zero = try self.b.constU64(0);
                const ptr = try self.b.select(.u64, has, try self.b.load64(opt, 8), zero);
                const len = try self.b.select(.u64, has, try self.b.load64(opt, 16), zero);
                return self.fsQuery(.{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len }, .fs_canonicalize);
            }
        }
        const os_args = std.mem.eql(u8, last_str, "args_os");
        if (args.len == 0 and std.mem.eql(u8, ns, "env") and (os_args or std.mem.eql(u8, last_str, "args"))) {
            const g = try self.b.globalAddr(0);
            const argc = try self.b.load64(g, 0);
            const argv = try self.b.load64(g, 8);
            return self.ioObject(if (os_args) &self.out.args_os_iter_ty else &self.out.args_iter_ty, if (os_args) "__ArgsOs" else "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
        }
    }

    const scans = @import("stdlib.zig");
    if (std.meta.stringToEnum(scans.ByteScan, last_str)) |op| scan: {
        if (args.len != op.arity() or try self.resolveFreeFnItem(segs) != null) break :scan;
        const ns = if (segs.len > 1) self.tokSlice(segs.toks[segs.len - 2]) else "";
        switch (op) {
            .likely, .unlikely => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "intrinsics") and !std.mem.eql(u8, ns, "hint")) break :scan;
                return try lowerArgument(self, args[0], typeck.TY_BOOL) orelse return self.poisonVal();
            },
            .fast_utf8_valid_up_to, .ascii_valid_impl, .ascii_to_ascii_impl, .ascii_to_basic_latin_impl, .basic_latin_to_ascii_impl => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "ascii") and !std.mem.eql(u8, ns, "utf_8")) break :scan;
                const input = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                if (op == .fast_utf8_valid_up_to) {
                    const bytes = try self.coerceToByteSlice(input);
                    const slot = try self.emitEntryAlloca(16, 8);
                    const validate = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const short = try self.b.cmp(.cmp_ult, bytes.len, try self.b.constU64(64));
                    try self.b.store64(slot, try self.b.constU64(0), 0);
                    try self.b.branch(short, done, validate);
                    self.b.switchToBlock(validate);
                    try self.b.sealBlock(validate);
                    const detail = try self.b.call(try self.helper(.utf8_error), .u64, &.{ bytes.val, bytes.len });
                    const valid = try self.b.cmp(.cmp_eq, detail, try self.b.constU64(std.math.maxInt(u64)));
                    const prefix = try self.b.lsr(detail, try self.b.constU64(2));
                    try self.b.store64(slot, try self.b.constU64(1), 0);
                    try self.b.store64(slot, try self.b.select(.u64, valid, bytes.len, prefix), 8);
                    try self.b.jump(done);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
                }
                const src = try self.coerceToByteSlice(input);
                const dst = if (args.len == 2) try self.coerceToByteSlice(try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()) else null;
                return scans.scanBytes(self, op, src, dst, &.{});
            },
            .memchr, .memchr_iter, .memchr2, .memchr3, .memrchr, .memrchr2, .memrchr3 => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "memchr")) break :scan;
                var needles: [3]ValueId = undefined;
                const count = args.len - 1;
                for (args[0..count], 0..) |arg, i| needles[i] = try self.toScalar(try lowerArgument(self, arg, typeck.TY_U8) orelse return self.poisonVal());
                const hay = try self.coerceToByteSlice(try lowerArgument(self, args[count], typeck.TY_ERROR) orelse return self.poisonVal());
                if (op == .memchr_iter) return self.ioObject(&self.out.byte_matches_ty, "__ByteMatches", &.{ "ptr", "needle", "len" }, &.{ hay.val, needles[0], hay.len });
                if (count == 1) return self.bytePosition(hay, needles[0], op == .memrchr);
                return scans.scanBytes(self, op, hay, null, needles[0..count]);
            },
        }
    }

    // 6. Built-in SFI 4 GiB `uxtw` memory intrinsics
    if (std.mem.eql(u8, last_str, "sfi_load8") and args.len == 1) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.sfiLoad8(idx) };
    }
    if (std.mem.eql(u8, last_str, "sfi_store8") and args.len == 2) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        const val = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
        try self.b.sfiStore8(idx, val);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (std.mem.eql(u8, last_str, "sfi_load64") and args.len == 1) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.sfiLoad64(idx) };
    }
    if (std.mem.eql(u8, last_str, "sfi_store64") and args.len == 2) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        const val = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
        try self.b.sfiStore64(idx, val);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (std.mem.eql(u8, last_str, "blaze_syscall") and args.len >= 1) {
        const num_txt = self.tokSlice(self.ast().nodes.items(.main_tok)[args[0]]);
        const sys_num: u32 = @intCast(typeck.parseRustInt(num_txt) orelse 1);
        var sargs: [6]ValueId = undefined;
        const n_sargs = @min(args.len - 1, 6);
        for (0..n_sargs) |si| {
            sargs[si] = try self.toScalar((try lowerArgument(self, args[si + 1], typeck.TY_ERROR) orelse return self.poisonVal()));
        }
        const rv = try self.b.syscall(sys_num, sargs[0..n_sargs]);
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = rv };
    }

    if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "from_str_radix")) {
        if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
            if (self.tctx.isInt(pty) and !self.tctx.isInt128(pty)) {
                const input = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
                return self.parseInteger(pty, input, try self.toScalar((try lowerArgument(self, args[1], typeck.TY_U32) orelse return self.poisonVal())));
            }
        }
    }

    // Use the same lowering for u128::checked_mul(a, b) and a.checked_mul(b).
    if (segs.len >= 2 and (args.len == 2 or (args.len == 1 and
        (std.mem.eql(u8, last_str, "to_le_bytes") or std.mem.eql(u8, last_str, "to_be_bytes") or std.mem.eql(u8, last_str, "to_ne_bytes")))))
    {
        if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
            if (self.tctx.isInt128(pty)) {
                const lhs = try self.widen((try lowerArgument(self, args[0], pty) orelse return self.poisonVal()), pty);
                return (try self.integerMethod(lhs, last_str, args[1..])) orelse error.UnsupportedConstruct;
            }
        }
    }

    // 7. Built-in `usize::from(x)` / `u64::from(x)` / `i64::from(x)` & `from_le_bytes` / `from_be_bytes`!
    if (segs.len >= 2 and args.len == 1) {
        const ty_name = self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, ty_name, "ExitCode") and std.mem.eql(u8, last_str, "from"))
            return self.convertPrimitive((try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal()), typeck.TY_U8);
        const unchecked_char = std.mem.eql(u8, last_str, "from_u32_unchecked");
        const try_char = std.mem.eql(u8, last_str, "try_from");
        if (std.mem.eql(u8, ty_name, "char") and (unchecked_char or try_char or std.mem.eql(u8, last_str, "from_u32"))) {
            const cp = (try lowerArgument(self, args[0], typeck.TY_U32) orelse return self.poisonVal());
            return self.charFromCodePoint(cp, unchecked_char, try_char);
        }
        if (std.mem.eql(u8, ty_name, "char") and std.mem.eql(u8, last_str, "from")) {
            const source = (try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal());
            if (source.ty != typeck.TY_U8 and source.ty != typeck.TY_CHAR) return error.UnsupportedConstruct;
            return self.convertPrimitive(source, typeck.TY_CHAR);
        }
        const prim_ty: ?TypeId = primitiveFromName(ty_name) orelse blk: {
            const owner_sym = try self.ws.interner.intern(self.gpa, ty_name);
            const resolved = if (alias_ty != typeck.TY_ERROR) alias_ty else try self.associatedOwner(segs, owner_sym);
            break :blk if (resolved < self.tctx.types.len and (self.tctx.isInt(resolved) or self.tctx.isFloat(resolved) or resolved == typeck.TY_BOOL)) resolved else null;
        };
        if (prim_ty) |pty| {
            if (self.tctx.isInt(pty)) {
                const method = if (std.mem.eql(u8, last_str, "from_le")) "to_le" else if (std.mem.eql(u8, last_str, "from_be")) "to_be" else last_str;
                if (std.meta.stringToEnum(IntEndian, method) != null) {
                    const value = (try lowerArgument(self, args[0], pty) orelse return self.poisonVal());
                    if (value.ty != pty) return error.UnsupportedConstruct;
                    return (try self.integerMethod(value, method, &.{})) orelse error.UnsupportedConstruct;
                }
            }
            if (self.tctx.isFloat(pty)) {
                if (std.mem.eql(u8, last_str, "from_bits")) {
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
            if (std.mem.eql(u8, last_str, "from")) return self.convertPrimitive((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), pty);
            if (self.tctx.isInt(pty) and std.mem.eql(u8, last_str, "try_from"))
                return self.tryFromInteger((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), pty);
            const is_le = std.mem.eql(u8, last_str, "from_le_bytes") or std.mem.eql(u8, last_str, "from_ne_bytes");
            const is_be = std.mem.eql(u8, last_str, "from_be_bytes");
            if (is_le or is_be) {
                const n_bytes = self.tctx.layoutOf(pty).size;
                const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
                const arr_v = (try lowerArgument(self, args[0], arr_ty) orelse return self.poisonVal());
                const ptr = try self.toScalar(arr_v);
                if (self.tctx.isInt128(pty)) {
                    var lo = try self.b.constU64(0);
                    var hi = try self.b.constU64(0);
                    var bi: u32 = 0;
                    while (bi < 16) : (bi += 1) {
                        const byte_v = try self.b.load8(ptr, bi);
                        const logical = if (is_le) bi else 15 - bi;
                        const shift_amt: u64 = @as(u64, logical & 7) * 8;
                        const shifted = if (shift_amt == 0) byte_v else try self.b.shl(byte_v, try self.b.constU64(shift_amt));
                        if (logical < 8) lo = try self.b.bitOr(lo, shifted) else hi = try self.b.bitOr(hi, shifted);
                    }
                    return pair128(pty, lo, hi);
                }
                var acc = try self.b.constU64(0);
                var bi: u32 = 0;
                while (bi < n_bytes) : (bi += 1) {
                    const byte_v = try self.b.load8(ptr, bi);
                    const shift_amt: u64 = if (is_le) @as(u64, bi) * 8 else @as(u64, n_bytes - 1 - bi) * 8;
                    const shifted = if (shift_amt == 0) byte_v else try self.b.shl(byte_v, try self.b.constU64(shift_amt));
                    acc = try self.b.bitOr(acc, shifted);
                }
                if (self.tctx.isSigned(pty)) acc = try self.signExtendFromType(acc, pty);
                return .{ .kind = .scalar, .ty = pty, .val = acc };
            }
        }
    }

    if (args.len == 1 and std.mem.eql(u8, last_str, "Wrapping") and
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
        const from = std.mem.eql(u8, last_str, "try_from");
        const into = std.mem.eql(u8, last_str, "try_into");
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
            }
        }
        if (trait_path.len >= 2) {
            const owner = if (qualified) try self.scopedOwner(trait_path) else scoped_owner;
            const is_trait = if (owner) |id| self.res.items.items(.kind)[id] == .trait_def else true;
            const name = self.tokSlice(trait_path.toks[trait_path.len - 2]);
            const trait = if (owner) |id| self.res.items.items(.name)[id] else try self.ws.interner.intern(self.gpa, name);
            const method = try self.ws.interner.intern(self.gpa, last_str);
            const decl = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = method });
            if (owner == null and !qualified and args.len == 2 and std.mem.eql(u8, name, "PartialEq") and std.mem.eql(u8, last_str, "eq")) {
                const left = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
                const right = try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal();
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.emitGenericEq(left, right) };
            }
            const write_all = args.len == 2 and self.explicitStdOwner(trait_path) and
                std.mem.eql(u8, name, "Write") and std.mem.eql(u8, last_str, "write_all");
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
                    if ((tag == .result_ty and tags[leaf + 3] == .comma and std.mem.eql(u8, head, "Result")) or
                        (tag == .option_ty and tags[leaf + 3] == .gt and std.mem.eql(u8, head, "Option")))
                        qualified_ty = self.tctx.types.items(.a)[hint_ty];
                }
            }
            if (is_trait and qualified_ty != typeck.TY_ERROR and decl != null and !self.takesReceiver(decl.?)) {
                const symbol = self.concreteOwner(qualified_ty, .empty);
                const item = try @import("traits.zig").arrayMethod(self, qualified_ty, trait, method) orelse self.traitMethodOrDefault(qualified_ty, symbol, trait, method) orelse return unknownFunction(self, call_node, segs);
                return self.emitGenericItemCall(item, qualified_ty, null, args, path_turbofish, hint_ty);
            }
            if (args.len != 0 and is_trait and (write_all or (decl != null and self.takesReceiver(decl.?)))) {
                const recv = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                const ty = self.tctx.derefAll(recv.ty);
                const symbol = self.concreteOwner(ty, .empty);
                if (try @import("traits.zig").arrayMethod(self, ty, trait, method) orelse self.traitMethodOrDefault(ty, symbol, trait, method)) |item|
                    return self.emitGenericItemCall(item, ty, recv, args[1..], path_turbofish, hint_ty);
                if (write_all) {
                    if (try self.collectionMethod(args[0], recv, last_str, args[1..])) |value| return value;
                    const data = try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
                    return self.emitWriterAll(recv, data, .bytes);
                }
                return unknownFunction(self, call_node, segs);
            }
        }
    }

    // 10. Associated function call `Type::method(args...)` / `Self::method(args...)`!
    if (segs.len >= 2) {
        const owner_str = self.tokSlice(segs.toks[segs.len - 2]);
        const owner_sym = try self.ws.interner.intern(self.gpa, owner_str);
        const meth_sym = try self.ws.interner.intern(self.gpa, last_str);
        if (owner_sym != .empty) {
            const owner_ty = if (alias_ty != typeck.TY_ERROR) alias_ty else try self.associatedOwner(segs, owner_sym);
            const call = PathCall{ .len = args.len, .first_node = if (args.len == 0) null else args[0] };
            const resolved_method = try self.pathMethod(segs, owner_ty, owner_sym, meth_sym, call);
            if (resolved_method orelse try localBuiltinMethod(self, segs, owner_ty, owner_sym, meth_sym)) |method| {
                const meth_item = method.item;
                // The method map stores only one item per name. Resolve overloaded
                // From implementations against the actual argument, evaluated once.
                if (args.len == 1 and std.mem.eql(u8, last_str, "from") and owner_ty != typeck.TY_ERROR) {
                    var count: usize = 0;
                    var is_from_impl = false;
                    for (self.res.from_methods.items) |conversion| {
                        const item = conversion.item;
                        if (self.res.items.items(.owner_type)[item] != self.res.items.items(.owner_type)[meth_item]) continue;
                        count += 1;
                        if (item == meth_item) is_from_impl = true;
                    }
                    const owner_item = receiverItem(self.tctx, owner_ty);
                    const infer_target = is_from_impl and owner_item != NONE and
                        segs.toks[segs.len - 1] == segs.toks[segs.len - 2] + 2 and
                        self.instantiatedOwner(owner_item, owner_ty) == null and
                        (try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[owner_item], self.res.items.items(.ast_node)[owner_item])).len != 0;
                    const implementation = self.res.items.items(.impl_node)[meth_item];
                    const generic_source = is_from_impl and implementation != parser.null_node and
                        (try typeck.extractImplGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[meth_item], implementation)).len != 0;
                    if (is_from_impl and (count > 1 or infer_target or generic_source)) {
                        const source = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                        const hinted = if (infer_target) self.instantiatedOwner(owner_item, hint_ty) else null;
                        const infer_item = if (infer_target and hinted == null) owner_item else null;
                        const symbol = self.res.items.items(.owner_type)[meth_item];
                        return try self.callFromImpl(symbol, hinted orelse owner_ty, source, infer_item) orelse unknownFunction(self, call_node, segs);
                    }
                }
                return self.emitGenericItemCall(meth_item, method.ty, null, args, path_turbofish, hint_ty);
            }
            if (args.len == 0 and std.mem.eql(u8, last_str, "default")) {
                // Resolve the owner just like a field type, preserving
                // scoped imports and explicit generic arguments.
                const default_owner_ty = if (segs.len == 2 and std.mem.eql(u8, owner_str, "Self"))
                    self.self_ty
                else
                    try self.resolveTypeSpan(segs.toks[0], segs.toks[segs.len - 1] - 1);
                if (segs.toks[segs.len - 2] + 2 == segs.toks[segs.len - 1] and hint_ty < self.tctx.types.len and
                    self.tctx.types.items(.tag)[default_owner_ty] == self.tctx.types.items(.tag)[hint_ty] and
                    (std.mem.eql(u8, owner_str, "Vec") or std.mem.eql(u8, owner_str, "Option")))
                    return self.emitDefaultValue(hint_ty);
                if (default_owner_ty != typeck.TY_ERROR) return self.emitDefaultValue(default_owner_ty);
            }
        }
    }

    // 11. Free function call (scoped via `use` imports first, then module/crate path, then global `fn_map`)!
    if (try self.resolveFreeFnItem(segs)) |fn_item| {
        return self.emitGenericItemCall(fn_item, typeck.TY_ERROR, null, args, path_turbofish, hint_ty);
    }
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym) == null and self.lookupScopedConst(sym) == null) {
            if (self.lookupScopedEnumVariant(sym)) |found| return self.lowerVariantCall(found.enum_ty, found.vloc, args);
        }
    }

    // A local callable, tuple constructor or variant named B takes
    // precedence over the unqualified bstr helper.
    if (args.len == 1 and std.mem.eql(u8, last_str, "B")) {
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
    if (args.len == 1 and std.mem.eql(u8, last_str, "transmute") and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem")))
    {
        var src_ty: TypeId = typeck.TY_ERROR;
        var dst_ty = hint_ty;
        if (path_turbofish) |tf| {
            var cursor = tf[0];
            const first = typeck.nextGenericArg(path_tags, &cursor, tf[1]) orelse return error.UnsupportedConstruct;
            const target = if (typeck.nextGenericArg(path_tags, &cursor, tf[1])) |second| blk: {
                if (cursor < tf[1]) return error.UnsupportedConstruct;
                src_ty = try self.resolveTypeSpan(first[0], first[1]);
                break :blk second;
            } else first;
            if (!std.mem.eql(u8, self.tokSlice(target[0]), "_"))
                dst_ty = try self.resolveTypeSpan(target[0], target[1]);
        }
        if (dst_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const val = (try lowerArgument(self, args[0], src_ty) orelse return self.poisonVal());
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
    const is_swap = std.mem.eql(u8, last_str, "swap");
    if (args.len == 2 and (is_swap or std.mem.eql(u8, last_str, "replace")) and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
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
    if (args.len == 1 and std.mem.eql(u8, last_str, "take") and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
        const dst = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
        if (self.tctx.types.items(.tag)[dst.ty] != .ref_mut or dst.kind != .scalar) return error.UnsupportedConstruct;
        const inner = self.tctx.types.items(.a)[dst.ty];
        const old = try self.emitSnapshot(dst.val, inner);
        const def = try self.emitDefaultValue(inner);
        try self.emitStoreTyped(dst.val, 0, inner, def);
        return old;
    }
    if (args.len == 1 and std.mem.eql(u8, last_str, "forget") and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
        const forgotten = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        try self.consumeLocal(args[0], .forget);
        // A projected File aliases its parent slot. Invalidate just that field.
        if (forgotten.kind == .agg_ptr and self.tctx.hostType(.File) == forgotten.ty)
            try self.b.store64(forgotten.val, try self.b.constU64(std.math.maxInt(u64)), 0);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (args.len == 2 and (std.mem.eql(u8, last_str, "min") or std.mem.eql(u8, last_str, "max")) and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "cmp")))
    {
        const lhs = (try lowerArgument(self, args[0], hint_ty) orelse return self.poisonVal());
        const rhs = (try lowerArgument(self, args[1], if (hint_ty != typeck.TY_ERROR) hint_ty else lhs.ty) orelse return self.poisonVal());
        return self.selectExtremum(lhs, rhs, std.mem.eql(u8, last_str, "min"));
    }
    if (self.opts.print_error) {
        std.debug.print("  -> unknown call: {s} (segs={d}) in {s}\n", .{ last_str, segs.len, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
    }
    return unknownFunction(self, call_node, segs);
}

pub fn isConversion(owner: []const u8, name: []const u8) bool {
    return (std.mem.eql(u8, owner, "From") and std.mem.eql(u8, name, "from")) or
        (std.mem.eql(u8, owner, "Into") and std.mem.eql(u8, name, "into"));
}

fn convertArray(self: *FnLowerer, node: NodeIndex, target: TypeId, array: TypeId) anyerror!Val {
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
    if (hint_ty == typeck.TY_ERROR or hint_ty >= self.tctx.types.len or hint_ty == recv.ty) return recv;
    if (self.tctx.types.items(.tag)[hint_ty] == .cow_ty) return self.cowFrom(recv, hint_ty);
    const deref_ty = self.tctx.derefAll(recv.ty);
    const htag = self.tctx.types.items(.tag)[hint_ty];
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
    const target: ?SymId = switch (htag) {
        .vec_ty => if (self.tctx.types.items(.b)[hint_ty] == 0) self.ws.interner.lookup("Vec") else null,
        .string_ty => self.ws.interner.lookup("String"),
        .box_ty => self.ws.interner.lookup(if (self.tctx.types.items(.b)[hint_ty] == 0) "Box" else "Arc"),
        else => self.tctx.structNameSym(hint_ty),
    };
    if (target) |target_sym| {
        if (try self.callFromImpl(target_sym, hint_ty, recv, null)) |converted| return converted;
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

pub fn callFromImpl(self: *FnLowerer, target_sym: SymId, target_ty: TypeId, recv: Val, infer_item: ?ItemId) anyerror!?Val {
    const recv_is_str = self.tctx.derefAll(recv.ty) == typeck.TY_STR;
    var best: ?PathMethod = null;
    var source_args: [4]TypeId = @splat(typeck.TY_ERROR);
    var exact = false;
    for (self.res.from_methods.items) |conversion| {
        const from_item = conversion.item;
        if (self.res.items.items(.owner_type)[from_item] != target_sym) continue;
        // Resolve the impl head before substituting Self. Both io::Error and
        // the caller's Error may implement From for the same source.
        const fi = self.res.items.items(.file_id)[from_item];
        const sig = self.tctx.fn_sigs.get(from_item) orelse continue;
        if (sig.param_len != 1) continue;
        const implementation = self.res.items.items(.impl_node)[from_item];
        const generics = try typeck.extractImplGenericParams(self.gpa, self.ws, fi, implementation);
        var inferred: [4]TypeId = @splat(typeck.TY_ERROR);
        var bindings = typeck.TypeSubst{};
        bindings.setItemScope(self.res, from_item);
        if (generics.len != 0) {
            // Impl parameters may differ in name and order from the target's.
            // Infer them before resolving Self, then validate the full signature.
            if (infer_item == null)
                inferCallType(self.tctx, generics, &inferred, sig.owner_type_id, target_ty, false);
            try self.inferSourceType(generics, &inferred, self.tctx.fnSigParams(sig)[0].ty, recv.ty, false);
            for (generics.syms[0..generics.len]) |sym| {
                const slot = genericIndex(generics, sym) orelse break;
                if (inferred[slot] == typeck.TY_ERROR) break;
                bindings.add(sym, inferred[slot]);
            }
            if (bindings.len != generics.len) continue;
        }
        const declared = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, conversion.target, &bindings);
        // An omitted argument list constrains the declaration, leaving
        // the source parameter to select the concrete specialization.
        if (infer_item) |item| {
            if (self.instantiatedOwner(item, declared) == null) continue;
        } else if (declared != target_ty) continue;
        const fspec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, from_item, declared, inferred, @splat(0), true);
        if (fspec.param_len != 1) continue;
        const pty = fspec.params[0].ty;
        if (pty == recv.ty) {
            if (exact) return error.UnknownFunction;
            source_args = inferred;
            best = .{ .item = from_item, .ty = declared };
            if (infer_item == null) break;
            exact = true;
            continue;
        }
        if (!exact and self.tctx.types.items(.tag)[pty] == .ref_imm and
            self.tctx.types.items(.tag)[recv.ty] == .ref_mut and
            self.tctx.derefType(pty) == self.tctx.derefType(recv.ty))
        {
            source_args = inferred;
            best = .{ .item = from_item, .ty = declared };
            continue;
        }
        if (best == null and ((self.tctx.derefAll(pty) == typeck.TY_STR and recv_is_str) or
            (self.tctx.isInt(pty) and self.tctx.isInt(recv.ty))))
        {
            source_args = inferred;
            best = .{ .item = from_item, .ty = declared };
        }
    }
    if (best) |method| {
        const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, method.item, method.ty, source_args);
        const eval_recv = if (self.tctx.isInt(self.out.fn_specs.items[callee_id].params[0].ty) and self.tctx.isInt(recv.ty))
            Val{ .kind = .scalar, .ty = self.out.fn_specs.items[callee_id].params[0].ty, .val = try self.toScalar(recv) }
        else
            recv;
        return try self.emitPreEvaluatedCall(callee_id, null, &.{eval_recv});
    }
    return null;
}

pub fn lowerVariantCall(self: *FnLowerer, ty: TypeId, loc: typeck.EnumVariantLoc, args: []const NodeIndex) anyerror!Val {
    var values: [max_params]Val = undefined;
    if (args.len != loc.payload_tys.len or args.len > values.len) return error.UnsupportedConstruct;
    for (args, loc.payload_tys, 0..) |arg, pt, i| values[i] = try lowerArgument(self, arg, pt) orelse return self.poisonVal();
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
    return self.res.lookupFn(leaf_sym);
}

pub fn emitClosureCall(self: *FnLowerer, closure_ty: TypeId, env_val: Val, arg_nodes: []const NodeIndex, hint_ty: TypeId) anyerror!Val {
    const closure_id = self.tctx.types.items(.a)[closure_ty];
    var eval_args: [max_params]Val = undefined;
    var arg_tys: [max_params]TypeId = undefined;
    if (arg_nodes.len >= max_params) return error.TooManyParams;
    const n_args = arg_nodes.len;
    if (self.out.closures.items[closure_id].parse_target) |target| {
        if (n_args != 1) return error.UnsupportedConstruct;
        return self.parseValue(target, try self.lowerExpr(arg_nodes[0]));
    }
    // Resolve annotations before evaluating arguments, which may append
    // nested closures and invalidate pointers into the closure table.
    const crec = &self.out.closures.items[closure_id];
    const ast_c = crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id];
    const info = ast_c.closureInfo(crec.node);
    if (info.param_count != n_args) return error.UnsupportedConstruct;
    for (0..n_args) |i| {
        const annotation = info.param_pairs[2 * i + 1];
        const inferred = crec.bound_inputs[i];
        arg_tys[i] = if (annotation == parser.null_node) inferred else try resolveLowerTypeInAst(crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id], self.gpa, self.ws, self.res, self.tctx, crec.file_id, annotation, &substWithUses(crec.subst, &crec.use_aliases));
    }
    for (arg_nodes, 0..) |node, i| {
        const expected = arg_tys[i];
        const value = try lowerArgument(self, node, expected) orelse return self.poisonVal();
        if (!isPtrType(self.tctx, expected)) try self.consumeLocal(node, .move);
        if (expected == typeck.TY_ERROR) {
            eval_args[i] = value;
            arg_tys[i] = value.ty;
        } else {
            eval_args[i] = try self.coercePair(value, expected);
        }
    }
    const ret_ty = try self.inferClosureRetType(closure_id, arg_tys[0..n_args], hint_ty);
    const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, arg_tys[0..n_args], ret_ty, .environment);
    return self.emitPreEvaluatedCall(callee_id, env_val, eval_args[0..n_args]);
}

/// Infers concrete return type of a monomorphized closure before creating its SSA `FnAbi`.
pub fn inferClosureRetType(self: *FnLowerer, closure_id: u32, arg_tys: []const TypeId, hint_ty: TypeId) anyerror!TypeId {
    const crec = &self.out.closures.items[closure_id];
    if (crec.parse_target) |target| return self.tctx.internResult(self.gpa, target, try self.parseErrorType(target));
    const c_ast = crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id];
    const cinfo = c_ast.closureInfo(crec.node);

    if (cinfo.ret_ty != parser.null_node) {
        return resolveLowerTypeInAst(crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id], self.gpa, self.ws, self.res, self.tctx, crec.file_id, cinfo.ret_ty, &substWithUses(crec.subst, &crec.use_aliases));
    }
    if (crec.bound_output != typeck.TY_ERROR) return crec.bound_output;
    // A borrow can unsize the returned buffer after the closure call.
    if (hint_ty != typeck.TY_ERROR and hint_ty != typeck.TY_VOID and self.tctx.types.items(.tag)[hint_ty] != .slice) return hint_ty;

    var bindings: std.ArrayListUnmanaged(InferredBinding) = .empty;
    defer bindings.deinit(self.gpa);
    for (arg_tys[0..@min(arg_tys.len, cinfo.param_count)], 0..) |ty, pi| {
        const pat = cinfo.param_pairs[pi * 2];
        try self.inferBindings(crec.file_id, crec.macro_ast, pat, ty, &bindings);
    }
    var returns: TypeId = typeck.TY_ERROR;
    var try_error: TypeId = typeck.TY_ERROR;
    const ctx: InferenceContext = .{
        .returns = &returns,
        .try_error = &try_error,
        .macro_ast = crec.macro_ast,
        .self_ty = crec.self_ty,
        .subst = crec.subst,
        .use_aliases = crec.use_aliases,
        .closure = crec,
    };
    const tail = try self.inferAstExprType(crec.file_id, cinfo.body, &ctx, &bindings);
    return finishClosureInference(self, tail, returns, try_error);
}

fn finishClosureInference(self: *FnLowerer, tail: TypeId, returns: TypeId, try_error: TypeId) Allocator.Error!TypeId {
    const ty = if (returns == typeck.TY_ERROR) tail else try self.unifyTypes(tail, returns);
    const tc = self.tctx;
    if (try_error != typeck.TY_ERROR and tc.types.items(.tag)[ty] == .result_ty and tc.types.items(.b)[ty] == typeck.TY_ERROR)
        return tc.internResult(self.gpa, tc.types.items(.a)[ty], try_error);
    return ty;
}

pub fn typeHasUnknown(tc: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty == typeck.TY_ERROR) return true;
    const a = tc.types.items(.a)[ty];
    const b = tc.types.items(.b)[ty];
    switch (tc.types.items(.tag)[ty]) {
        .option_ty, .vec_ty, .cell_ty => return typeHasUnknown(tc, a),
        .struct_ty => if (tc.wrappingInner(ty)) |inner| return typeHasUnknown(tc, inner),
        .result_ty => return typeHasUnknown(tc, a) or typeHasUnknown(tc, b),
        .tuple => for (tc.extra_types.items[a..][0..b]) |elem| {
            if (typeHasUnknown(tc, elem)) return true;
        },
        else => {},
    }
    return false;
}

pub fn typeHasParam(tc: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty == typeck.TY_ERROR or ty >= tc.types.len) return true;
    const a = tc.types.items(.a)[ty];
    const b = tc.types.items(.b)[ty];
    switch (tc.types.items(.tag)[ty]) {
        .generic_param, .type_var => return true,
        .option_ty, .vec_ty, .cell_ty, .box_ty, .weak_ty, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice, .array, .mutex_ty, .set_ty => return typeHasParam(tc, a),
        .result_ty, .map_ty => return typeHasParam(tc, a) or typeHasParam(tc, b),
        .struct_ty => if (tc.wrappingInner(ty)) |inner| return typeHasParam(tc, inner),
        .tuple => for (tc.extra_types.items[a..][0..b]) |elem| {
            if (typeHasParam(tc, elem)) return true;
        },
        else => {},
    }
    return false;
}

pub fn unifyTypes(self: *FnLowerer, a: TypeId, b: TypeId) Allocator.Error!TypeId {
    if (a == typeck.TY_ERROR or a == typeck.TY_VOID or a == typeck.TY_NEVER) return b;
    if (b == typeck.TY_ERROR or b == typeck.TY_VOID or b == typeck.TY_NEVER or a == b) return a;
    const tc = self.tctx;
    const tag = tc.types.items(.tag)[a];
    if (tag != tc.types.items(.tag)[b]) return a;
    const x = tc.types.items(.a)[a];
    const y = tc.types.items(.a)[b];
    const m = tc.types.items(.b)[a];
    const n = tc.types.items(.b)[b];
    switch (tag) {
        .option_ty => return tc.internOption(self.gpa, try self.unifyTypes(x, y)),
        .result_ty => return tc.internResult(self.gpa, try self.unifyTypes(x, y), try self.unifyTypes(m, n)),
        .vec_ty => {
            if (m != n) return a;
            const elem = try self.unifyTypes(x, y);
            if (m == 2) return tc.internDeque(self.gpa, elem);
            return if (m == 0) tc.internVec(self.gpa, elem) else tc.internVecIter(self.gpa, elem);
        },
        .tuple => {
            if (m != n) return a;
            const fields = try self.gpa.alloc(TypeId, m);
            defer self.gpa.free(fields);
            // Nested tuple interning can relocate extra_types.
            for (fields, 0..) |*field, i| {
                field.* = try self.unifyTypes(tc.extra_types.items[x + i], tc.extra_types.items[y + i]);
            }
            return tc.internTuple(self.gpa, fields);
        },
        else => return a,
    }
}

pub fn refineAggregate(self: *FnLowerer, slot: ValueId, ty: *TypeId, incoming: TypeId) Allocator.Error!void {
    if (slot == NONE or !typeHasUnknown(self.tctx, ty.*)) return;
    ty.* = try self.unifyTypes(ty.*, incoming);
    const layout = self.tctx.layoutOf(ty.*);
    const size = &self.b.insts.items(.lhs)[slot];
    const alignment = &self.b.insts.items(.rhs)[slot];
    size.* = @max(size.*, layout.size);
    alignment.* = @max(alignment.*, layout.@"align");
}

pub const InferenceContext = struct {
    // Return statements diverge locally but contribute to the enclosing closure.
    returns: ?*TypeId = null,
    try_error: ?*TypeId = null,
    macro_ast: ?*const parser.Ast,
    self_ty: TypeId,
    subst: typeck.TypeSubst,
    use_aliases: resolve.UseAliases,
    closure: ?*const ClosureRecord = null,
};

pub fn inferMatchResultHint(self: *FnLowerer, arms: []const NodeIndex, scrut_ty: TypeId, hint_ty: TypeId) Allocator.Error!TypeId {
    return self.inferBranchHint(arms, hint_ty, .{ .expr_match = scrut_ty });
}

pub const BranchContext = union(enum) {
    expr_match: TypeId,
    expr_if: usize, // Local count before the condition.
};

pub fn inferBranchHint(self: *FnLowerer, nodes: []const NodeIndex, hint: TypeId, kind: BranchContext) Allocator.Error!TypeId {
    if (!typeHasUnknown(self.tctx, hint)) return hint;
    const ctx: InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
    var bindings: std.ArrayListUnmanaged(InferredBinding) = .empty;
    defer bindings.deinit(self.gpa);
    const inferred = (switch (kind) {
        .expr_match => |scrut_ty| self.inferArms(self.file_id, &ctx, &bindings, nodes, scrut_ty),
        .expr_if => |mark| self.inferIfBranches(self.file_id, &ctx, &bindings, nodes, mark),
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return hint,
    };
    if (inferred == typeck.TY_VOID or inferred == typeck.TY_NEVER) return hint;
    return self.unifyTypes(hint, inferred);
}

pub fn inferArms(self: *FnLowerer, fi: FileId, ctx: *const InferenceContext, bindings: *std.ArrayListUnmanaged(InferredBinding), arms: []const NodeIndex, scrut_ty: TypeId) anyerror!TypeId {
    const a = ctx.macro_ast orelse &self.ws.files.items(.ast)[fi];
    var result = typeck.TY_ERROR;
    for (arms) |arm| {
        if (a.cfg_disabled_nodes.contains(arm)) continue;
        const mark = bindings.items.len;
        defer bindings.shrinkRetainingCapacity(mark);
        try self.inferBindings(fi, ctx.macro_ast, a.nodes.items(.lhs)[arm], scrut_ty, bindings);
        result = try self.unifyTypes(result, try self.inferAstExprType(fi, a.nodes.items(.rhs)[arm], ctx, bindings));
    }
    return result;
}

pub fn inferIfBranches(self: *FnLowerer, fi: FileId, ctx: *const InferenceContext, bindings: *std.ArrayListUnmanaged(InferredBinding), elems: []const NodeIndex, outer_locals: ?usize) anyerror!TypeId {
    if (elems.len < 2) return typeck.TY_VOID;
    const has_else = elems.len >= 3 and elems[2] != parser.null_node;
    if (!has_else and ctx.returns == null) return typeck.TY_VOID;
    const a = ctx.macro_ast orelse &self.ws.files.items(.ast)[fi];
    const then_ty = blk: {
        const mark = bindings.items.len;
        defer bindings.shrinkRetainingCapacity(mark);
        // During lowering the actual bindings are already in locals.
        // Standalone inference must discover them in evaluation order.
        if (outer_locals == null) {
            var clauses: ConditionClauses = .{ .next_node = elems[0] };
            defer clauses.pending.deinit(self.gpa);
            while (try clauses.next(self.gpa, a, &self.ws.files.items(.lexed)[fi])) |cond| {
                if (a.nodes.items(.tag)[cond] != .expr_let_cond) continue;
                const ty = try self.inferAstExprType(fi, a.nodes.items(.rhs)[cond], ctx, bindings);
                try self.inferBindings(fi, ctx.macro_ast, a.nodes.items(.lhs)[cond], ty, bindings);
            }
        }
        break :blk try self.inferAstExprType(fi, elems[1], ctx, bindings);
    };
    if (!has_else) return typeck.TY_VOID;
    const saved = self.locals.items;
    defer self.locals.items = saved;
    if (outer_locals) |mark| self.locals.items = saved[0..mark];
    return self.unifyTypes(then_ty, try self.inferAstExprType(fi, elems[2], ctx, bindings));
}

pub const InferredBinding = struct { name: SymId, ty: TypeId };

pub fn inferBindings(self: *FnLowerer, fi: FileId, macro_tree: ?*const parser.Ast, pat: NodeIndex, ty: TypeId, bindings: *std.ArrayListUnmanaged(InferredBinding)) Allocator.Error!void {
    if (pat == parser.null_node) return;
    const a = macro_tree orelse &self.ws.files.items(.ast)[fi];
    const lhs = a.nodes.items(.lhs)[pat];
    const rhs = a.nodes.items(.rhs)[pat];
    const tag = a.nodes.items(.tag)[pat];
    if (tag == .pat_or) return self.inferBindings(fi, macro_tree, lhs, ty, bindings);
    if (tag == .pat_tuple_struct or tag == .pat_struct) {
        const l = &self.ws.files.items(.lexed)[fi];
        const source = self.ws.files.items(.src)[fi];
        const name = resolve.tokText(source, l, patternLeafInAst(a, l, pat));
        const base = self.tctx.derefAll(ty);
        const kind = self.tctx.types.items(.tag)[base];
        const variant = if (kind == .enum_ty) self.tctx.lookupEnumVariant(base, try self.ws.interner.intern(self.gpa, name)) else null;
        for (a.extra_data.items[lhs..rhs], 0..) |field, i| {
            const ftag = a.nodes.items(.tag)[field];
            if (ftag == .pat_rest) continue;
            const child = if (ftag == .pat_field) a.nodes.items(.lhs)[field] else field;
            const field_ty = blk: {
                if (tag == .pat_struct) {
                    const key = try self.ws.interner.intern(self.gpa, resolve.tokText(source, l, a.nodes.items(.main_tok)[field]));
                    if (variant) |v| {
                        for (v.field_names, 0..) |sym, j| {
                            if (sym == key and j < v.payload_tys.len) break :blk v.payload_tys[j];
                        }
                    } else if (self.tctx.lookupStructField(base, key)) |f| break :blk f.ty;
                } else if (kind == .option_ty or kind == .result_ty) {
                    if (kind == .result_ty and std.mem.eql(u8, name, "Err")) break :blk self.tctx.types.items(.b)[base];
                    break :blk self.tctx.types.items(.a)[base];
                } else if (variant) |v| {
                    if (i < v.payload_tys.len) break :blk v.payload_tys[i];
                } else if (self.tctx.lookupStructFieldByIndex(base, @intCast(i))) |f| break :blk f.ty;
                break :blk typeck.TY_ERROR;
            };
            const projected = if (base == ty) field_ty else try self.tctx.internRef(self.gpa, field_ty, false);
            try self.inferBindings(fi, macro_tree, child, projected, bindings);
        }
        return;
    }
    if (tag == .pat_tuple) {
        const base = self.tctx.derefAll(ty);
        for (a.extra_data.items[lhs..rhs], 0..) |child, i| {
            const child_ty = if (self.tupleField(base, @intCast(i))) |field|
                if (base == ty) field.ty else try self.tctx.internRef(self.gpa, field.ty, false)
            else
                typeck.TY_ERROR;
            try self.inferBindings(fi, macro_tree, child, child_ty, bindings);
        }
        return;
    }
    if (tag == .pat_ref) return self.inferBindings(fi, macro_tree, lhs, self.tctx.derefType(ty), bindings);
    const name = try typeck.extractPatNameInAst(macro_tree orelse &self.ws.files.items(.ast)[fi], self.gpa, self.ws, fi, pat);
    if (name == .empty) return;
    const bound_ty = if (ty != typeck.TY_ERROR and tag == .pat_ident and rhs != parser.null_node and rhs & 2 != 0)
        try self.tctx.internRef(self.gpa, ty, rhs & 1 != 0)
    else
        ty;
    try bindings.append(self.gpa, .{ .name = name, .ty = bound_ty });
}

fn inferredFunctionPointer(self: *FnLowerer, item: ItemId, owner: TypeId) !TypeId {
    var inputs: [max_params]TypeId = undefined;
    if (owner == typeck.TY_ERROR) {
        const sig = self.tctx.fn_sigs.get(item) orelse return typeck.TY_ERROR;
        const params = self.tctx.fnSigParams(sig);
        if (params.len > inputs.len) return error.TooManyParams;
        for (params, 0..) |param, i| inputs[i] = param.ty;
        return self.tctx.internFnPtr(self.gpa, sig.ret_ty, inputs[0..params.len]);
    }
    const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, owner, @splat(typeck.TY_ERROR), @splat(0), false);
    for (spec.params[0..spec.param_len], 0..) |param, i| inputs[i] = param.ty;
    return self.tctx.internFnPtr(self.gpa, spec.ret_ty, inputs[0..spec.param_len]);
}

pub fn inferAstExprType(self: *FnLowerer, fi: FileId, node: NodeIndex, ctx: *const InferenceContext, bindings: *std.ArrayListUnmanaged(InferredBinding)) anyerror!TypeId {
    if (node == parser.null_node) return typeck.TY_VOID;
    const a = ctx.macro_ast orelse &self.ws.files.items(.ast)[fi];
    const captures: []const CaptureField = if (ctx.closure) |c| c.captures.items else &.{};
    const l = &self.ws.files.items(.lexed)[fi];
    const s = self.ws.files.items(.src)[fi];
    const tag = a.nodes.items(.tag)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];
    const main_tok = a.nodes.items(.main_tok)[node];

    switch (tag) {
        .expr_block => {
            const stmts = a.extra_data.items[lhs..rhs];
            const mark = bindings.items.len;
            defer bindings.shrinkRetainingCapacity(mark);
            for (stmts, 0..) |stmt, index| {
                const stag = a.nodes.items(.tag)[stmt];
                if (stag == .stmt_let) {
                    const info = a.letInfo(stmt);
                    var ty = if (info.ty != parser.null_node)
                        try resolveLowerTypeInAst(ctx.macro_ast orelse &self.ws.files.items(.ast)[fi], self.gpa, self.ws, self.res, self.tctx, fi, info.ty, &substWithUses(ctx.subst, &ctx.use_aliases))
                    else
                        try self.inferAstExprType(fi, info.init_expr, ctx, bindings);
                    if (info.ty == parser.null_node and ctx.closure != null and self.tctx.types.items(.tag)[ty] == .array and
                        info.init_expr != parser.null_node and a.nodes.items(.tag)[info.init_expr] == .expr_array_repeat)
                    {
                        // Use the same later argument constraints as body lowering.
                        var frame: @import("iter.zig").IteratorFrame = .{
                            .file_id = fi,
                            .scope = ctx.subst.scope orelse self.res.file_scopes.items[fi],
                            .item_id = NONE,
                            .self_ty = ctx.self_ty,
                            .subst = ctx.subst,
                            .macro_ast = ctx.macro_ast,
                            .use_aliases = ctx.use_aliases,
                        };
                        frame.exchange(self);
                        defer frame.exchange(self);
                        const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, fi, info.pat);
                        if (try self.inferLocalInitHint(sym, info.init_expr, stmts[index + 1 ..])) |hint| {
                            const elem = self.arrayElemHint(hint);
                            if (elem != typeck.TY_ERROR) ty = try self.tctx.internArray(self.gpa, elem, self.tctx.types.items(.b)[ty]);
                        }
                    }
                    try self.inferBindings(fi, ctx.macro_ast, info.pat, ty, bindings);
                } else if (stag == .stmt_expr or stag == .stmt_expr_semi) {
                    const expr = a.nodes.items(.lhs)[stmt];
                    const tail = stag == .stmt_expr and index + 1 == stmts.len;
                    const kind = a.nodes.items(.tag)[expr];
                    // read_to_end fixes an unannotated destination's element
                    // type before a closure returning that buffer gets its ABI.
                    if (!tail and kind == .expr_method_call) {
                        var call = expr;
                        while (a.nodes.items(.tag)[call] == .expr_method_call) : (call = a.nodes.items(.lhs)[call]) {
                            const args = a.methodCallArgs(call);
                            const method = resolve.tokText(s, l, a.nodes.items(.main_tok)[call]);
                            if (args.len != 1 or !std.mem.eql(u8, method, "read_to_end")) continue;
                            if (a.nodes.items(.tag)[args[0]] != .expr_unary or a.nodes.items(.rhs)[args[0]] != 1) break;
                            const dest = a.nodes.items(.lhs)[args[0]];
                            if (a.nodes.items(.tag)[dest] != .expr_path) break;
                            const sym = self.ws.interner.lookup(resolve.tokText(s, l, a.nodes.items(.main_tok)[dest])) orelse break;
                            var i = bindings.items.len;
                            while (i != 0) {
                                i -= 1;
                                const binding = &bindings.items[i];
                                if (binding.name != sym) continue;
                                if (self.tctx.types.items(.tag)[binding.ty] == .vec_ty and self.bufferElem(binding.ty) == typeck.TY_ERROR)
                                    binding.ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                                break;
                            }
                        }
                    }
                    if (!tail and kind != .expr_return and (ctx.returns == null or switch (kind) {
                        .expr_try, .expr_if, .expr_match, .expr_block, .expr_break, .expr_continue, .expr_macro_call => false,
                        else => true,
                    })) continue;
                    const ty = try self.inferAstExprType(fi, expr, ctx, bindings);
                    if (tail or ty == typeck.TY_NEVER) return ty;
                }
            }
            return typeck.TY_VOID;
        },
        .expr_try => {
            const inner = try self.inferAstExprType(fi, lhs, ctx, bindings);
            const kind = self.tctx.types.items(.tag)[inner];
            if (kind == .result_ty) {
                if (ctx.try_error) |slot| {
                    if (slot.* == typeck.TY_ERROR) slot.* = self.tctx.types.items(.b)[inner];
                }
            }
            return if (kind == .result_ty or kind == .option_ty) self.tctx.types.items(.a)[inner] else typeck.TY_ERROR;
        },
        .expr_array, .expr_array_repeat => {
            const repeat = tag == .expr_array_repeat;
            const count = if (repeat) blk: {
                const value = typeck.evalConstInAst(a, self.ws, self.res, self.tctx, fi, rhs, &ctx.subst, 0) orelse return typeck.TY_ERROR;
                break :blk std.math.cast(u32, value) orelse return typeck.TY_ERROR;
            } else rhs - lhs;
            const elem = if (repeat) lhs else if (count > 0) a.extra_data.items[lhs] else parser.null_node;
            const ty = if (elem == parser.null_node) typeck.TY_ERROR else try self.inferAstExprType(fi, elem, ctx, bindings);
            return self.tctx.internArray(self.gpa, ty, count);
        },
        .expr_tuple => {
            if (lhs == rhs) return typeck.TY_VOID;
            const elems = try self.gpa.alloc(TypeId, rhs - lhs);
            defer self.gpa.free(elems);
            for (a.extra_data.items[lhs..rhs], elems) |elem, *ty| {
                ty.* = try self.inferAstExprType(fi, elem, ctx, bindings);
            }
            return self.tctx.internTuple(self.gpa, elems);
        },
        .expr_return => {
            if (ctx.returns) |slot| {
                const value = try self.inferAstExprType(fi, lhs, ctx, bindings);
                slot.* = try self.unifyTypes(slot.*, value);
            }
            return typeck.TY_NEVER;
        },
        .expr_break, .expr_continue => return typeck.TY_NEVER,
        .expr_macro_call => {
            var bang = main_tok;
            while (bang < rhs and l.tokens.items(.tag)[bang] != .bang) bang += 1;
            if (bang > main_tok and bang < rhs) {
                const name = resolve.tokText(s, l, bang - 1);
                if (std.mem.eql(u8, name, "vec") and bang + 3 == rhs) return self.tctx.internVec(self.gpa, typeck.TY_ERROR);
                if (std.mem.eql(u8, name, "vec") and bang + 3 < rhs and l.tokens.items(.tag)[bang + 2] == .int_lit)
                    return self.tctx.internVec(self.gpa, inferIntLitType(resolve.tokText(s, l, bang + 2), typeck.TY_I32));
                if (std.mem.eql(u8, name, "format")) return self.tctx.internString(self.gpa);
                if (std.mem.eql(u8, name, "panic") or std.mem.eql(u8, name, "unreachable") or
                    std.mem.eql(u8, name, "todo") or std.mem.eql(u8, name, "unimplemented")) return typeck.TY_NEVER;
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_VOID;
        },
        .expr_paren, .expr_unsafe_block => return self.inferAstExprType(fi, lhs, ctx, bindings),
        .expr_range => {
            const elem = try self.inferAstExprType(fi, if (rhs != parser.null_node) rhs else lhs, ctx, bindings);
            return self.tctx.internRange(self.gpa, elem);
        },
        .expr_field => {
            const base = try self.inferAstExprType(fi, lhs, ctx, bindings);
            if (std.mem.eql(u8, resolve.tokText(s, l, main_tok), "0")) {
                if (self.tctx.wrappingInner(self.tctx.derefAll(base))) |inner| return inner;
            }
            if (std.fmt.parseInt(u32, resolve.tokText(s, l, main_tok), 10) catch null) |idx| {
                if (self.tupleField(self.tctx.derefAll(base), idx)) |field| return field.ty;
            }
            const key = try self.ws.interner.intern(self.gpa, resolve.tokText(s, l, main_tok));
            const field = self.tctx.lookupStructField(self.tctx.derefAll(base), key) orelse return typeck.TY_ERROR;
            return field.ty;
        },
        .expr_unary => {
            const inner = try self.inferAstExprType(fi, lhs, ctx, bindings);
            return switch (l.tokens.items(.tag)[main_tok]) {
                .amp => if (inner == typeck.TY_ERROR) typeck.TY_ERROR else self.tctx.internRef(self.gpa, inner, rhs == 1),
                .star => blk: {
                    if (inner >= self.tctx.types.len) break :blk inner;
                    const kind = self.tctx.types.items(.tag)[inner];
                    if (kind == .string_ty) break :blk typeck.TY_STR;
                    if (kind == .struct_ty or kind == .enum_ty) {
                        const method = try self.derefMethod(inner, false) orelse break :blk typeck.TY_ERROR;
                        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, inner, @splat(typeck.TY_ERROR), @splat(0), false);
                        break :blk self.tctx.derefType(spec.ret_ty);
                    }
                    break :blk self.tctx.derefType(inner);
                },
                else => inner,
            };
        },
        .expr_method_call => {
            const method = resolve.tokText(s, l, main_tok);
            const args = a.methodCallArgs(node);
            if (args.len == 1 and std.mem.eql(u8, method, "eq")) return typeck.TY_BOOL;
            if (Search.parse(method, args.len)) |op| {
                if (op == .partition_point) return typeck.TY_USIZE;
                return self.tctx.internResult(self.gpa, typeck.TY_USIZE, typeck.TY_USIZE);
            }
            if (args.len == 1 and std.mem.eql(u8, method, "cmp")) return typeck.TY_ORDERING;
            if (args.len == 1 and std.mem.eql(u8, method, "partial_cmp")) return self.tctx.internOption(self.gpa, typeck.TY_ORDERING);
            if (args.len == 1 and std.mem.eql(u8, method, "read_line"))
                return self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa));
            if (args.len == 0 and std.mem.eql(u8, method, "metadata"))
                return self.tctx.internResult(self.gpa, try self.tctx.internMetadata(self.gpa), try self.tctx.internIoError(self.gpa));
            const raw_receiver = try self.inferAstExprType(fi, lhs, ctx, bindings);
            if (args.len == 1 and raw_receiver < self.tctx.types.len) {
                const raw_tag = self.tctx.types.items(.tag)[raw_receiver];
                if (raw_tag == .ptr_const or raw_tag == .ptr_mut) {
                    if (std.meta.stringToEnum(PointerMath, method)) |op| return op.result(raw_receiver);
                }
            }
            const base_recv = self.tctx.derefAll(raw_receiver);
            if (self.tctx.hostType(.Command) == base_recv) {
                if (args.len == 1) {
                    for ([_][]const u8{ "arg", "args", "envs", "current_dir", "stdin", "stdout", "stderr" }) |builder| {
                        if (std.mem.eql(u8, method, builder)) return self.tctx.internRef(self.gpa, base_recv, true);
                    }
                }
                if (args.len == 2 and std.mem.eql(u8, method, "env")) return self.tctx.internRef(self.gpa, base_recv, true);
                if (args.len == 0) {
                    const output = std.StaticStringMap(resolve.HostType).initComptime(.{
                        .{ "output", .Output }, .{ "status", .ExitStatus }, .{ "spawn", .Child },
                    });
                    if (output.get(method)) |kind|
                        return self.tctx.internResult(self.gpa, try self.tctx.internHost(self.gpa, self.ws, kind), try self.tctx.internIoError(self.gpa));
                }
            }
            if (self.tctx.types.items(.tag)[base_recv] == .cell_ty) {
                const inner = self.tctx.types.items(.a)[base_recv];
                const kind = self.tctx.types.items(.b)[base_recv];
                if (args.len == 0 and std.mem.eql(u8, method, "get") and kind == 2)
                    return self.tctx.internPtr(self.gpa, inner, true);
                if (kind == 0) {
                    if (args.len == 0 and (std.mem.eql(u8, method, "get") or std.mem.eql(u8, method, "take"))) return inner;
                    if (args.len == 1 and std.mem.eql(u8, method, "replace")) return inner;
                    if (args.len == 1 and std.mem.eql(u8, method, "set")) return typeck.TY_VOID;
                }
            }
            if (args.len == 0 and self.tctx.types.items(.tag)[base_recv] == .option_ty) {
                const inner = self.tctx.types.items(.a)[base_recv];
                const mutable = std.mem.eql(u8, method, "as_deref_mut");
                if (mutable or std.mem.eql(u8, method, "as_deref")) {
                    if (try self.pointerDerefView(inner, mutable)) |view|
                        return self.tctx.internOption(self.gpa, view);
                }
            }
            if (args.len == 0 and self.tctx.types.items(.tag)[base_recv] == .vec_ty and
                (if (self.isDeque(base_recv)) std.mem.eql(u8, method, "pop_front") or std.mem.eql(u8, method, "pop_back") else std.mem.eql(u8, method, "pop")))
                return self.tctx.internOption(self.gpa, self.tctx.types.items(.a)[base_recv]);
            if (args.len == 0 and self.tctx.isInt(base_recv) and std.meta.stringToEnum(IntEndian, method) != null) return base_recv;
            if (args.len == 0 and self.tctx.isFloat(base_recv)) {
                if (floatQueryType(base_recv, method)) |ty| return ty;
            }
            if ((args.len == 1 and std.mem.eql(u8, method, "join")) or
                (args.len == 0 and std.mem.eql(u8, method, "to_path_buf")))
            {
                if (base_recv == typeck.TY_STR or base_recv == try self.pathBufType())
                    return self.pathBufType();
            }
            if (args.len == 0 and std.mem.eql(u8, method, "path") and base_recv == try self.tctx.internDirEntry(self.gpa))
                return self.pathBufType();
            if (args.len == 1 and std.mem.eql(u8, method, "contains") and base_recv < self.tctx.types.len) {
                switch (self.tctx.types.items(.tag)[base_recv]) {
                    .slice, .array, .vec_ty, .set_ty => return typeck.TY_BOOL,
                    else => {},
                }
            }
            if (args.len == 0) {
                const base_ty = self.tctx.derefAll(base_recv);
                if (std.meta.stringToEnum(FdMethod, method)) |op| {
                    if (try self.fdMethodType(base_ty, op)) |result| return result;
                }
                if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .metadata_ty and
                    (std.mem.eql(u8, method, "is_file") or std.mem.eql(u8, method, "is_dir") or std.mem.eql(u8, method, "is_symlink")))
                    return typeck.TY_BOOL;
                if (base_ty == try self.tctx.internMetadata(self.gpa)) {
                    if (std.mem.eql(u8, method, "len")) return typeck.TY_U64;
                    if (std.mem.eql(u8, method, "file_type")) return self.tctx.internFileType(self.gpa);
                    if (std.meta.stringToEnum(typeck.MetadataField, method)) |field| return field.ty();
                }
                if (base_ty == try self.tctx.internDirEntry(self.gpa) and std.mem.eql(u8, method, "ino")) return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
                if (base_ty == try self.tctx.internFileType(self.gpa) and std.meta.stringToEnum(FileTypeExt, method) != null) return typeck.TY_BOOL;
            }
            if (base_recv == try self.tctx.internMetadata(self.gpa) and args.len == 0 and std.meta.stringToEnum(runtime_helpers.MetadataTime, method) != null)
                return self.tctx.internResult(self.gpa, try self.tctx.internSystemTime(self.gpa), try self.tctx.internIoError(self.gpa));
            const kind = self.tctx.types.items(.tag)[base_recv];
            const payload = self.tctx.types.items(.a)[base_recv];
            const second = self.tctx.types.items(.b)[base_recv];
            const eq = std.mem.eql;
            if (base_recv == typeck.TY_CHAR and args.len == 1 and eq(u8, method, "to_digit"))
                return self.tctx.internOption(self.gpa, typeck.TY_U32);
            const option = kind == .option_ty;
            const result = kind == .result_ty;
            if (option or result) {
                if (args.len == 0) {
                    if (eq(u8, method, "unwrap") or eq(u8, method, "unwrap_or_default")) return payload;
                    if (option) {
                        if (eq(u8, method, "is_some") or eq(u8, method, "is_none")) return typeck.TY_BOOL;
                        if (eq(u8, method, "as_ref")) return self.tctx.internOption(self.gpa, try self.tctx.internRef(self.gpa, payload, false));
                        if (eq(u8, method, "copied") or eq(u8, method, "cloned")) return self.tctx.internOption(self.gpa, self.tctx.derefType(payload));
                    } else {
                        if (eq(u8, method, "is_ok") or eq(u8, method, "is_err")) return typeck.TY_BOOL;
                        if (eq(u8, method, "ok")) return self.tctx.internOption(self.gpa, payload);
                        if (eq(u8, method, "err")) return self.tctx.internOption(self.gpa, second);
                    }
                }
                if (args.len == 1) {
                    if (eq(u8, method, "expect") or eq(u8, method, "unwrap_or") or eq(u8, method, "unwrap_or_else")) return payload;
                    if (option and eq(u8, method, "ok_or"))
                        return self.tctx.internResult(self.gpa, payload, try self.inferAstExprType(fi, args[0], ctx, bindings));
                }
            }
            const map_error = result and eq(u8, method, "map_err");
            const lazy_error = option and eq(u8, method, "ok_or_else");
            const chain = (option or result) and eq(u8, method, "and_then");
            const iterator = kind == .range_ty or (kind == .vec_ty and second == 1);
            if (iterator and eq(u8, method, "collect") and main_tok + 3 < l.tokens.len and
                std.mem.eql(u8, resolve.tokText(s, l, main_tok + 3), "Vec"))
                return self.tctx.internVec(self.gpa, payload);
            const map = (option or result or kind == .array or iterator) and eq(u8, method, "map");
            if (args.len == 1 and (map or chain or map_error or lazy_error)) {
                const input = if (map_error) second else payload;
                const inputs: []const TypeId = if (lazy_error) &.{} else &.{input};
                const callback = args[0];
                const output = blk: {
                    if (a.nodes.items(.tag)[callback] == .expr_closure) {
                        const nested = a.closureInfo(callback);
                        if (nested.param_count != inputs.len) return error.UnsupportedConstruct;
                        if (nested.ret_ty != parser.null_node)
                            break :blk try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, fi, nested.ret_ty, &substWithUses(ctx.subst, &ctx.use_aliases));
                        const mark = bindings.items.len;
                        defer bindings.shrinkRetainingCapacity(mark);
                        if (!lazy_error) try self.inferBindings(fi, ctx.macro_ast, nested.param_pairs[0], input, bindings);
                        var nested_ctx = ctx.*;
                        var returns: TypeId = typeck.TY_ERROR;
                        var try_error: TypeId = typeck.TY_ERROR;
                        nested_ctx.returns = &returns;
                        nested_ctx.try_error = &try_error;
                        const tail = try self.inferAstExprType(fi, nested.body, &nested_ctx, bindings);
                        break :blk try finishClosureInference(self, tail, returns, try_error);
                    }
                    const callable = self.tctx.derefAll(try self.inferAstExprType(fi, callback, ctx, bindings));
                    const data = self.tctx.types.items(.a)[callable];
                    switch (self.tctx.types.items(.tag)[callable]) {
                        .fn_ptr => break :blk self.tctx.extra_types.items[data],
                        .closure_ty => break :blk try self.inferClosureRetType(data, inputs, typeck.TY_ERROR),
                        else => return typeck.TY_ERROR,
                    }
                };
                if (chain) return output;
                if (iterator) return self.tctx.internVecIter(self.gpa, output);
                if (map_error or lazy_error) return self.tctx.internResult(self.gpa, payload, output);
                if (option) return self.tctx.internOption(self.gpa, output);
                if (result) return self.tctx.internResult(self.gpa, output, second);
                return self.tctx.internArray(self.gpa, output, second);
            }
            if (self.tctx.structNameSym(base_recv)) |owner| {
                const name = try self.ws.interner.intern(self.gpa, method);
                if (try self.lookupDotMethod(base_recv, owner, name)) |item| {
                    var inferred: [4]TypeId = @splat(typeck.TY_ERROR);
                    if (self.tctx.fn_sigs.get(item)) |sig| {
                        const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item], self.res.items.items(.ast_node)[item]);
                        const generics = try sig.withInputs(declared);
                        if (generics.len != 0) {
                            for (args, 0..) |arg, i| {
                                const actual = try self.inferAstExprType(fi, arg, ctx, bindings);
                                const params = self.tctx.fnSigParams(sig);
                                if (i + 1 < params.len) inferCallType(self.tctx, generics, &inferred, params[i + 1].ty, actual, true);
                            }
                        }
                    }
                    const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, base_recv, inferred, @splat(0), false);
                    if (typeHasUnknown(self.tctx, spec.ret_ty)) {
                        if (self.tctx.fn_sigs.get(item)) |sig| {
                            if (!typeHasUnknown(self.tctx, sig.ret_ty)) return sig.ret_ty;
                        }
                    }
                    return spec.ret_ty;
                }
            }
            if (args.len == 1 and (eq(u8, method, "any") or eq(u8, method, "all"))) return typeck.TY_BOOL;
            if (args.len == 0) {
                if (eq(u8, method, "to_owned") or eq(u8, method, "to_string")) return self.tctx.internString(self.gpa);
                if (eq(u8, method, "clone")) return base_recv;
                if (eq(u8, method, "len")) return typeck.TY_USIZE;
                if (eq(u8, method, "is_empty")) return typeck.TY_BOOL;
                if (eq(u8, method, "as_bytes")) return self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U8), false);
                if (eq(u8, method, "as_str")) return self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                if (eq(u8, method, "as_slice") and (kind == .vec_ty or kind == .array or kind == .slice))
                    return self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, payload), false);
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_VOID;
        },
        .expr_literal => {
            const tt = l.tokens.items(.tag)[main_tok];
            return switch (tt) {
                .kw_true, .kw_false => typeck.TY_BOOL,
                .char_lit => typeck.TY_CHAR,
                .byte_lit => typeck.TY_U8,
                .byte_str_lit, .raw_byte_str_lit => blk: {
                    const bytes = try lexer.unescapeStringLit(self.gpa, resolve.tokText(s, l, main_tok), tt);
                    defer self.gpa.free(bytes);
                    break :blk self.byteStringType(bytes.len);
                },
                .str_lit, .raw_str_lit => self.tctx.internRef(self.gpa, typeck.TY_STR, false),
                .int_lit => inferIntLitType(resolve.tokText(s, l, main_tok), typeck.TY_I32),
                else => typeck.TY_U64,
            };
        },
        .expr_binary => {
            const tt = l.tokens.items(.tag)[main_tok];
            return switch (tt) {
                .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq, .amp_amp, .pipe_pipe => typeck.TY_BOOL,
                else => self.inferAstExprType(fi, lhs, ctx, bindings),
            };
        },
        .expr_call => {
            const args = a.callArgs(node);
            if (a.nodes.items(.tag)[lhs] == .expr_path) {
                const ps = a.nodes.items(.lhs)[lhs];
                const pe = a.nodes.items(.rhs)[lhs];
                if (pe > ps) {
                    const segments = pathSegments(l, ps, pe);
                    const variant_name = resolve.tokText(s, l, if (segments.len == 0) pe - 1 else segments.toks[segments.len - 1]);
                    if (args.len == 1 and segments.len >= 2 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "Bound") and
                        (std.mem.eql(u8, variant_name, "Included") or std.mem.eql(u8, variant_name, "Excluded")))
                    {
                        const inner = try self.inferAstExprType(fi, args[0], ctx, bindings);
                        return self.variantHint(segments, pe, try self.tctx.internBound(self.gpa, self.ws, inner), .enum_ty, .{ .file = fi, .ctx = ctx });
                    }
                    if (args.len == 1 and std.mem.eql(u8, variant_name, "Reverse") and
                        (segments.len == 1 or (segments.len >= 2 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "cmp"))))
                        return reverseType(self, try self.inferAstExprType(fi, args[0], ctx, bindings));
                    if (args.len == 1 and std.mem.eql(u8, variant_name, "Wrapping")) {
                        const inner = try self.inferAstExprType(fi, args[0], ctx, bindings);
                        return self.tctx.internWrapping(self.gpa, self.ws, inner);
                    }
                    if (std.mem.eql(u8, variant_name, "Ok")) {
                        const ok_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], ctx, bindings) else typeck.TY_VOID;
                        return self.variantHint(segments, pe, try self.tctx.internResult(self.gpa, ok_t, typeck.TY_ERROR), .result_ty, .{ .file = fi, .ctx = ctx });
                    }
                    if (std.mem.eql(u8, variant_name, "Err")) {
                        const err_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], ctx, bindings) else typeck.TY_VOID;
                        return self.variantHint(segments, pe, try self.tctx.internResult(self.gpa, typeck.TY_ERROR, err_t), .result_ty, .{ .file = fi, .ctx = ctx });
                    }
                    if (std.mem.eql(u8, variant_name, "Some")) {
                        const in_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], ctx, bindings) else typeck.TY_USIZE;
                        return self.variantHint(segments, pe, try self.tctx.internOption(self.gpa, in_t), .option_ty, .{ .file = fi, .ctx = ctx });
                    }
                    const last_nm = resolve.tokText(s, l, pe - 1);
                    const nm_sym = try self.ws.interner.intern(self.gpa, last_nm);
                    if (pe >= ps + 3) {
                        const owner_nm = resolve.tokText(s, l, pe - 3);
                        if (std.mem.eql(u8, owner_nm, "Command") and std.mem.eql(u8, last_nm, "new"))
                            return self.tctx.internHost(self.gpa, self.ws, .Command);
                        if (std.mem.eql(u8, owner_nm, "fs") and std.mem.eql(u8, last_nm, "metadata"))
                            return self.tctx.internResult(self.gpa, try self.tctx.internMetadata(self.gpa), try self.tctx.internIoError(self.gpa));
                        if (std.mem.eql(u8, owner_nm, "String") and (std.mem.eql(u8, last_nm, "new") or std.mem.eql(u8, last_nm, "from")))
                            return self.tctx.internString(self.gpa);
                        if (std.mem.eql(u8, owner_nm, "VecDeque") and (std.mem.eql(u8, last_nm, "new") or std.mem.eql(u8, last_nm, "with_capacity")))
                            return self.tctx.internDeque(self.gpa, typeck.TY_ERROR);
                        if (std.mem.eql(u8, owner_nm, "Vec") and (std.mem.eql(u8, last_nm, "new") or std.mem.eql(u8, last_nm, "with_capacity")))
                            return self.tctx.internVec(self.gpa, typeck.TY_ERROR);
                        if (primitiveFromName(owner_nm)) |pty| return floatQueryType(pty, last_nm) orelse pty;
                        const owner = try self.ws.interner.intern(self.gpa, owner_nm);
                        const ty = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, ps, pe - 2, &substWithUses(ctx.subst, &ctx.use_aliases));
                        if (self.lookupReceiverMethod(ty, owner, nm_sym)) |method| {
                            const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), false);
                            return spec.ret_ty;
                        }
                        return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
                    }
                    const callable_ty = self.tctx.derefAll(try self.inferAstExprType(fi, lhs, ctx, bindings));
                    if (self.tctx.types.items(.tag)[callable_ty] == .fn_ptr)
                        return self.tctx.extra_types.items[self.tctx.types.items(.a)[callable_ty]];
                    if (self.tctx.types.items(.tag)[callable_ty] == .closure_ty) {
                        const inner_cid = self.tctx.types.items(.a)[callable_ty];
                        const inner_args = try self.gpa.alloc(TypeId, args.len);
                        defer self.gpa.free(inner_args);
                        for (args, inner_args) |arg, *ty| ty.* = try self.inferAstExprType(fi, arg, ctx, bindings);
                        return self.inferClosureRetType(inner_cid, inner_args, typeck.TY_ERROR);
                    }
                    if (self.res.blockType(fi, ctx.subst.block, nm_sym) orelse self.res.lookupType(nm_sym)) |item| {
                        if (self.tctx.item_to_type.get(item)) |ty| return ty;
                    }
                    if (self.res.lookupFn(nm_sym)) |f_item| {
                        if (self.tctx.fn_sigs.get(f_item)) |fsig| return fsig.ret_ty;
                    }
                }
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
        },
        .expr_struct_lit => {
            const tags = l.tokens.items(.tag);
            var end = main_tok;
            while (end < tags.len and tags[end] != .l_brace and tags[end] != .eof) : (end += 1) {}
            const path = pathSegments(l, main_tok, end);
            if (path.len == 0) return typeck.TY_ERROR;
            const last = path.toks[path.len - 1];
            const sn = resolve.tokText(s, l, last);
            if (path.len == 1 and std.mem.eql(u8, sn, "Self")) return ctx.self_ty;
            const ssym = try self.ws.interner.intern(self.gpa, sn);
            const scope = substWithUses(ctx.subst, &ctx.use_aliases);
            if (scope.lookupBlockUse(ssym) orelse self.res.blockType(fi, ctx.subst.block, ssym) orelse self.res.lookupType(ssym)) |ti| {
                if (self.tctx.item_to_type.get(ti)) |sty| {
                    if (path.len == 1 or self.tctx.types.items(.tag)[sty] == .struct_ty) return sty;
                }
            }
            if (path.len >= 2) {
                const parent = resolve.tokText(s, l, path.toks[path.len - 2]);
                const owner = if (std.mem.eql(u8, parent, "Self")) ctx.self_ty else try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, main_tok, last - 1, &scope);
                if (owner < self.tctx.types.len and self.tctx.types.items(.tag)[owner] == .enum_ty and
                    self.tctx.lookupEnumVariant(owner, ssym) != null) return owner;
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
        },
        .expr_index => {
            const base_ty = try self.inferAstExprType(fi, lhs, ctx, bindings);
            const is_range = rhs != parser.null_node and a.nodes.items(.tag)[rhs] == .expr_range;
            if (self.tctx.sliceElemType(base_ty)) |elem|
                return if (is_range) try self.tctx.internSlice(self.gpa, elem) else elem;
            const dty = self.tctx.derefAll(base_ty);
            if (dty < self.tctx.types.len) {
                const dt = self.tctx.types.items(.tag)[dty];
                if (dt == .array or dt == .vec_ty) {
                    const elem = self.tctx.types.items(.a)[dty];
                    return if (is_range) try self.tctx.internSlice(self.gpa, elem) else elem;
                }
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
        },
        .expr_cast => {
            if (wildcardPointerMutability(a, l, rhs)) |is_mut|
                return self.inferPointerCast(try self.inferAstExprType(fi, lhs, ctx, bindings), is_mut);
            return resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, fi, rhs, &substWithUses(ctx.subst, &ctx.use_aliases));
        },
        .expr_if => return self.inferIfBranches(fi, ctx, bindings, a.extra_data.items[lhs..rhs], null),
        .expr_match => {
            const items = a.extra_data.items[lhs..rhs];
            if (items.len < 2) return typeck.TY_VOID;
            const scrut = try self.inferAstExprType(fi, items[0], ctx, bindings);
            return self.inferArms(fi, ctx, bindings, items[1..], scrut);
        },
        .expr_path => {
            if (rhs > lhs) {
                const segments = pathSegments(l, lhs, rhs);
                const variant_name = resolve.tokText(s, l, if (segments.len == 0) rhs - 1 else segments.toks[segments.len - 1]);
                if (segments.len >= 2 and std.mem.eql(u8, variant_name, "Unbounded") and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "Bound"))
                    return self.variantHint(segments, rhs, try self.tctx.internBound(self.gpa, self.ws, typeck.TY_ERROR), .enum_ty, .{ .file = fi, .ctx = ctx });
                if (std.mem.eql(u8, variant_name, "None")) return self.variantHint(segments, rhs, try self.tctx.internOption(self.gpa, typeck.TY_ERROR), .option_ty, .{ .file = fi, .ctx = ctx });
                const nm = resolve.tokText(s, l, rhs - 1);
                const nsym = try self.ws.interner.intern(self.gpa, nm);
                if (rhs >= lhs + 3) {
                    if (std.mem.eql(u8, resolve.tokText(s, l, rhs - 3), "FpCategory") and std.meta.stringToEnum(FpCategory, nm) != null)
                        return typeck.TY_FP_CATEGORY;
                    const owner = try self.ws.interner.intern(self.gpa, resolve.tokText(s, l, rhs - 3));
                    const imported_order = self.res.lookupBuiltinAlias(ctx.subst.scope orelse self.res.file_scopes.items[fi], owner);
                    const owner_name = self.ws.interner.get(if (imported_order) |alias| alias.name else owner);
                    if (std.mem.eql(u8, owner_name, "Ordering") and std.meta.stringToEnum(AtomicOrdering, nm) != null and
                        self.res.blockType(fi, ctx.subst.block, owner) == null and
                        (imported_order != null or self.res.lookupType(owner) == null))
                        return typeck.TY_ATOMIC_ORDERING;
                    if (self.res.blockType(fi, ctx.subst.block, owner) orelse self.res.lookupType(owner)) |item| {
                        if (self.tctx.item_to_type.get(item)) |ty| {
                            if (self.tctx.lookupEnumVariant(ty, nsym) != null) return ty;
                            if (self.lookupReceiverMethod(ty, owner, nsym)) |method| return inferredFunctionPointer(self, method, ty);
                        }
                    }
                    return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
                }
                var index = bindings.items.len;
                while (index > 0) {
                    index -= 1;
                    const binding = bindings.items[index];
                    if (binding.name == nsym) return binding.ty;
                }
                for (captures) |cf| {
                    if (cf.name == nsym) return cf.ty;
                }
                if (ctx.closure == null) {
                    if (self.lookupLocal(nsym)) |local| return local.ty;
                }
                const scope = substWithUses(ctx.subst, &ctx.use_aliases);
                const file_item = if (fi < self.res.file_scopes.items.len) self.res.lookupInScope(self.res.file_scopes.items[fi], nsym) else null;
                if (scope.lookupBlockUse(nsym) orelse file_item orelse self.res.lookupFn(nsym)) |item| {
                    if (self.res.items.items(.kind)[item] == .fn_def)
                        return inferredFunctionPointer(self, item, typeck.TY_ERROR);
                }
                if (self.res.lookupConst(nsym)) |item| {
                    const file = self.res.items.items(.file_id)[item];
                    const decl = self.res.items.items(.ast_node)[item];
                    const ty_node = self.ws.files.items(.ast)[file].nodes.items(.lhs)[decl];
                    if (ty_node != parser.null_node)
                        return resolveLowerType(self.gpa, self.ws, self.res, self.tctx, file, ty_node, &ctx.subst);
                }
            }
            return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
        },
        else => return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_VOID,
    }
}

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
        if (segs.len >= 2 and self.tctx.types.items(.tag)[hint_ty] == .vec_ty and
            std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), if (self.isDeque(hint_ty)) "VecDeque" else "Vec") and
            std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 1]), "new") and
            (try self.scopedOwner(segs)) == null)
            return self.emitDefaultValue(hint_ty);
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
            if (try self.pathMethod(segs, ty, owner_sym, method, .{ .len = values.len, .first = if (values.len == 0) null else arg_val.ty })) |resolved| {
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
                    try self.inferWhereOutputs(item, owner_ty, values[skip..], hint_ty, generics, &types);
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

pub fn genericIndex(params: typeck.GenericParamList, sym: SymId) ?usize {
    var index: usize = 0;
    for (0..params.len) |i| {
        if (params.is_const[i]) continue;
        if (index == 4) break;
        if (params.syms[i] == sym) return index;
        index += 1;
    }
    return null;
}

// Builtin impls from independent dependencies share a symbol index. When
// ordinary lookup is ambiguous, prefer the enclosing impl for Self, or a
// unique impl in this crate for a concrete primitive. Never pick the first
// global entry: e.g. different crates can both extend i32 with from_bits.
fn localBuiltinMethod(self: *FnLowerer, segs: PathSegs, ty: TypeId, owner: SymId, name: SymId) !?PathMethod {
    if (segs.len != 2 or segs.start != segs.toks[0] or receiverItem(self.tctx, ty) != NONE) return null;
    const spelling = self.ws.interner.get(owner);
    if (std.mem.eql(u8, spelling, "Self")) {
        if (self.item_id >= self.res.items.len) return null;
        const node = self.res.items.items(.impl_node)[self.item_id];
        if (node == parser.null_node) return null;
        const file = self.res.items.items(.file_id)[self.item_id];
        const tree = &self.ws.files.items(.ast)[file];
        for (tree.implInfo(node).members) |member| {
            const id = self.res.item_by_node.get(.{ .file = file, .node = member }) orelse continue;
            if (self.res.items.items(.name)[id] == name and self.res.items.items(.kind)[id] == .method_def)
                return .{ .item = id, .ty = ty };
        }
        return null;
    }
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

// Resolve associated outputs before fixing the monomorphized ABI.
pub fn inferWhereOutputs(
    self: *FnLowerer,
    item: ItemId,
    self_ty: TypeId,
    eval_args: []const Val,
    hint_ty: TypeId,
    params: typeck.GenericParamList,
    types: *[4]TypeId,
) !void {
    const fi = self.res.items.items(.file_id)[item];
    const node = self.res.items.items(.ast_node)[item];
    const ast_target = &self.ws.files.items(.ast)[fi];
    const info = ast_target.fnInfo(node);
    if (info.body == parser.null_node) return;
    const end = ast_target.nodes.items(.main_tok)[info.body];
    const first_param = if (info.params.len != 0) ast_target.nodes.items(.main_tok)[info.params[0]] else end;
    var i = ast_target.nodes.items(.main_tok)[node];
    const lex = &self.ws.files.items(.lexed)[fi];
    const tags = lex.tokens.items(.tag);
    const target_src = self.ws.files.items(.src)[fi];
    var subst: typeck.TypeSubst = if (self.tctx.nominalSubst(self_ty)) |owner| owner.* else .{};
    subst.self_ty = self_ty;
    subst.setItemScope(self.res, item);

    // Project the expected return onto R, including wrappers such as Result<R, E>.
    var hints: [4]TypeId = @splat(typeck.TY_ERROR);
    if (self.tctx.fn_sigs.get(item)) |sig|
        inferCallType(self.tctx, params, &hints, sig.ret_ty, hint_ty, false);

    var ai: usize = 0;
    for (info.params) |param| {
        if (ast_target.nodes.items(.lhs)[param] == parser.null_node) continue;
        if (ai == eval_args.len) break;
        const actual = eval_args[ai].ty;
        ai += 1;
        const ty = ast_target.nodes.items(.rhs)[param];
        if (ty == parser.null_node or ast_target.nodes.items(.tag)[ty] != .ty_impl_trait) continue;
        const bound = ast_target.nodes.items(.lhs)[ty];
        if (bound == parser.null_node or ast_target.nodes.items(.tag)[bound] != .ty_path) continue;
        try self.inferCallableOutput(fi, ast_target.nodes.items(.lhs)[bound], ast_target.nodes.items(.rhs)[bound], actual, subst, params, types, hints);
    }

    // Visit inline bounds and the where clause, skipping value parameters.
    while (i + 6 < end) : (i += 1) {
        if (i == first_param) {
            while (i < end and tags[i] != .kw_where) i += 1;
            continue;
        }
        if (tags[i + 1] != .colon) continue;
        const trait = resolve.tokText(target_src, lex, i + 2);
        const idx = genericIndex(params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i)) orelse continue) orelse continue;
        const callable = types[idx];
        const kind = self.tctx.types.items(.tag)[callable];
        if (i + 7 < end and tags[i + 3] == .lt and tags[i + 5] == .eq and tags[i + 7] == .gt and
            (std.mem.eql(u8, trait, "IntoIterator") or std.mem.eql(u8, trait, "Iterator")) and
            std.mem.eql(u8, resolve.tokText(target_src, lex, i + 4), "Item"))
        {
            const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, i + 6)) orelse continue;
            const slot = genericIndex(params, sym) orelse continue;
            const elem = if (self.isArgs(callable))
                try self.argsItem(callable)
            else if (self.tctx.dynIteratorItem(self.ws, callable)) |iter_item|
                iter_item
            else if (kind == .vec_ty and (self.tctx.types.items(.b)[callable] == 1 or std.mem.eql(u8, trait, "IntoIterator")))
                self.bufferElem(callable)
            else
                continue;
            if (types[slot] != typeck.TY_ERROR and types[slot] != elem) return error.UnsupportedConstruct;
            types[slot] = elem;
            continue;
        }
        try self.inferCallableOutput(fi, i + 2, end, callable, subst, params, types, hints);
    }
}

pub fn inferCallableOutput(
    self: *FnLowerer,
    fi: FileId,
    trait_tok: u32,
    end: u32,
    callable: TypeId,
    owner: typeck.TypeSubst,
    params: typeck.GenericParamList,
    types: *[4]TypeId,
    hints: [4]TypeId,
) !void {
    const lex = &self.ws.files.items(.lexed)[fi];
    const tags = lex.tokens.items(.tag);
    const target_src = self.ws.files.items(.src)[fi];
    if (trait_tok + 2 >= end or tags[trait_tok + 1] != .l_paren) return;
    const trait = resolve.tokText(target_src, lex, trait_tok);
    if (!std.mem.eql(u8, trait, "FnOnce") and !std.mem.eql(u8, trait, "FnMut") and !std.mem.eql(u8, trait, "Fn")) return;
    const kind = self.tctx.types.items(.tag)[callable];
    if (kind != .closure_ty and kind != .fn_ptr) return;

    var subst = owner;
    for (params.syms[0..params.len]) |sym| {
        const slot = genericIndex(params, sym) orelse continue;
        if (types[slot] != typeck.TY_ERROR) subst.add(sym, types[slot]);
    }

    // Only top-level commas separate callable inputs.
    var inputs: [max_params]TypeId = undefined;
    var count: usize = 0;
    const first = trait_tok + 2;
    var begin = first;
    var close = first;
    var nesting: usize = 0;
    while (close < end) : (close += 1) {
        switch (tags[close]) {
            .lt, .l_paren, .l_bracket => nesting += 1,
            .gt, .r_bracket => nesting -|= 1,
            .shr => nesting -|= 2,
            .comma, .r_paren => {
                if (nesting != 0) {
                    if (tags[close] == .r_paren) nesting -= 1;
                    continue;
                }
                if (begin != close) {
                    if (count == inputs.len) return error.TooManyParams;
                    inputs[count] = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, begin, close, &subst);
                    count += 1;
                }
                if (tags[close] == .r_paren) break;
                begin = close + 1;
            },
            else => {},
        }
    }
    if (close >= end) return;
    const has_output = close + 2 < end and tags[close + 1] == .arrow;
    const input = if (count == 1) inputs[0] else typeck.TY_ERROR;
    if (kind == .closure_ty) {
        const record = &self.out.closures.items[self.tctx.types.items(.a)[callable]];
        // Reborrow each argument using the bound's mutability and pointee,
        // even when the call supplies a mutable reference or a fixed array.
        for (inputs[0..count], 0..) |ty, i| {
            if (self.tctx.derefAll(ty) == typeck.TY_ERROR) continue;
            const tag = self.tctx.types.items(.tag)[ty];
            if (ty != typeck.TY_SLICE_U8 and tag != .ref_imm and tag != .ref_mut) continue;
            if (record.bound_inputs[i] != typeck.TY_ERROR and record.bound_inputs[i] != ty)
                return error.UnsupportedConstruct;
            record.bound_inputs[i] = ty;
        }
        if (!has_output) return;
        // A concrete bound takes precedence over a surrounding expression hint.
        const start = close + 2;
        var stop = start;
        var depth: usize = 0;
        while (stop < end) : (stop += 1) {
            switch (tags[stop]) {
                .lt, .l_paren, .l_bracket => depth += 1,
                .gt, .r_paren, .r_bracket, .shr => {
                    if (depth == 0) break;
                    depth -|= if (tags[stop] == .shr) @as(usize, 2) else 1;
                    if (depth == 0) {
                        stop += 1;
                        break;
                    }
                },
                .comma, .plus => if (depth == 0) break,
                else => {},
            }
        }
        const output = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, start, stop, &subst);
        const payload = if (self.tctx.types.items(.tag)[output] == .option_ty) self.tctx.types.items(.a)[output] else output;
        if (payload == typeck.TY_BOOL or self.tctx.isInt(payload))
            record.bound_output = output
        else if (self.tctx.types.items(.tag)[output] == .result_ty and
            self.tctx.isIoError(self.tctx.types.items(.b)[output]) and self.tctx.types.items(.a)[output] != typeck.TY_ERROR)
            record.bound_output = output;
    }
    if (!has_output) return;
    const output_tok = close + 2;
    if (output_tok + 3 < end and tags[output_tok + 1] == .lt and tags[output_tok + 3] == .gt and
        std.mem.eql(u8, resolve.tokText(target_src, lex, output_tok), "Vec"))
    {
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, output_tok + 2)) orelse return;
        const slot = genericIndex(params, sym) orelse return;
        if (types[slot] != typeck.TY_ERROR) return;
        const result = if (kind == .fn_ptr) self.tctx.extra_types.items[self.tctx.types.items(.a)[callable]] else try self.inferClosureRetType(self.tctx.types.items(.a)[callable], inputs[0..count], typeck.TY_ERROR);
        if (self.tctx.types.items(.tag)[result] == .vec_ty) types[slot] = self.tctx.types.items(.a)[result];
        return;
    }
    const bare = output_tok + 1 == end or switch (tags[output_tok + 1]) {
        .comma, .gt, .plus => true,
        else => false,
    };
    const data = self.tctx.types.items(.a)[callable];
    if (bare and tags[output_tok] == .ident) {
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, output_tok)) orelse return;
        const slot = genericIndex(params, sym) orelse return;
        if (types[slot] != typeck.TY_ERROR) return;
        const ret = if (kind == .fn_ptr) blk: {
            if (self.tctx.types.items(.b)[callable] != count) return error.UnsupportedConstruct;
            break :blk self.tctx.extra_types.items[data];
        } else try self.inferClosureRetType(data, inputs[0..count], hints[slot]);
        if (ret != typeck.TY_ERROR) types[slot] = ret;
        return;
    }
    if (close + 7 >= end or
        !std.mem.eql(u8, resolve.tokText(target_src, lex, close + 2), "Result") or tags[close + 3] != .lt or
        tags[close + 5] != .comma or tags[close + 7] != .gt) return;
    if (input == typeck.TY_ERROR) return;
    const ret = if (kind == .fn_ptr) blk: {
        if (self.tctx.types.items(.b)[callable] != 1) return error.UnsupportedConstruct;
        break :blk self.tctx.extra_types.items[data];
    } else try self.inferClosureRetType(data, &.{input}, typeck.TY_ERROR);
    if (self.tctx.types.items(.tag)[ret] != .result_ty) return;
    for ([_]u32{ close + 4, close + 6 }, [_]TypeId{ self.tctx.types.items(.a)[ret], self.tctx.types.items(.b)[ret] }) |tok, ty| {
        const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, tok)) orelse continue;
        const slot = genericIndex(params, sym) orelse continue;
        if (types[slot] == typeck.TY_ERROR) types[slot] = ty;
    }
}

// Walk the signature without constructing substituted types. Only the
// outer argument can unsize a buffer, never a field inside a container.
pub fn referencePointee(self: *FnLowerer, ty: TypeId) !?TypeId {
    // The compact &[u8] type has no explicit reference node.
    if (ty == typeck.TY_SLICE_U8) return try self.tctx.internSlice(self.gpa, typeck.TY_U8);
    return switch (self.tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut => self.tctx.derefType(ty),
        else => null,
    };
}

pub fn inferSourceType(self: *FnLowerer, params: typeck.GenericParamList, slots: *[4]TypeId, formal: TypeId, actual: TypeId, argument: bool) !void {
    // Bind &H to the actual pointee before matching a From impl or
    // specializing a call. internRef restores the compact &[u8] type.
    if (self.tctx.types.items(.tag)[formal] == .ref_imm) {
        const inner = self.tctx.derefType(formal);
        if (self.tctx.types.items(.tag)[inner] == .generic_param) {
            const source = try self.referencePointee(actual) orelse return;
            return inferCallType(self.tctx, params, slots, inner, source, false);
        }
    }
    inferCallType(self.tctx, params, slots, formal, actual, argument);
}

pub fn inferCallType(tc: *const typeck.TypeContext, params: typeck.GenericParamList, slots: *[4]TypeId, formal: TypeId, actual: TypeId, argument: bool) void {
    if (formal >= tc.types.len or actual >= tc.types.len or actual == typeck.TY_ERROR) return;
    const tags = tc.types.items(.tag);
    const left = tc.types.items(.a);
    const right = tc.types.items(.b);
    const ft = tags[formal];
    const at = tags[actual];
    if (ft == .generic_param) {
        const slot = genericIndex(params, @fromBackingInt(@intCast(left[formal]))) orelse return;
        if (slots[slot] == typeck.TY_ERROR) slots[slot] = actual;
        return;
    }
    // The canonical &[u8] has no reference or slice nodes to descend.
    if (actual == typeck.TY_SLICE_U8 and ft == .ref_imm and tags[left[formal]] == .slice) {
        inferCallType(tc, params, slots, left[left[formal]], typeck.TY_U8, false);
        return;
    }
    if (argument) {
        if (ft == .ref_mut and (at == .ref_imm or actual == typeck.TY_SLICE_U8)) return;
        const target = if (ft == .ref_imm or ft == .ref_mut) left[formal] else formal;
        if (tags[target] == .slice) {
            const source = if (at == .ref_imm or at == .ref_mut) left[actual] else actual;
            const elem = if (actual == typeck.TY_SLICE_U8) typeck.TY_U8 else switch (tags[source]) {
                .array, .slice => left[source],
                .vec_ty => if (right[source] == 0) left[source] else return,
                else => return,
            };
            inferCallType(tc, params, slots, left[target], elem, false);
            return;
        }
    }
    if (ft != at and !(ft == .ref_imm and at == .ref_mut)) return;
    if (tc.channelElem(formal)) |inner| {
        if (tc.structNameSym(formal) != tc.structNameSym(actual)) return;
        return inferCallType(tc, params, slots, inner, tc.channelElem(actual) orelse return, false);
    }
    if (tc.wrappingInner(formal)) |inner| {
        const concrete = tc.wrappingInner(actual) orelse return;
        return inferCallType(tc, params, slots, inner, concrete, false);
    }
    switch (ft) {
        .ptr_const, .ptr_mut, .ref_imm, .ref_mut, .slice, .option_ty, .set_ty, .cow_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty => inferCallType(tc, params, slots, left[formal], left[actual], false),
        .array, .box_ty, .vec_ty, .mutex_ty, .cell_ty, .range_ty => {
            if (right[formal] == right[actual])
                inferCallType(tc, params, slots, left[formal], left[actual], false);
        },
        .result_ty, .map_ty => {
            inferCallType(tc, params, slots, left[formal], left[actual], false);
            inferCallType(tc, params, slots, right[formal], right[actual], false);
        },
        .tuple => {
            if (right[formal] != right[actual]) return;
            const elems = tc.extra_types.items;
            for (0..right[formal]) |i|
                inferCallType(tc, params, slots, elems[left[formal] + i], elems[left[actual] + i], false);
        },
        .struct_ty, .enum_ty => {
            if (tc.boundElem(formal)) |elem| {
                inferCallType(tc, params, slots, elem, tc.boundElem(actual) orelse return, false);
                return;
            }
            if (receiverItem(tc, formal) != receiverItem(tc, actual)) return;
            const pattern = tc.nominalSubst(formal) orelse return;
            const instance = tc.nominalSubst(actual) orelse return;
            for (pattern.args[0..pattern.len], 0..) |inner, i| {
                const concrete = instance.lookup(pattern.params[i]) orelse continue;
                inferCallType(tc, params, slots, inner, concrete, false);
            }
        },
        else => {},
    }
}

pub fn resolveTypeNodeIn(self: *FnLowerer, row: resolve.ItemRow, node: NodeIndex) Allocator.Error!TypeId {
    if (node == parser.null_node) return typeck.TY_VOID;
    const fi = row.file_id;
    const ast_file = &self.ws.files.items(.ast)[fi];
    const desc = ast_file.nodes.get(node);
    const lex = &self.ws.files.items(.lexed)[fi];
    if (desc.tag == .ty_ptr) {
        const inner = try self.resolveTypeNodeIn(row, desc.lhs);
        return self.tctx.internPtr(self.gpa, inner, lex.tokens.items(.tag)[desc.main_tok + 1] == .kw_mut);
    }
    const ty = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, fi, node, &.{ .scope = row.scope });
    if (ty != typeck.TY_ERROR or desc.tag != .ty_path or desc.rhs <= desc.lhs) return ty;
    // Darwin LP64 aliases may come from a sysroot module without a loaded definition.
    const name = resolve.tokText(self.ws.files.items(.src)[fi], lex, desc.rhs - 1);
    const aliases = std.StaticStringMap(TypeId).initComptime(.{
        .{ "c_char", typeck.TY_I8 },      .{ "c_schar", typeck.TY_I8 },      .{ "c_uchar", typeck.TY_U8 },
        .{ "c_short", typeck.TY_I16 },    .{ "c_ushort", typeck.TY_U16 },    .{ "c_int", typeck.TY_I32 },
        .{ "c_uint", typeck.TY_U32 },     .{ "c_long", typeck.TY_I64 },      .{ "c_ulong", typeck.TY_U64 },
        .{ "c_longlong", typeck.TY_I64 }, .{ "c_ulonglong", typeck.TY_U64 }, .{ "size_t", typeck.TY_USIZE },
        .{ "ssize_t", typeck.TY_ISIZE },  .{ "off_t", typeck.TY_I64 },       .{ "c_void", typeck.TY_VOID },
    });
    return aliases.get(name) orelse ty;
}

pub fn externScalar(self: *FnLowerer, ty: TypeId, value: ValueId) !ValueId {
    return self.maskToWidth(try self.signExtendFromType(value, ty), ty);
}

// The Debug JIT inherits Zig's crash reporter, which turns synchronous
// faults into SIGABRT. Drop only that handler in the forked test process.
fn forkTestProcess(reporter: usize) callconv(.c) c_int {
    const pid = std.c.fork();
    if (pid != 0) return pid;
    const posix = std.posix;
    for ([_]posix.SIG{ .BUS, .SEGV, .ILL, .FPE }) |sig| {
        var action: posix.Sigaction = undefined;
        posix.sigaction(sig, null, &action);
        if (@intFromPtr(action.handler.sigaction) == reporter) {
            posix.sigaction(sig, &.{ .handler = .{ .handler = posix.SIG.DFL }, .mask = posix.sigemptyset(), .flags = 0 }, null);
        }
    }
    return pid;
}

pub fn emitExternCall(self: *FnLowerer, row: resolve.ItemRow, args: []const NodeIndex) anyerror!Val {
    const decl = self.ws.files.items(.ast)[row.file_id].fnInfo(row.ast_node);
    var values: [8]ValueId = undefined;
    if (args.len > values.len) return error.TooManyParams;
    const nodes = &self.ws.files.items(.ast)[row.file_id].nodes;
    const tags = self.ws.files.items(.lexed)[row.file_id].tokens.items(.tag);
    const variadic = decl.params.len != 0 and tags[nodes.items(.main_tok)[decl.params[decl.params.len - 1]]] == .dot_dot_dot;
    const fixed = decl.params.len - @as(usize, @intFromBool(variadic));
    if (args.len < fixed or (!variadic and args.len != fixed)) return error.UnsupportedConstruct;
    for (args, 0..) |arg, i| {
        const hint = if (i < fixed) try self.resolveTypeNodeIn(row, nodes.items(.rhs)[decl.params[i]]) else typeck.TY_ERROR;
        const v = try lowerArgument(self, arg, hint) orelse return self.poisonVal();
        const ty = if (i < fixed) hint else v.ty;
        if (isRawPointer(self.tctx, ty) or isPtrType(self.tctx, ty)) {
            values[i] = try self.toScalar(v);
            continue;
        }
        if (ty < typeck.TY_BOOL or ty > typeck.TY_ISIZE) return error.UnsupportedConstruct;
        values[i] = if (i >= fixed and (ty == typeck.TY_I8 or ty == typeck.TY_I16))
            try self.signExtendFromType(try self.toScalar(v), ty)
        else
            try self.externScalar(ty, try self.toScalar(v));
    }
    const ret = try self.resolveTypeNodeIn(row, decl.ret_ty);
    const ir: IrType = switch (ret) {
        typeck.TY_VOID, typeck.TY_NEVER => .void,
        typeck.TY_BOOL...typeck.TY_ISIZE => .u64,
        else => if (isPtrType(self.tctx, ret)) .ptr else return error.UnsupportedConstruct,
    };
    const name = row.link_name orelse self.ws.interner.get(row.name);
    const result = if (runtime_helpers.NestedJit.supported and self.opts.test_panic_addr != 0 and args.len == 1 and std.mem.eql(u8, name, "pthread_jit_write_protect_np")) blk: {
        const target = try self.b.constTyped(.ptr, @intFromPtr(&runtime_helpers.NestedJit.protect));
        break :blk try self.b.callIndirect(target, ir, values[0..1]);
    } else if (@import("builtin").os.tag != .windows and std.options.enable_segfault_handler and self.opts.test_panic_addr != 0 and args.len == 0 and ret == typeck.TY_I32 and std.mem.eql(u8, name, "fork")) blk: {
        var action: std.posix.Sigaction = undefined;
        std.posix.sigaction(.SEGV, null, &action);
        const reporter = try self.b.constU64(@intFromPtr(action.handler.sigaction));
        const target = try self.b.constTyped(.ptr, @intFromPtr(&forkTestProcess));
        break :blk try self.b.callIndirect(target, ir, &.{reporter});
    } else blk: {
        const sym = try self.out.module.internExternSym(self.gpa, name);
        break :blk try self.b.callIndirect(try self.b.externAddr(sym), ir, values[0..args.len]);
    };
    // A diverging foreign call has no result and no normal successor.
    if (ret == typeck.TY_NEVER) try self.emitTrap(101);
    if (ir == .void) return .{ .kind = .void_val, .ty = ret };
    return .{ .kind = .scalar, .ty = ret, .val = try self.externScalar(ret, result) };
}

pub fn pathTurbofish(self: *const FnLowerer, segs: PathSegs, end: u32) ?[2]u32 {
    return segmentTurbofish(self.lexed(), segs.toks[segs.len - 1], end);
}

pub const VariantInference = struct { file: FileId, ctx: *const InferenceContext };

// The enum arguments can appear on either the owner or the variant.
pub fn variantHint(self: *FnLowerer, segs: PathSegs, end: u32, hint: TypeId, comptime kind: typeck.TypeTag, inference: ?VariantInference) !TypeId {
    const fi = if (inference) |inf| inf.file else self.file_id;
    const l = &self.ws.files.items(.lexed)[fi];
    const leaf = segs.toks[segs.len - 1];
    const tf = segmentTurbofish(l, leaf, end) orelse blk: {
        if (segs.len < 2) return hint;
        break :blk segmentTurbofish(l, segs.toks[segs.len - 2], leaf - 1) orelse return hint;
    };
    var types = [2]TypeId{ typeck.TY_ERROR, typeck.TY_ERROR };
    if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == kind) {
        types[0] = if (kind == .enum_ty) self.tctx.boundElem(hint) orelse typeck.TY_ERROR else self.tctx.types.items(.a)[hint];
        if (kind == .result_ty) types[1] = self.tctx.types.items(.b)[hint];
    }
    var cursor = tf[0];
    const count = if (kind == .result_ty) 2 else 1;
    for (types[0..count]) |*ty| {
        const span = typeck.nextGenericArg(l.tokens.items(.tag), &cursor, tf[1]) orelse break;
        if (span[1] == span[0] + 1 and std.mem.eql(u8, resolve.tokText(self.ws.files.items(.src)[fi], l, span[0]), "_")) continue;
        ty.* = if (inference) |inf|
            try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, span[0], span[1], &substWithUses(inf.ctx.subst, &inf.ctx.use_aliases))
        else
            try self.resolveTypeSpan(span[0], span[1]);
    }
    if (kind == .enum_ty) return self.tctx.internBound(self.gpa, self.ws, types[0]);
    return if (kind == .result_ty) self.tctx.internResult(self.gpa, types[0], types[1]) else self.tctx.internOption(self.gpa, types[0]);
}

pub fn segmentTurbofish(l: *const lexer.LexResult, segment: u32, end: u32) ?[2]u32 {
    const lt = segment + 2;
    const tags = l.tokens.items(.tag);
    // The parser ends the path immediately after the matching closing angle.
    if (lt + 1 < end and end <= tags.len and tags[lt - 1] == .colon_colon and
        tags[lt] == .lt and (tags[end - 1] == .gt or tags[end - 1] == .shr))
        return .{ lt + 1, end - 1 };
    return null;
}

pub fn evalConstArg(self: *FnLowerer, start: u32, end: u32) ?u64 {
    const tags = self.lexed().tokens.items(.tag);
    const braced = end == start + 3 and tags[start] == .l_brace and tags[end - 1] == .r_brace;
    if (!braced and end != start + 1) return null;
    const txt = self.tokSlice(if (braced) start + 1 else start);
    if (typeck.parseRustInt(txt)) |value| return value;
    const sym = self.ws.interner.lookup(txt) orelse return null;
    if (self.subst.lookupConst(sym)) |value| return value;
    const item = self.lookupScopedConst(sym) orelse return null;
    if (self.res.items.items(.kind)[item] != .const_def) return null;
    const file = self.res.items.items(.file_id)[item];
    const decl = self.res.items.items(.ast_node)[item];
    const expr = self.ws.files.items(.ast)[file].nodes.items(.rhs)[decl];
    if (expr == parser.null_node) return null;
    return typeck.evalConstU64(self.ws, self.res, self.tctx, file, expr, null, 0);
}

pub fn parseFnArgs(
    self: *FnLowerer,
    gparams: typeck.GenericParamList,
    turbofish: ?[2]u32,
    type_args: *[4]TypeId,
    const_args: *[4]u64,
    has_const_arg: *[4]bool,
) !void {
    const tf = turbofish orelse return;
    const tags = self.lexed().tokens.items(.tag);
    var cursor = tf[0];
    var c_idx: usize = 0;
    var t_idx: usize = 0;
    for (0..gparams.len) |g_idx| {
        const span = typeck.nextGenericArg(tags, &cursor, tf[1]) orelse break;
        if (gparams.is_const[g_idx]) {
            if (c_idx < const_args.len) {
                if (self.evalConstArg(span[0], span[1])) |value| {
                    const_args[c_idx] = value;
                    has_const_arg[c_idx] = true;
                }
                c_idx += 1;
            }
        } else if (t_idx < type_args.len) {
            type_args[t_idx] = try self.resolveTypeSpan(span[0], span[1]);
            t_idx += 1;
        }
    }
}

/// Infer generic and impl Trait arguments before selecting the callee ABI.
pub fn emitGenericItemCall(
    self: *FnLowerer,
    item_id: ItemId,
    self_ty: TypeId,
    self_recv: ?Val,
    arg_nodes: []const NodeIndex,
    turbofish: ?[2]u32,
    hint_ty: TypeId,
) anyerror!Val {
    const fi = self.res.items.items(.file_id)[item_id];
    const node = self.res.items.items(.ast_node)[item_id];
    const target_ast = &self.ws.files.items(.ast)[fi];
    const finfo = target_ast.fnInfo(node);
    if (finfo.body == parser.null_node and self.res.items.items(.is_foreign)[item_id] and self.res.items.items(.kind)[item_id] == .fn_def) {
        if (self_recv != null) return error.UnsupportedConstruct;
        return self.emitExternCall(self.res.items.get(item_id), arg_nodes);
    }
    const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
    const gparams = if (self.tctx.fn_sigs.get(item_id)) |sig| try sig.withInputs(declared) else declared;

    // A constructor can depend on impl generics even when the function declares none.
    var owner_ty = self_ty;
    var effective_recv = self_recv;
    var effective_args = arg_nodes;
    if (effective_recv == null and finfo.params.len != 0 and
        target_ast.nodes.items(.lhs)[finfo.params[0]] == parser.null_node and effective_args.len != 0)
    {
        const recv_val = try self.lowerExpr(effective_args[0]);
        if (self.recovering and recv_val.ty == typeck.TY_ERROR) return self.poisonVal();
        effective_recv = recv_val;
        effective_args = effective_args[1..];
        const recv_owner = receiverItem(self.tctx, owner_ty);
        if (recv_owner != NONE and self.instantiatedOwner(recv_owner, owner_ty) == null) {
            if (self.instantiatedOwner(recv_owner, recv_val.ty)) |inst| owner_ty = inst;
        }
    }
    const impl_node = self.res.items.items(.impl_node)[item_id];
    var owner_params: typeck.GenericParamList = .{};
    const owner_item = if (effective_recv == null and !self.res.items.items(.is_blanket)[item_id]) receiverItem(self.tctx, owner_ty) else NONE;
    if (owner_item != NONE and self.instantiatedOwner(owner_item, owner_ty) == null) {
        const expected_owner = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            hint_ty;
        if (self.instantiatedOwner(owner_item, expected_owner)) |expected| {
            owner_ty = expected;
        } else if (effective_args.len != 0) {
            owner_params = if (impl_node != parser.null_node)
                try typeck.extractImplGenericParams(self.gpa, self.ws, fi, impl_node)
            else
                try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[owner_item], self.res.items.items(.ast_node)[owner_item]);
        }
    }
    if (gparams.len == 0 and owner_params.len == 0) {
        const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, @splat(typeck.TY_ERROR));
        return self.emitDirectCall(callee_id, effective_recv, effective_args);
    }

    var eval_args: [max_params]Val = undefined;
    if (effective_args.len > max_params) return error.TooManyParams;
    const n_args = effective_args.len;
    const params: []const typeck.FnParamSig = if (self.tctx.fn_sigs.get(item_id)) |sig|
        self.tctx.fnSigParams(sig)
    else
        &.{};
    const first_arg: usize = @intFromBool(params.len != 0 and params[0].is_self);
    for (0..n_args) |ai| {
        const pi = first_arg + ai;
        const arg_hint = if (pi < params.len and pi < finfo.params.len) blk: {
            const ty_node = target_ast.nodes.items(.rhs)[finfo.params[pi]];
            if (ty_node != parser.null_node and target_ast.nodes.items(.tag)[ty_node] == .ty_impl_trait)
                break :blk params[pi].bound_hint;
            // A sibling parameter can be generic while a slice already
            // fixes the element type needed to lower an array literal.
            if (self.tctx.sliceElemType(params[pi].ty)) |elem| {
                if (elem != typeck.TY_ERROR and elem < self.tctx.types.len) {
                    const elem_tag = self.tctx.types.items(.tag)[elem];
                    if (elem_tag != .generic_param and elem_tag != .type_var)
                        break :blk params[pi].ty;
                }
            }
            break :blk typeck.TY_ERROR;
        } else typeck.TY_ERROR;
        eval_args[ai] = try self.lowerExprWithHint(effective_args[ai], arg_hint);
        if (!isPtrType(self.tctx, arg_hint)) try self.consumeLocal(effective_args[ai], .move);
        if (self.recovering and eval_args[ai].ty == typeck.TY_ERROR) return self.poisonVal();
        if (pi < finfo.params.len and self.iterators.contains(eval_args[ai].val)) {
            const param = target_ast.nodes.items(.rhs)[finfo.params[pi]];
            if (param == parser.null_node) continue;
            const tag = target_ast.nodes.items(.tag)[param];
            const param_ty = if (pi < params.len) params[pi].ty else typeck.TY_ERROR;
            const cursor = self.tctx.types.items(.tag)[param_ty] == .vec_ty and self.tctx.types.items(.b)[param_ty] == 1;
            const generic = param_ty == typeck.TY_ERROR or self.tctx.types.items(.tag)[param_ty] == .generic_param or self.tctx.types.items(.tag)[param_ty] == .type_var;
            if (tag == .ty_impl_trait or (tag == .ty_path and (generic or cursor))) {
                const item_hint = if (tag == .ty_impl_trait)
                    try self.iteratorBoundItem(fi, target_ast.nodes.items(.lhs)[param])
                else if (cursor)
                    self.bufferElem(param_ty)
                else
                    typeck.TY_ERROR;
                // A next-only object cannot implement reverse traversal or exact length.
                const needs_cursor = blk: {
                    if (cursor) break :blk true;
                    const lex = &self.ws.files.items(.lexed)[fi];
                    const src = self.ws.files.items(.src)[fi];
                    const tags = lex.tokens.items(.tag);
                    const bound = target_ast.nodes.items(.lhs)[param];
                    if (bound == parser.null_node or finfo.body == parser.null_node) break :blk false;
                    const is_impl = tag == .ty_impl_trait;
                    if (is_impl and target_ast.nodes.items(.tag)[bound] != .ty_path) break :blk false;
                    var i = if (is_impl) target_ast.nodes.items(.lhs)[bound] else finfo.name_tok + 1;
                    const end = if (is_impl) target_ast.nodes.items(.rhs)[bound] else target_ast.nodes.items(.main_tok)[finfo.body];
                    while (i < end) : (i += 1) {
                        if (!is_impl) {
                            if (tags[i] == .l_paren) {
                                while (i < end and tags[i] != .kw_where) i += 1;
                                continue;
                            }
                            if (i + 2 >= end or tags[i + 1] != .colon or
                                !std.mem.eql(u8, resolve.tokText(src, lex, i), resolve.tokText(src, lex, bound))) continue;
                            i += 2;
                        }
                        var depth: u32 = 0;
                        while (i < end) : (i += 1) {
                            switch (tags[i]) {
                                .lt, .l_paren, .l_bracket => depth += 1,
                                .gt, .r_paren, .r_bracket => if (depth == 0) break else {
                                    depth -= 1;
                                },
                                .shr => if (depth < 2) break else {
                                    depth -= 2;
                                },
                                .comma => if (depth == 0) break,
                                else => if (depth == 0) {
                                    const name = resolve.tokText(src, lex, i);
                                    if (std.mem.eql(u8, name, "DoubleEndedIterator") or std.mem.eql(u8, name, "ExactSizeIterator")) break :blk true;
                                },
                            }
                        }
                    }
                    break :blk false;
                };
                if (needs_cursor) {
                    eval_args[ai] = try self.iteratorArgument(eval_args[ai], item_hint);
                } else {
                    const spec = self.iterators.get(eval_args[ai].val) orelse return error.UnsupportedConstruct;
                    eval_args[ai] = try self.reifyLazyIterator(spec, item_hint) orelse return error.UnsupportedConstruct;
                }
            }
        }
    }

    var type_args: [4]TypeId = @splat(typeck.TY_ERROR);
    var const_args: [4]u64 = @splat(0);
    var has_const_arg: [4]bool = @splat(false);

    try self.parseFnArgs(declared, turbofish, &type_args, &const_args, &has_const_arg);

    // A try expression may supply either the wrapper or just its success type.
    if (hint_ty < self.tctx.types.len and finfo.ret_ty != parser.null_node) infer_array: {
        const htag = self.tctx.types.items(.tag)[hint_ty];
        const payload = if (htag == .result_ty or htag == .option_ty) self.tctx.types.items(.a)[hint_ty] else hint_ty;
        if (payload >= self.tctx.types.len) break :infer_array;
        const array = switch (self.tctx.types.items(.tag)[payload]) {
            .ref_imm, .ref_mut => self.tctx.derefType(payload),
            else => payload,
        };
        if (array >= self.tctx.types.len or self.tctx.types.items(.tag)[array] != .array) break :infer_array;

        const lex = &self.ws.files.items(.lexed)[fi];
        const src = self.ws.files.items(.src)[fi];
        const tags = lex.tokens.items(.tag);
        const ret = target_ast.nodes.get(finfo.ret_ty);
        var elem: ?u32 = null;
        var len_tok: u32 = undefined;
        if (ret.tag == .ty_array) {
            if (ret.rhs == parser.null_node or ret.lhs == parser.null_node) break :infer_array;
            var length = target_ast.nodes.get(ret.rhs);
            while (length.tag == .expr_paren and length.lhs != parser.null_node)
                length = target_ast.nodes.get(length.lhs);
            if (length.tag != .expr_path or length.rhs != length.lhs + 1) break :infer_array;
            len_tok = length.lhs;
            const inner = target_ast.nodes.get(ret.lhs);
            if (inner.tag == .ty_path and inner.rhs == inner.lhs + 1) elem = inner.lhs;
        } else if (ret.tag == .ty_path) {
            // Generic arguments of a path are stored as token spans.
            var leaf = ret.lhs;
            while (leaf + 2 < ret.rhs and tags[leaf + 1] == .colon_colon) leaf += 2;
            if (leaf >= ret.rhs) break :infer_array;
            const name = resolve.tokText(src, lex, leaf);
            if (!std.mem.eql(u8, name, "Result") and !std.mem.eql(u8, name, "Option")) break :infer_array;
            var cursor = leaf + 2;
            if (cursor >= ret.rhs or tags[leaf + 1] != .lt) break :infer_array;
            const span = typeck.nextGenericArg(tags, &cursor, ret.rhs - 1) orelse break :infer_array;
            const end = span[1];
            if (end < span[0] + 5 or tags[span[0]] != .l_bracket or tags[end - 1] != .r_bracket or tags[end - 3] != .semi) break :infer_array;
            len_tok = end - 2;
            if (end == span[0] + 5) elem = span[0] + 1;
        } else break :infer_array;

        if (elem) |tok| {
            const sym = try self.ws.interner.intern(self.gpa, resolve.tokText(src, lex, tok));
            if (genericIndex(declared, sym)) |slot| {
                if (type_args[slot] == typeck.TY_ERROR) type_args[slot] = self.tctx.types.items(.a)[array];
            }
        }
        const length_name = resolve.tokText(src, lex, len_tok);
        var slot: usize = 0;
        for (0..declared.len) |gi| {
            if (!declared.is_const[gi]) continue;
            if (slot >= const_args.len) break;
            if (!has_const_arg[slot] and std.mem.eql(u8, self.ws.interner.get(declared.syms[gi]), length_name)) {
                const_args[slot] = self.tctx.types.items(.b)[array];
                has_const_arg[slot] = true;
                break;
            }
            slot += 1;
        }
    }

    // 3. Bind explicit generic type params & `impl Trait` params from evaluated arguments!
    var inferred_owner: typeck.TypeSubst = .{};
    inferred_owner.setItemScope(self.res, item_id);
    var owner_slots: [4]TypeId = @splat(typeck.TY_ERROR);
    var arg_cursor: usize = 0;
    for (finfo.params) |pnode| {
        const p_lhs = target_ast.nodes.items(.lhs)[pnode];
        const p_rhs = target_ast.nodes.items(.rhs)[pnode];
        if (p_lhs == parser.null_node) continue; // skip `self`
        if (arg_cursor >= n_args) break;
        const actual_ty = eval_args[arg_cursor].ty;
        const param_index = first_arg + arg_cursor;
        arg_cursor += 1;
        if (gparams.len != 0 and param_index < params.len) {
            try self.inferSourceType(gparams, &type_args, params[param_index].ty, actual_ty, true);
        }

        if (owner_params.len != 0 and param_index < params.len)
            inferCallType(self.tctx, owner_params, &owner_slots, params[param_index].ty, actual_ty, true);

        // A parameter such as this: &Owner<T, F> carries the entire
        // impl substitution, even when the result is only &T.
        if (owner_params.len != 0 and owner_ty == self_ty and param_index < params.len and
            receiverItem(self.tctx, params[param_index].ty) == owner_item)
        {
            if (self.instantiatedOwner(owner_item, actual_ty)) |candidate| owner_ty = candidate;
        }

        // A bare name may denote a constructor's owner parameter or
        // resolve to a same-named item outside the function's scope.
        if (p_rhs == parser.null_node or target_ast.nodes.items(.tag)[p_rhs] != .ty_path) continue;
        const ps = target_ast.nodes.items(.lhs)[p_rhs];
        if (target_ast.nodes.items(.rhs)[p_rhs] != ps + 1) continue;
        const ptxt = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], ps);
        const psym = try self.ws.interner.intern(self.gpa, ptxt);
        for (0..owner_params.len) |gi| {
            if (!owner_params.is_const[gi] and owner_params.syms[gi] == psym and inferred_owner.lookup(psym) == null)
                inferred_owner.add(psym, actual_ty);
        }
        if (genericIndex(gparams, psym)) |slot| {
            if (type_args[slot] == typeck.TY_ERROR) type_args[slot] = actual_ty;
        }
    }

    if (declared.len != 0)
        try self.inferWhereOutputs(item_id, owner_ty, eval_args[0..n_args], hint_ty, gparams, &type_args);

    // A callback's output can be constrained only by the expected result,
    // e.g. a function taking F: FnOnce() -> T and returning Result<T, E>.
    if (hint_ty < self.tctx.types.len and (self.tctx.types.items(.tag)[hint_ty] == .result_ty or self.tctx.types.items(.tag)[hint_ty] == .enum_ty or self.tctx.channelElem(hint_ty) != null)) {
        if (self.tctx.fn_sigs.get(item_id)) |sig| {
            inferCallType(self.tctx, gparams, &type_args, sig.ret_ty, hint_ty, false);
        }
    }

    for (owner_params.syms[0..owner_params.len]) |sym| {
        const index = genericIndex(owner_params, sym) orelse continue;
        if (owner_slots[index] != typeck.TY_ERROR and inferred_owner.lookup(sym) == null)
            inferred_owner.add(sym, owner_slots[index]);
    }
    if (owner_item != NONE and owner_params.len != 0 and inferred_owner.len == 0 and owner_ty == self_ty) {
        if (self.fieldOwner(owner_item)) |field_ty| owner_ty = field_ty;
    }
    // Self has no argument syntax. Resolve the header with inferred arguments first.
    const owner_node = if (impl_node != parser.null_node) target_ast.implInfo(impl_node).self_ty else finfo.ret_ty;
    if (owner_ty == self_ty and inferred_owner.len != 0 and owner_node != parser.null_node) {
        const ret = try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, owner_node, &inferred_owner);
        if (receiverItem(self.tctx, ret) == owner_item) owner_ty = self.tctx.derefAll(ret);
    }
    for (eval_args[0..n_args]) |arg| {
        if (self.tctx.types.items(.tag)[arg.ty] == .ref_mut and self.iterators.contains(arg.val)) {
            const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item_id, owner_ty, type_args, const_args, true);
            return self.inlineIteratorCall(&spec, effective_recv, eval_args[0..n_args]);
        }
    }
    const callee_id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, type_args, const_args);
    return self.emitPreEvaluatedCall(callee_id, effective_recv, eval_args[0..n_args]);
}

pub fn emitFnPointerCall(self: *FnLowerer, callee: Val, args: []const NodeIndex) anyerror!Val {
    // A borrowed owner points at the pair. Stop loading at the dyn object.
    const ptr = try self.loadThroughRefs(callee);
    const erased = ptr.kind == .dyn_obj;
    const skip: usize = @intFromBool(erased);
    const signature = if (erased) self.tctx.types.items(.a)[self.tctx.derefType(ptr.ty)] else ptr.ty;
    if (args.len + skip > max_params) return error.TooManyParams;
    if (args.len != self.tctx.types.items(.b)[signature]) return error.UnsupportedConstruct;
    const start = self.tctx.types.items(.a)[signature];
    var spec: MonoFnSpec = .{
        .kind = .fn_item,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_ERROR,
        .ret_ty = self.tctx.extra_types.items[start],
        .param_len = @intCast(args.len + skip),
    };
    const code = if (erased) ptr.len else ptr.val;
    const env: ?Val = if (erased) blk: {
        const env_ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true);
        spec.params[0] = .{ .name = .empty, .ty = env_ty, .is_self = true, .self_is_ref = true };
        break :blk .{ .kind = .scalar, .ty = env_ty, .val = ptr.val };
    } else null;
    var values: [max_params]Val = undefined;
    for (args, 0..) |arg, i| {
        const ty = self.tctx.extra_types.items[start + 1 + i];
        spec.params[i + skip] = .{ .name = .empty, .ty = ty, .is_self = false, .self_is_ref = false };
        values[i] = try lowerArgument(self, arg, ty) orelse return self.poisonVal();
        if (!isPtrType(self.tctx, ty)) try self.consumeLocal(arg, .move);
    }
    const abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    if (erased and self.tctx.types.items(.tag)[ptr.ty] == .ref_imm) {
        // A borrowed function item carries code but no environment.
        const plain = try self.b.createBlock();
        const captured = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, ptr.val, try self.b.constU64(0)), plain, captured);
        var exit = InlineExit{ .body = parser.null_node, .ty = spec.ret_ty };
        self.b.switchToBlock(captured);
        try self.b.sealBlock(captured);
        try self.finishInlineReturn(&exit, try self.emitAbiCall(spec, abi, code, env, values[0..args.len]));
        self.b.switchToBlock(plain);
        try self.b.sealBlock(plain);
        spec.param_len -= 1;
        for (0..args.len) |i| spec.params[i] = spec.params[i + 1];
        const plain_abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
        try self.finishInlineReturn(&exit, try self.emitAbiCall(spec, plain_abi, code, null, values[0..args.len]));
        self.b.switchToBlock(exit.join.?);
        try self.b.sealBlock(exit.join.?);
        if (exit.ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(exit.slot, 0, exit.ty);
    }
    return self.emitAbiCall(spec, abi, code, env, values[0..args.len]);
}

pub fn emitDirectCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, arg_nodes: []const NodeIndex) anyerror!Val {
    const spec = self.out.fn_specs.items[callee_id];
    var eval_args: [max_params]Val = undefined;
    var n_eval: usize = 0;

    var arg_idx: usize = 0;
    for (spec.params[0..spec.param_len]) |p| {
        if (p.is_self) continue;
        if (arg_idx >= arg_nodes.len) break;
        eval_args[n_eval] = try lowerArgument(self, arg_nodes[arg_idx], p.ty) orelse return self.poisonVal();
        if (!isPtrType(self.tctx, p.ty)) try self.consumeLocal(arg_nodes[arg_idx], .move);
        if (p.ty < self.tctx.types.len and self.tctx.types.items(.tag)[p.ty] == .vec_ty and self.tctx.types.items(.b)[p.ty] == 1)
            eval_args[n_eval] = try self.iteratorArgument(eval_args[n_eval], self.bufferElem(p.ty));
        n_eval += 1;
        arg_idx += 1;
    }
    return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_eval]);
}

pub fn emitPreEvaluatedCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
    return self.emitAbiCall(self.out.fn_specs.items[callee_id], self.out.fn_abis.items[callee_id], null, self_recv, eval_args);
}

pub fn emitAbiCall(self: *FnLowerer, spec: MonoFnSpec, callee_abi: FnAbi, indirect: ?ValueId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
    if (self.recovering) {
        if (self_recv) |recv| if (recv.ty == typeck.TY_ERROR) return self.poisonVal();
        for (eval_args) |arg| if (arg.ty == typeck.TY_ERROR) return self.poisonVal();
    }
    var call_args: [max_ssa_params]ValueId = undefined;
    var n_args: usize = 0;

    var sret_slot: ValueId = NONE;
    if (callee_abi.has_sret) {
        const layout = self.tctx.layoutOf(callee_abi.ret_ty);
        sret_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
        call_args[n_args] = sret_slot;
        n_args += 1;
    }

    var arg_idx: usize = 0;
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) {
            if (!p.is_self and arg_idx < eval_args.len) arg_idx += 1;
            continue;
        }
        const v: Val = if (p.is_self) blk: {
            var receiver = self_recv orelse return error.UnsupportedConstruct;
            // A ref binding on a borrowed closure argument can supply &&T
            // to a method whose &self ABI expects just &T.
            if (p.self_is_ref and self.tctx.derefAll(receiver.ty) == self.tctx.derefAll(p.ty)) {
                const target = self.tctx.derefType(p.ty);
                // Borrow the descriptor or reference itself, including &self when Self = &T.
                const target_tag = self.tctx.types.items(.tag)[target];
                if (receiver.ty == target and !isPairType(self.tctx, p.ty) and
                    (receiver.kind == .dyn_obj or target_tag == .ref_imm or target_tag == .ref_mut or isRawPointer(self.tctx, target)))
                {
                    // A returned iterator can retain &self beyond this frame.
                    if (receiver.kind == .dyn_obj) {
                        if (@import("expr.zig").takeMethodRecvPlace(self, target)) |ptr|
                            break :blk Val{ .kind = .scalar, .ty = p.ty, .val = ptr };
                    }
                    break :blk try self.referenceValue(receiver, self.tctx.types.items(.tag)[p.ty] == .ref_mut);
                }
                // Owned primitives and fieldless enum discriminants need storage for &self.
                if (receiver.ty == target and target != p.ty and
                    (self.tctx.types.items(.tag)[target] == .prim or
                        (self.tctx.types.items(.tag)[target] == .enum_ty and !self.tctx.enumHasPayload(target))) and
                    !isPairType(self.tctx, p.ty))
                {
                    const layout = self.tctx.layoutOf(target);
                    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                    try self.emitStoreTyped(slot, 0, target, receiver);
                    break :blk .{ .kind = .scalar, .ty = p.ty, .val = slot };
                }
                while (receiver.kind == .scalar and receiver.ty != p.ty) {
                    const inner = self.tctx.derefType(receiver.ty);
                    if (inner == receiver.ty or inner == target) break;
                    receiver = try self.emitLoadTyped(receiver.val, 0, inner);
                }
            }
            if (!p.self_is_ref and self.tctx.derefAll(receiver.ty) == p.ty)
                break :blk try self.loadThroughRefs(receiver);
            break :blk receiver;
        } else blk: {
            if (arg_idx >= eval_args.len) return error.UnsupportedConstruct;
            const a_val = eval_args[arg_idx];
            arg_idx += 1;
            break :blk a_val;
        };

        if (isPairType(self.tctx, p.ty)) {
            const sl = try self.coercePair(v, p.ty);
            if (!isPairKind(sl.kind)) return error.UnsupportedConstruct;
            call_args[n_args] = sl.val;
            call_args[n_args + 1] = sl.len;
            n_args += 2;
        } else if (self.tctx.isAggregate(p.ty) and !p.self_is_ref) {
            const layout = self.tctx.layoutOf(p.ty);
            const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(copy_slot, 0, p.ty, v);
            call_args[n_args] = copy_slot;
            n_args += 1;
        } else {
            call_args[n_args] = try self.toScalar(try self.coercePair(v, p.ty));
            n_args += 1;
        }
    }

    if (callee_abi.needsPack()) {
        const overflow = call_args[pack_index..n_args];
        const pack = try self.emitEntryAlloca(@intCast(overflow.len * 8), 8);
        for (overflow, 0..) |value, i| try self.b.store64(pack, value, @intCast(i * 8));
        call_args[pack_index] = pack;
    }
    const physical_args = call_args[0..callee_abi.physicalCount()];
    const ret_v = if (indirect) |addr|
        try self.b.callIndirect(addr, callee_abi.ssa_ret_type, physical_args)
    else
        try self.b.call(callee_abi.fn_id, callee_abi.ssa_ret_type, physical_args);
    if (callee_abi.has_sret) {
        if (isPairType(self.tctx, callee_abi.ret_ty)) {
            return self.emitLoadTyped(sret_slot, 0, callee_abi.ret_ty);
        }
        return .{ .kind = .agg_ptr, .ty = callee_abi.ret_ty, .val = sret_slot };
    }
    if (callee_abi.ssa_ret_type == .void) {
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    return .{ .kind = .scalar, .ty = callee_abi.ret_ty, .val = ret_v };
}

// =========================================================================
// Unified Recursive Pattern Matching & Binding Engine
// =========================================================================

fn removeDirAll(self: *FnLowerer, path: Val) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const rc = self.allocVarId();
    const validate = try b.createBlock();
    const inspect = try b.createBlock();
    const classify = try b.createBlock();
    const remove = try b.createBlock();
    const failed = try b.createBlock();
    const done = try b.createBlock();
    const buf = try self.emitEntryAlloca(1024, 8);
    const stat = try self.emitEntryAlloca(144, 8);
    try b.writeVar(rc, b.current_block, try b.sub(zero, try b.constU64(63))); // ENAMETOOLONG
    try b.branch(try b.cmp(.cmp_ult, path.len, try b.constU64(1024)), validate, done);
    b.switchToBlock(validate);
    try b.sealBlock(validate);
    try b.writeVar(rc, validate, try b.sub(zero, try b.constU64(22))); // EINVAL
    const nul = try b.memchr(path.val, zero, path.len);
    try b.branch(try b.cmp(.cmp_ult, nul, path.len), done, inspect);

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const copy = try self.out.module.internExternSym(self.gpa, "memcpy");
    _ = try b.callIndirect(try b.externAddr(copy), .ptr, &.{ buf, path.val, path.len });
    try b.store8(try b.gep(buf, path.len, 1), zero, 0);
    const status = try b.syscall(340, &.{ buf, stat }); // Darwin lstat64
    try b.writeVar(rc, inspect, status);
    try b.branch(try b.cmp(.cmp_lt, status, zero), done, classify);

    // removefile also accepts regular files. Only recurse on directories and
    // remove a root symlink itself without visiting its target.
    b.switchToBlock(classify);
    try b.sealBlock(classify);
    const mode = try b.bitAnd(try b.load32(stat, 4), try b.constU64(0xf000));
    const directory = try b.cmp(.cmp_eq, mode, try b.constU64(0x4000));
    const link = try b.cmp(.cmp_eq, mode, try b.constU64(0xa000));
    try b.writeVar(rc, classify, try b.sub(zero, try b.constU64(20))); // ENOTDIR
    try b.branch(try b.bitOr(directory, link), remove, done);
    b.switchToBlock(remove);
    try b.sealBlock(remove);
    const flags = try b.select(.u64, directory, try b.constU64(1), zero); // REMOVEFILE_RECURSIVE
    const sym = try self.out.module.internExternSym(self.gpa, "removefile");
    const result = try b.callIndirect(try b.externAddr(sym), .u64, &.{ buf, zero, flags });
    try b.writeVar(rc, remove, zero);
    try b.branch(try b.cmp(.cmp_ne, try self.maskToWidth(result, typeck.TY_I32), zero), failed, done);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    const errno = try self.out.module.internExternSym(self.gpa, "__error");
    const ptr = try b.callIndirect(try b.externAddr(errno), .ptr, &.{});
    try b.writeVar(rc, failed, try b.sub(zero, try b.load32(ptr, 0)));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(ty, try b.readVar(rc, done));
}

fn netSingleField(self: *FnLowerer, name: []const u8, field: []const u8, ty: TypeId) !TypeId {
    const sym = try self.ws.interner.intern(self.gpa, name);
    for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) return @intCast(i);
    }
    return self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, field)}, &.{ty});
}

fn ipv4Call(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    const slot = try self.emitEntryAlloca(4, 4);
    if (args.len == 4) {
        for (args, 0..) |arg, i| {
            const byte = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U8));
            try self.b.store8(slot, byte, @intCast(i));
        }
    } else {
        const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4);
        var bytes = try self.lowerExprWithHint(args[0], octets);
        if (bytes.ty == typeck.TY_U32)
            bytes = (try self.integerMethod(bytes, "to_be_bytes", &.{})) orelse return error.UnsupportedConstruct;
        if (bytes.ty != octets or bytes.kind != .agg_ptr) return error.UnsupportedConstruct;
        try self.b.store32(slot, try self.b.load32(bytes.val, 0), 0);
    }
    return .{ .kind = .agg_ptr, .ty = try netSingleField(self, "$net::Ipv4Addr", "ip", typeck.TY_U32), .val = slot };
}

// Keep the first errno when a prerequisite syscall failed.
fn tcpStep(self: *FnLowerer, previous: ValueId, number: u32, args: []const ValueId) !ValueId {
    const b = &self.b;
    const slot = try self.emitEntryAlloca(8, 8);
    try b.store64(slot, previous, 0);
    const run = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_le, try b.constU64(0), previous), run, done);
    b.switchToBlock(run);
    try b.sealBlock(run);
    try b.store64(slot, try b.syscall(number, args), 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(slot, 0);
}

fn tcpCall(self: *FnLowerer, args: []const NodeIndex, listen: bool) anyerror!Val {
    const net = @import("stdlib.zig");
    const addr = try self.loadThroughRefs(try self.lowerExpr(args[0]));
    if (net.netOwner(self, addr.ty) != .SocketAddr and net.netOwner(self, addr.ty) != .SocketAddrV4)
        return error.UnsupportedConstruct;
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const four = try b.constU64(4);
    const sa = try self.emitEntryAlloca(16, 8);
    try b.store64(sa, try b.constU64(0x0210), 0);
    try b.store64(sa, zero, 8);
    const port = if (addr.kind == .agg_ptr) try b.load32(addr.val, 4) else try b.udiv(addr.val, try b.constU64(1 << 32));
    try b.store8(sa, try b.udiv(port, try b.constU64(256)), 2);
    try b.store8(sa, port, 3);
    try b.store32(sa, try net.netWord(self, addr, addr.ty), 4);
    const ns = if (args.len == 2) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_DURATION)) else null;
    const valid = if (ns) |n| try b.select(.u64, try b.cmp(.cmp_eq, n, zero), try b.sub(zero, try b.constU64(22)), zero) else zero;
    // A tagged IPv6 address cannot be sent through an AF_INET socket.
    const checked = if (addr.kind == .scalar) try b.select(.u64, try b.cmp(.cmp_lt, addr.val, zero), try b.sub(zero, try b.constU64(47)), valid) else valid;
    const fd = try tcpStep(self, checked, 97, &.{ try b.constU64(2), one, zero });
    const start = if (ns != null) try tcpStep(self, fd, 92, &.{ fd, four, four }) else fd;
    var rc = try tcpStep(self, start, if (listen) 104 else 98, &.{ fd, sa, try b.constU64(16) });
    if (listen) rc = try tcpStep(self, rc, 106, &.{ fd, try b.constU64(128) });
    if (ns) |n| {
        // Nonblocking connect returns EINPROGRESS. Check SO_ERROR after POLLOUT.
        const pending = try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(36)));
        const pollfd = try self.emitEntryAlloca(8, 8);
        try b.store32(pollfd, fd, 0);
        try b.store32(pollfd, four, 4);
        const ms = try b.add(one, try b.udiv(try b.sub(n, one), try b.constU64(std.time.ns_per_ms)));
        const max = try b.constU64(std.math.maxInt(i32));
        const skip = try b.sub(zero, one);
        const count = try tcpStep(self, try b.select(.u64, pending, zero, skip), 230, &.{ pollfd, one, try b.select(.u64, try b.cmp(.cmp_ult, ms, max), ms, max) });
        const ready = try b.select(.u64, try b.cmp(.cmp_eq, count, zero), try b.sub(zero, try b.constU64(60)), count);
        try b.store64(pollfd, four, 0);
        const status = try tcpStep(self, ready, 118, &.{ fd, try b.constU64(0xffff), try b.constU64(0x1007), try b.gep(pollfd, four, 1), pollfd });
        const result = try b.select(.u64, try b.cmp(.cmp_lt, status, zero), status, try b.sub(zero, try b.load32(pollfd, 4)));
        rc = try tcpStep(self, try b.select(.u64, pending, result, rc), 92, &.{ fd, four, zero });
    }
    const failed = try b.cmp(.cmp_lt, rc, zero);
    _ = try tcpStep(self, try b.select(.u64, failed, fd, try b.sub(zero, one)), 6, &.{fd});
    const socket = try netSingleField(self, if (listen) "$net::TcpListener" else "$net::TcpStream", "fd", typeck.TY_I32);
    const result_ty = try self.tctx.internResult(self.gpa, socket, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(result_ty, try b.select(.u64, failed, rc, fd));
}

fn lowerThreadScope(self: *FnLowerer, callback: NodeIndex, scope_ty: TypeId, hint_ty: TypeId) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const queue = try self.emitEntryAlloca(16, 8);
    try b.store64(queue, zero, 0);
    try b.store64(queue, queue, 8);
    var scope = FnLowerer.ThreadScope{ .queue = queue };
    defer scope.signatures.deinit(self.gpa);
    const previous = self.thread_scope;
    self.thread_scope = &scope;
    defer self.thread_scope = previous;
    const result = try self.invokeInlineCallable(callback, .{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, scope_ty, false),
        .val = queue,
    }, hint_ty);
    if (scope.signatures.items.len == 0 or self.isTerminated()) return result;

    const head = try b.createBlock();
    const inspect = try b.createBlock();
    const dispatch = try b.createBlock();
    const advance = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const entry = try b.load64(queue, 0);
    try b.branch(try b.cmp(.cmp_eq, entry, zero), done, inspect);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const state = try b.load64(entry, 8);
    const joined = try b.gep(state, try b.constU64(@import("stdlib.zig").ThreadBlock.joined_off), 1);
    try b.branch(try b.cmp(.cmp_eq, try b.atomicLoad(.u64, joined), try b.constU64(1)), advance, dispatch);
    b.switchToBlock(dispatch);
    try b.sealBlock(dispatch);
    const site = try b.load64(entry, 24);
    for (scope.signatures.items, 0..) |ty, i| {
        const run = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, site, try b.constU64(i)), run, next);
        b.switchToBlock(run);
        try b.sealBlock(run);
        _ = try self.emitFnPointerCall(.{ .kind = .dyn_obj, .ty = ty, .val = try b.load64(state, 0), .len = try b.load64(entry, 16) }, &.{});
        try b.jump(advance);
        b.switchToBlock(next);
        try b.sealBlock(next);
    }
    try b.jump(advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    try b.store64(queue, try b.load64(entry, 0), 0);
    _ = try b.call(try self.helper(.box_free), .void, &.{entry});
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}
