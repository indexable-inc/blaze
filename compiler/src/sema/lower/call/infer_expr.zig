const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const CaptureField = root.CaptureField;
const substWithUses = root.substWithUses;
const max_params = root.max_params;
const resolveFnSpec = root.resolveFnSpec;
const FnLowerer = root.FnLowerer;
const IntEndian = FnLowerer.IntEndian;
const wildcardPointerMutability = FnLowerer.wildcardPointerMutability;
const FileTypeExt = FnLowerer.FileTypeExt;
const FdMethod = FnLowerer.FdMethod;
const Search = FnLowerer.Search;
const FpCategory = FnLowerer.FpCategory;
const floatQueryType = FnLowerer.floatQueryType;
const AtomicOrdering = FnLowerer.AtomicOrdering;
const PointerMath = FnLowerer.PointerMath;
const pathSegments = FnLowerer.pathSegments;
const inferIntLitType = root.inferIntLitType;
const primitiveFromName = root.primitiveFromName;
const resolveLowerType = root.resolveLowerType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const reverseType = @import("construct.zig").reverseType;
const finishClosureInference = @import("inference.zig").finishClosureInference;
const typeHasUnknown = @import("inference.zig").typeHasUnknown;
const InferenceContext = @import("inference.zig").InferenceContext;
const InferredBinding = @import("inference.zig").InferredBinding;
const inferCallType = @import("infer_generic.zig").inferCallType;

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
                        var frame: @import("../iter.zig").IteratorFrame = .{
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
