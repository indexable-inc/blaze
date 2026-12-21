const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const substWithUses = root.substWithUses;
const max_params = root.max_params;
const Val = root.Val;
const resolveFnSpec = root.resolveFnSpec;
const ensureMonoFn = root.ensureMonoFn;
const ensureMonoFnWithConsts = root.ensureMonoFnWithConsts;
const movesByValue = @import("../traits/ownership.zig").movesByValue;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const PathSegs = FnLowerer.PathSegs;
const resolveLowerType = root.resolveLowerType;
const InferenceContext = @import("inference.zig").InferenceContext;
const genericIndex = @import("infer_generic.zig").genericIndex;
const inferCallType = @import("infer_generic.zig").inferCallType;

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
    return emitGenericItemCallWithReceiver(self, item_id, self_ty, self_recv, parser.null_node, arg_nodes, turbofish, hint_ty);
}

fn consumeReceiver(self: *FnLowerer, node: NodeIndex, spec: anytype) !void {
    if (node != parser.null_node and spec.param_len != 0 and spec.params[0].is_self and movesByValue(self.tctx, spec.params[0].ty))
        try self.consumeLocal(node, .move);
}

pub fn emitGenericItemCallWithReceiver(
    self: *FnLowerer,
    item_id: ItemId,
    self_ty: TypeId,
    self_recv: ?Val,
    recv_node: NodeIndex,
    arg_nodes: []const NodeIndex,
    turbofish: ?[2]u32,
    hint_ty: TypeId,
) anyerror!Val {
    const fi = self.res.items.items(.file_id)[item_id];
    const node = self.res.items.items(.ast_node)[item_id];
    const target_ast = &self.ws.files.items(.ast)[fi];
    const finfo = target_ast.fnInfo(node);
    // A resolved intrinsic declaration has no Rust body to monomorphize.
    if (finfo.body == parser.null_node and self_recv == null and arg_nodes.len == 1 and
        self.res.items.items(.kind)[item_id] == .fn_def and
        std.mem.eql(u8, self.ws.interner.get(self.ws.crates.items(.name)[self.ws.files.items(.crate_id)[fi]]), "core") and
        std.mem.eql(u8, self.ws.interner.get(self.res.items.items(.name)[item_id]), "transmute"))
        return @import("resolve_call.zig").transmute(self, arg_nodes[0], turbofish, hint_ty);
    if (finfo.body == parser.null_node and self.res.items.items(.flags)[item_id].is_foreign and self.res.items.items(.kind)[item_id] == .fn_def) {
        if (self_recv != null) return error.UnsupportedConstruct;
        return self.emitExternCall(item_id, arg_nodes);
    }
    const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
    const gparams = if (self.tctx.fn_sigs.get(item_id)) |sig| try sig.withInputs(declared) else declared;

    // A constructor can depend on impl generics even when the function declares none.
    var owner_ty = self_ty;
    var effective_recv = self_recv;
    var receiver_node = recv_node;
    var effective_args = arg_nodes;
    if (effective_recv == null and finfo.params.len != 0 and
        target_ast.nodes.items(.lhs)[finfo.params[0]] == parser.null_node and effective_args.len != 0)
    {
        const recv_val = try self.lowerExpr(effective_args[0]);
        if (self.recovering and recv_val.ty == typeck.TY_ERROR) return self.poisonVal();
        effective_recv = recv_val;
        receiver_node = effective_args[0];
        effective_args = effective_args[1..];
        const recv_owner = receiverItem(self.tctx, owner_ty);
        if (recv_owner != NONE and self.instantiatedOwner(recv_owner, owner_ty) == null) {
            if (self.instantiatedOwner(recv_owner, recv_val.ty)) |inst| owner_ty = inst;
        }
    }
    const impl_node = self.res.items.items(.impl_node)[item_id];
    var owner_params: typeck.GenericParamList = .{};
    const owner_item = if (effective_recv == null and !self.res.items.items(.flags)[item_id].is_blanket) receiverItem(self.tctx, owner_ty) else NONE;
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
    // An opaque closure has no standalone return ABI. Build its environment
    // in the caller so impl Trait inputs see the concrete closure identity.
    const closure_factory = blk: {
        if (finfo.ret_ty == parser.null_node or target_ast.nodes.items(.tag)[finfo.ret_ty] != .ty_impl_trait or finfo.body == parser.null_node) break :blk false;
        const tail = FnLowerer.singleTail(target_ast, node) orelse break :blk false;
        break :blk target_ast.nodes.items(.tag)[tail] == .expr_closure;
    };
    if (!closure_factory and gparams.len == 0 and owner_params.len == 0) {
        const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, @splat(typeck.TY_ERROR));
        try consumeReceiver(self, receiver_node, &self.out.fn_specs.items[callee_id]);
        return self.emitDirectCall(callee_id, effective_recv, effective_args);
    }

    var type_args: [4]TypeId = @splat(typeck.TY_ERROR);
    var const_args: [4]u64 = @splat(0);
    var has_const_arg: [4]bool = @splat(false);

    try self.parseFnArgs(declared, turbofish, &type_args, &const_args, &has_const_arg);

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
            if (first_arg == 0 and self.ast().nodes.items(.tag)[effective_args[ai]] == .expr_macro_call) {
                if (try @import("infer_generic.zig").vectorArgumentHint(self, item_id, effective_args, ai, params[pi].ty)) |hint| break :blk hint;
            }
            const ty_node = target_ast.nodes.items(.rhs)[finfo.params[pi]];
            if (ty_node != parser.null_node and target_ast.nodes.items(.tag)[ty_node] == .ty_impl_trait)
                break :blk params[pi].bound_hint;
            // Earlier arguments and explicit type arguments fix the element
            // width before an unsuffixed array literal gets its storage.
            const formal = params[pi].ty;
            if (self.tctx.types.items(.tag)[formal] == .generic_param) {
                const sym: root.SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[formal]));
                if (genericIndex(gparams, sym)) |slot| break :blk type_args[slot];
            }
            if (self.tctx.sliceElemType(params[pi].ty)) |elem| {
                if (elem != typeck.TY_ERROR and elem < self.tctx.types.len) {
                    const elem_tag = self.tctx.types.items(.tag)[elem];
                    if (elem_tag == .generic_param) {
                        const sym: root.SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[elem]));
                        const slot = genericIndex(gparams, sym) orelse break :blk typeck.TY_ERROR;
                        if (type_args[slot] == typeck.TY_ERROR) break :blk typeck.TY_ERROR;
                        break :blk try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, type_args[slot]), self.tctx.types.items(.tag)[formal] == .ref_mut);
                    }
                    if (elem_tag != .type_var)
                        break :blk params[pi].ty;
                }
            }
            break :blk typeck.TY_ERROR;
        } else typeck.TY_ERROR;
        eval_args[ai] = try self.lowerExprWithHint(effective_args[ai], arg_hint);
        if (movesByValue(self.tctx, arg_hint)) try self.consumeLocal(effective_args[ai], .move);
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
                    // Plain chunks are finite and have no adapter side effects.
                    // Lazy iterator state only supports element traversal.
                    if (self.iterators.get(eval_args[ai].val)) |spec| {
                        if (spec.mode == .chunks and spec.last == null and !spec.cycle and spec.flat_map == null)
                            break :blk true;
                    }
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
        if (gparams.len != 0 and pi < params.len)
            try self.inferSourceType(gparams, &type_args, params[pi].ty, eval_args[ai].ty, true);
    }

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
            bindArrayElement(self, declared, sym, array, &type_args);
        }
        bindArrayLength(self, declared, resolve.tokText(src, lex, len_tok), self.tctx.types.items(.b)[array], &const_args, &has_const_arg);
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
        // Match &[T; N] against the reborrowed array before inferring T and N.
        array_ref: {
            if (p_rhs == parser.null_node) break :array_ref;
            const param = target_ast.nodes.get(p_rhs);
            if (param.tag != .ty_ref or param.lhs == parser.null_node) break :array_ref;
            const pattern = target_ast.nodes.get(param.lhs);
            if (pattern.tag != .ty_array or pattern.rhs == parser.null_node) break :array_ref;
            const arg = &eval_args[arg_cursor];
            const tags = self.tctx.types.items(.tag);
            const mut = param.rhs == 1;
            if (tags[arg.ty] != .ref_mut and (mut or tags[arg.ty] != .ref_imm)) break :array_ref;
            const inner = self.tctx.derefType(arg.ty);
            const boxed = tags[inner] == .box_ty and self.tctx.types.items(.b)[inner] == 0;
            const array = if (boxed) self.tctx.derefType(inner) else inner;
            if (tags[array] != .array) break :array_ref;
            if (boxed) {
                const ptr = try self.b.load64(try self.toScalar(arg.*), 0);
                arg.* = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, array, mut), .val = ptr };
            }
            // Structural inference requires equal lengths, but N is still symbolic.
            if (pattern.lhs != parser.null_node) {
                const elem = target_ast.nodes.get(pattern.lhs);
                if (elem.tag == .ty_path and elem.rhs == elem.lhs + 1) {
                    const text = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], elem.lhs);
                    if (self.ws.interner.lookup(text)) |sym| bindArrayElement(self, declared, sym, array, &type_args);
                }
            }
            var length = target_ast.nodes.get(pattern.rhs);
            while (length.tag == .expr_paren and length.lhs != parser.null_node)
                length = target_ast.nodes.get(length.lhs);
            if (length.tag != .expr_path or length.rhs != length.lhs + 1) break :array_ref;
            const name = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], length.lhs);
            bindArrayLength(self, declared, name, self.tctx.types.items(.b)[array], &const_args, &has_const_arg);
        }
        const actual_ty = eval_args[arg_cursor].ty;
        const param_index = first_arg + arg_cursor;
        arg_cursor += 1;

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

    if (gparams.len != 0)
        try self.inferWhereOutputs(item_id, owner_ty, eval_args[0..n_args], hint_ty, gparams, &type_args, if (owner_params.len == 0) null else .{ .params = owner_params, .slots = &owner_slots });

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
    if (closure_factory) {
        var spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item_id, owner_ty, type_args, const_args, true);
        spec.ret_ty = typeck.TY_ERROR;
        try consumeReceiver(self, receiver_node, &spec);
        return self.inlineIteratorCall(&spec, effective_recv, eval_args[0..n_args]);
    }
    for (eval_args[0..n_args]) |arg| {
        if (self.tctx.types.items(.tag)[arg.ty] == .ref_mut and self.iterators.contains(arg.val)) {
            const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item_id, owner_ty, type_args, const_args, true);
            try consumeReceiver(self, receiver_node, &spec);
            return self.inlineIteratorCall(&spec, effective_recv, eval_args[0..n_args]);
        }
    }
    const callee_id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, type_args, const_args);
    try consumeReceiver(self, receiver_node, &self.out.fn_specs.items[callee_id]);
    return self.emitPreEvaluatedCall(callee_id, effective_recv, eval_args[0..n_args]);
}

fn bindArrayElement(self: *FnLowerer, declared: typeck.GenericParamList, sym: root.SymId, array: TypeId, type_args: *[4]TypeId) void {
    const slot = genericIndex(declared, sym) orelse return;
    if (type_args[slot] == typeck.TY_ERROR) type_args[slot] = self.tctx.types.items(.a)[array];
}

pub fn bindArrayLength(self: *FnLowerer, declared: typeck.GenericParamList, length_name: []const u8, length: u64, const_args: *[4]u64, has_const_arg: *[4]bool) void {
    var slot: usize = 0;
    for (0..declared.len) |gi| {
        if (!declared.is_const[gi]) continue;
        if (slot >= const_args.len) break;
        if (!has_const_arg[slot] and std.mem.eql(u8, self.ws.interner.get(declared.syms[gi]), length_name)) {
            const_args[slot] = length;
            has_const_arg[slot] = true;
            break;
        }
        slot += 1;
    }
}
